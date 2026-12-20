/* SkiCore (web POC): turns raw GPS samples into runs and lift rides.
 * Pure logic, no DOM. Works in the browser (window.SkiCore) and Node (require).
 * Heuristics follow docs/ALGORITHMS.md; thresholds live in CFG.
 *
 * Sample: { t: ms epoch, lat, lon, alt: m (or null), acc: m, spd: m/s (or < 0 if unknown) }
 * Area:   { lifts: [{ name, type, pts: [[lat, lon], ...] }], pistes: [{ name, diff, pts }] }
 */
(function (root, factory) {
  const api = factory();
  if (typeof module === "object" && module.exports) module.exports = api;
  else root.SkiCore = api;
})(typeof self !== "undefined" ? self : this, function () {
  "use strict";

  const CFG = {
    maxAcc: 50,            // m: drop fixes less accurate than this
    altHalf: 5,            // s: altitude smoothing half-window
    vzHalf: 10,            // s: vertical-speed half-window
    spdHalf: 2,            // s: speed smoothing half-window
    skiVz: -0.3,           // m/s: descending at least this fast...
    skiSpeed: 2.0,         // m/s: ...and moving at least this fast = skiing
    liftVz: 0.2,           // m/s: climbing at least this fast...
    liftVzNoMatch: 0.6,    // m/s: ...near a lift line, or this fast anywhere
    liftMaxSpeed: 7,       // m/s: faster than this is not a lift
    liftNear: 50,          // m: "near a lift line"
    minSeg: 20,            // s: shorter label flickers are absorbed
    runGap: 120,           // s: stops shorter than this stay inside a run
    liftGap: 240,          // s: lift stoppages shorter than this stay inside a ride
    minRunSec: 30, minRunVert: 30,     // a run needs 30 s and 30 m (~100 ft) of drop
    minLiftSec: 60, minLiftVert: 40,   // a ride needs 60 s and 40 m of climb
    nameNear: 50,          // m: point counts toward a trail/lift name within this
  };

  const M_LAT = 110540, M_LON = 111320, RAD = Math.PI / 180;

  function dist(a, b) {
    const c = Math.cos(((a.lat + b.lat) / 2) * RAD);
    return Math.hypot((b.lon - a.lon) * M_LON * c, (b.lat - a.lat) * M_LAT);
  }

  function distToLine(p, pts) {
    const c = Math.cos(p.lat * RAD), px = p.lon * M_LON * c, py = p.lat * M_LAT;
    let best = Infinity;
    for (let i = 0; i < pts.length; i++) {
      const bx = pts[i][1] * M_LON * c, by = pts[i][0] * M_LAT;
      if (i === 0) { best = Math.hypot(px - bx, py - by); continue; }
      const ax = pts[i - 1][1] * M_LON * c, ay = pts[i - 1][0] * M_LAT;
      const dx = bx - ax, dy = by - ay, L = dx * dx + dy * dy;
      let t = L ? ((px - ax) * dx + (py - ay) * dy) / L : 0;
      t = Math.max(0, Math.min(1, t));
      const d = Math.hypot(px - ax - t * dx, py - ay - t * dy);
      if (d < best) best = d;
    }
    return best;
  }

  function prepareArea(area) {
    for (const l of [...area.lifts, ...area.pistes]) {
      let s = 90, w = 180, n = -90, e = -180;
      for (const [la, lo] of l.pts) { s = Math.min(s, la); n = Math.max(n, la); w = Math.min(w, lo); e = Math.max(e, lo); }
      l.bb = [s - 0.001, w - 0.0015, n + 0.001, e + 0.0015];   // ~110 m margin
    }
    return area;
  }

  function nearest(p, lines, maxD) {
    let best = null, bd = maxD;
    for (const l of lines) {
      const bb = l.bb;
      if (bb && (p.lat < bb[0] || p.lat > bb[2] || p.lon < bb[1] || p.lon > bb[3])) continue;
      const d = distToLine(p, l.pts);
      if (d < bd) { bd = d; best = l; }
    }
    return best;
  }

  /** Overpass JSON (out geom) -> Area */
  function parseOverpass(json) {
    const lifts = [], pistes = [];
    const r5 = (x) => Math.round(x * 1e5) / 1e5;
    for (const e of json.elements || []) {
      const t = e.tags || {};
      if (!e.geometry) continue;
      const pts = e.geometry.map((g) => [r5(g.lat), r5(g.lon)]);
      if (t.aerialway) lifts.push({ name: t.name || null, type: t.aerialway, pts });
      else if (t["piste:type"] === "downhill")
        pistes.push({ name: t.name || t["piste:name"] || null, diff: t["piste:difficulty"] || null, pts });
    }
    return prepareArea({ lifts, pistes });
  }

  // Centred moving mean over time (half-window in seconds).
  function windowMean(ts, vals, halfS) {
    const half = halfS * 1000, out = new Array(ts.length);
    let lo = 0, hi = 0, sum = 0;
    for (let i = 0; i < ts.length; i++) {
      while (hi < ts.length && ts[hi] <= ts[i] + half) sum += vals[hi++];
      while (ts[lo] < ts[i] - half) sum -= vals[lo++];
      out[i] = sum / (hi - lo);
    }
    return out;
  }

  function vertSpeed(ts, alt, halfS) {
    const half = halfS * 1000, out = new Array(ts.length);
    let a = 0, b = 0;
    for (let i = 0; i < ts.length; i++) {
      while (ts[a] < ts[i] - half) a++;
      while (b + 1 < ts.length && ts[b + 1] <= ts[i] + half) b++;
      const dt = (ts[b] - ts[a]) / 1000;
      out[i] = dt >= 5 ? (alt[b] - alt[a]) / dt : 0;
    }
    return out;
  }

  // Contiguous label runs -> [{k, i0, i1}]
  function toSegs(labels) {
    const segs = [];
    for (let i = 0; i < labels.length; i++) {
      const last = segs[segs.length - 1];
      if (last && last.k === labels[i]) last.i1 = i;
      else segs.push({ k: labels[i], i0: i, i1: i });
    }
    return segs;
  }
  function relabel(labels, seg, k) { for (let i = seg.i0; i <= seg.i1; i++) labels[i] = k; }
  // Duration from this segment's first sample to the next segment's first sample.
  function dur(ts, segs, j) {
    const s = segs[j], end = j + 1 < segs.length ? ts[segs[j + 1].i0] : ts[s.i1];
    return (end - ts[s.i0]) / 1000;
  }

  function vote(points, lines, maxD) {
    const count = new Map(), first = new Map();
    points.forEach((p, i) => {
      const l = nearest(p, lines, maxD);
      if (!l || !l.name) return;
      count.set(l.name, (count.get(l.name) || 0) + 1);
      if (!first.has(l.name)) first.set(l.name, i);
    });
    return [...count.entries()].sort((a, b) => b[1] - a[1]).map(([name, n]) => ({ name, n, first: first.get(name) }));
  }

  /**
   * analyze(samples, area?) -> { segments, totals }
   * segments: [{ kind: 'run'|'lift'|'idle', n, name, start, end, sec, vert (m), dist (m), top (m/s), avg (m/s), i0, i1 }]
   */
  function analyze(raw, area, cfg) {
    const C = Object.assign({}, CFG, cfg || {});
    const s = raw.filter((p) => p.acc <= C.maxAcc && p.alt != null).sort((a, b) => a.t - b.t);
    const empty = { segments: [], totals: { runs: 0, lifts: 0, vert: 0, dist: 0, top: 0, skiSec: 0, liftSec: 0 } };
    if (s.length < 2) return empty;

    const ts = s.map((p) => p.t);
    const alt = windowMean(ts, s.map((p) => p.alt), C.altHalf);
    const vz = vertSpeed(ts, alt, C.vzHalf);
    const rawSpd = s.map((p, i) => {
      if (p.spd != null && p.spd >= 0) return p.spd;
      if (i === 0) return 0;
      const dt = (p.t - s[i - 1].t) / 1000;
      return dt > 0 ? dist(p, s[i - 1]) / dt : 0;
    });
    const spd = windowMean(ts, rawSpd, C.spdHalf);
    const lifts = area && area.lifts && area.lifts.length ? area.lifts : null;

    // 1. Per-sample label
    const labels = s.map((p, i) => {
      if (vz[i] <= C.skiVz && spd[i] >= C.skiSpeed) return "run";
      if (vz[i] >= C.liftVz && spd[i] <= C.liftMaxSpeed) {
        if (vz[i] >= C.liftVzNoMatch) return "lift";
        if (lifts && nearest(p, lifts, C.liftNear)) return "lift";
      }
      return "idle";
    });

    // 2. Absorb flickers shorter than minSeg into the previous segment
    let segs = toSegs(labels);
    for (let j = 0; j < segs.length; j++) {
      if (segs.length > 1 && dur(ts, segs, j) < C.minSeg) relabel(labels, segs[j], j > 0 ? segs[j - 1].k : segs[j + 1].k);
    }
    segs = toSegs(labels);

    // 3. Short stops inside a run / lift ride stay part of it
    for (let j = 1; j + 1 < segs.length; j++) {
      const a = segs[j - 1], m = segs[j], b = segs[j + 1];
      if (m.k === "idle" && a.k === b.k && a.k !== "idle") {
        if (dur(ts, segs, j) < (a.k === "run" ? C.runGap : C.liftGap)) relabel(labels, m, a.k);
      }
    }
    segs = toSegs(labels);

    // 4. Too short / too little vertical -> idle
    const range = (seg) => { let lo = Infinity, hi = -Infinity; for (let i = seg.i0; i <= seg.i1; i++) { lo = Math.min(lo, alt[i]); hi = Math.max(hi, alt[i]); } return hi - lo; };
    for (let j = 0; j < segs.length; j++) {
      const g = segs[j], d = dur(ts, segs, j);
      if (g.k === "run" && (d < C.minRunSec || range(g) < C.minRunVert)) relabel(labels, g, "idle");
      if (g.k === "lift" && (d < C.minLiftSec || range(g) < C.minLiftVert)) relabel(labels, g, "idle");
    }
    segs = toSegs(labels);

    // 5. Stats + names
    let nRun = 0, nLift = 0;
    const totals = { runs: 0, lifts: 0, vert: 0, dist: 0, top: 0, skiSec: 0, liftSec: 0 };
    const segments = segs.map((g, j) => {
      let d = 0, top = 0;
      for (let i = g.i0 + 1; i <= g.i1; i++) d += dist(s[i - 1], s[i]);
      for (let i = g.i0; i <= g.i1; i++) top = Math.max(top, spd[i]);
      const sec = dur(ts, segs, j);
      const out = { kind: g.k, n: 0, name: null, start: ts[g.i0], end: ts[g.i0] + sec * 1000, sec,
                    vert: range(g), dist: d, top, avg: sec > 0 ? d / sec : 0, i0: g.i0, i1: g.i1 };
      const pts = s.slice(g.i0, g.i1 + 1);
      if (g.k === "run") {
        out.n = ++nRun;
        if (area && area.pistes && area.pistes.length) {
          const v = vote(pts, area.pistes, C.nameNear);
          if (v.length) {
            const top2 = v.length > 1 && v[1].n >= 0.25 * v[0].n ? [v[0], v[1]].sort((a, b) => a.first - b.first) : [v[0]];
            out.name = top2.map((x) => x.name).join(" → ");
          }
        }
        totals.runs++; totals.vert += out.vert; totals.dist += d; totals.top = Math.max(totals.top, top); totals.skiSec += sec;
      } else if (g.k === "lift") {
        out.n = ++nLift;
        if (lifts) { const v = vote(pts, lifts, C.nameNear); if (v.length) out.name = v[0].name; }
        totals.lifts++; totals.liftSec += sec;
      }
      return out;
    });
    return { segments, totals, samples: s };
  }

  function toGPX(samples, name) {
    const esc = (x) => String(x).replace(/[<&>]/g, (c) => ({ "<": "&lt;", "&": "&amp;", ">": "&gt;" }[c]));
    const pts = samples.map((p) =>
      `<trkpt lat="${p.lat.toFixed(6)}" lon="${p.lon.toFixed(6)}">${p.alt != null ? `<ele>${p.alt.toFixed(1)}</ele>` : ""}<time>${new Date(p.t).toISOString()}</time></trkpt>`).join("\n");
    return `<?xml version="1.0" encoding="UTF-8"?>\n<gpx version="1.1" creator="Ski Tracker POC" xmlns="http://www.topografix.com/GPX/1/1">\n<trk><name>${esc(name)}</name><trkseg>\n${pts}\n</trkseg></trk>\n</gpx>\n`;
  }

  return { CFG, analyze, parseOverpass, prepareArea, nearest, distToLine, dist, toGPX };
});
