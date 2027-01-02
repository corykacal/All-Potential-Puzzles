#!/usr/bin/env python3
"""check.py - independent mesh + motion checker. See README.md.
Exit codes: 0 all pass, 1 a check failed, 2 the input itself is wrong (typo, bad pose...)."""
import argparse, itertools, json, math, os, sys
import numpy as np, trimesh, manifold3d as m3


def to_manifold(m):
    """None when the mesh is not an oriented 2-manifold (the kernel raises on those)."""
    try:
        M = m3.Manifold(m3.Mesh(np.asarray(m.vertices, np.float32), np.asarray(m.faces, np.uint32)))
        return M if M.status() == m3.Error.NoError and not M.is_empty() and M.volume() > 0 else None
    except Exception:
        return None


class InputError(Exception):
    pass


POSE_KEYS = {"t", "rz", "about", "axis", "angle"}


def pose_matrix(p):
    """4x4, or {"t","rz","about"}: rotate by rz deg (CCW seen from +z) about the point, THEN translate by t.
    Extension: {"axis":[x,y,z],"angle":deg} instead of rz for non-vertical axes."""
    if p is None:
        return np.eye(4)
    if isinstance(p, list):
        M = np.array(p, float)
        if M.shape == (16,):
            M = M.reshape(4, 4)
        if M.shape != (4, 4):
            raise InputError(f"pose matrix has shape {M.shape}, want 4x4 row-major")
    else:
        if set(p) - POSE_KEYS:
            raise InputError(f"unknown pose keys {set(p) - POSE_KEYS}")
        ang, axis = (p["rz"], [0, 0, 1]) if "rz" in p else (p.get("angle", 0), p.get("axis", [0, 0, 1]))
        M = trimesh.transformations.rotation_matrix(math.radians(ang), axis, p.get("about", [0, 0, 0]))
        M[:3, 3] += np.array(p.get("t", [0, 0, 0]), float)
    R = M[:3, :3]
    if not np.allclose(R @ R.T, np.eye(3), atol=1e-5) or np.linalg.det(R) < 0 or not np.allclose(M[3], [0, 0, 0, 1]):
        raise InputError("pose is not a rigid motion (scaled, sheared, mirrored, or translation in the last row)")
    return M


def interpolate(a, b, f):
    """Pose at fraction f. dict poses interpolate t and angle directly (so rz 0->360 is a full turn);
    anything else interpolates the relative rotation about its own screw axis (shortest way)."""
    da, db = a or {}, b or {}
    if isinstance(da, dict) and isinstance(db, dict):
        ab = [d["about"] for d in (da, db) if d.get("about") is not None and (d.get("rz") or d.get("angle"))]
        ax = [d.get("axis", [0, 0, 1]) for d in (da, db) if d.get("rz") or d.get("angle")]
        if all(x == ab[0] for x in ab) and len(ab) in (0, len(ax)) and all(x == ax[0] for x in ax):
            ga = da.get("rz", da.get("angle", 0)); gb = db.get("rz", db.get("angle", 0))
            ta, tb = (np.array(d.get("t", [0, 0, 0]), float) for d in (da, db))
            return pose_matrix({"t": list(ta + f * (tb - ta)), "angle": ga + f * (gb - ga),
                                "axis": ax[0] if ax else [0, 0, 1], "about": ab[0] if ab else [0, 0, 0]})
    A, B = pose_matrix(a), pose_matrix(b)
    D = B @ np.linalg.inv(A)
    c = np.clip((np.trace(D[:3, :3]) - 1) / 2, -1, 1)
    if math.acos(c) < 1e-9:
        M = A.copy(); M[:3, 3] = A[:3, 3] + f * (B[:3, 3] - A[:3, 3]); return M
    ang, axis, _ = trimesh.transformations.rotation_from_matrix(D)
    R = trimesh.transformations.rotation_matrix(ang, axis)[:3, :3]
    # fixed point of the in-plane part, so the turn happens about the real hinge
    t = D[:3, 3]; along = axis * (t @ axis)
    pt = np.linalg.lstsq(np.eye(3) - R, t - along, rcond=None)[0]
    S = trimesh.transformations.rotation_matrix(ang * f, axis, pt)
    S[:3, 3] += f * along
    return S @ A


class Checker:
    def __init__(s, folder, motion, args):
        s.dir, s.mo, s.a = folder, motion, args
        s.results, s.warnings, s.info = [], [], {}
        s.cache_v, s.cache_g = {}, {}
        known = {"parts", "states", "sweeps", "must_collide", "assembly", "min_clearance", "allow_contact", "tolerance", "notes"}
        if set(motion) - known:
            raise InputError(f"unknown motion.json keys {set(motion) - known}; known {sorted(known)}")
        s.tol = args.tolerance if args.tolerance is not None else motion.get("tolerance", 0.01)
        s.minc = args.min_clearance if args.min_clearance is not None else motion.get("min_clearance", 0.25)
        parts = motion.get("parts") or {f[:-4]: f for f in sorted(os.listdir(folder)) if f.lower().endswith(".stl")}
        if not parts:
            raise InputError("no parts")
        s.mesh, s.man = {}, {}
        for n, f in parts.items():
            p = os.path.join(folder, f)
            if not os.path.isfile(p):
                raise InputError(f"part {n}: no file {p}")
            s.mesh[n] = trimesh.load_mesh(p, file_type="stl", process=True)
        s.names = list(parts)
        s.states = {}
        for st in motion.get("states", []):
            if st["label"] in s.states:
                raise InputError(f"duplicate state label {st['label']}")
            s.states[st["label"]] = s.check_poses(st.get("poses", {}))
        s.allow = {frozenset(x) for x in motion.get("allow_contact", [])}
        for x in s.allow:
            s.need(*x)
        s.moved = set()

    def need(s, *names):
        for n in names:
            if n not in s.names:
                raise InputError(f"unknown part name '{n}' (have {s.names})")

    def check_poses(s, poses):
        s.need(*poses)
        for p in poses.values():
            pose_matrix(p)
        return poses

    def state(s, x):
        if isinstance(x, str):
            if x not in s.states:
                raise InputError(f"unknown state '{x}'")
            return s.states[x]
        return s.check_poses(x.get("poses", x))

    def add(s, kind, label, ok, **d):
        s.results.append(dict(check=kind, label=label, ok=bool(ok), **d))
        if not s.a.quiet or not ok:
            det = "  ".join(f"{k}={v}" for k, v in d.items())
            print(f"{'PASS' if ok else 'FAIL'}  {kind:<12} {label:<30} {det}")

    def warn(s, msg):
        s.warnings.append(msg); print("WARN ", msg)

    # ---- per part
    def parts(s):
        for n in s.names:
            m = s.mesh[n]
            e = np.sort(m.edges_sorted, axis=1)
            _, cnt = np.unique(e, axis=0, return_counts=True)
            bad = int((cnt != 2).sum())
            comps = m.split(only_watertight=False)
            solids = sum(1 for c in comps if c.volume > 0)
            voids = len(comps) - solids
            dims = m.extents
            fits = any(sorted(np.delete(dims, k))[1] <= s.a.bed and dims[k] <= s.a.max_height for k in range(3))
            ok = m.is_watertight and m.is_winding_consistent and bad == 0 and solids == 1 and m.volume > 0 and fits
            s.add("mesh", n, ok, watertight=bool(m.is_watertight), bad_edges=bad, winding=bool(m.is_winding_consistent),
                  solids=solids, volume=round(float(m.volume), 2), size="x".join(f"{d:.1f}" for d in dims), fits_bed=bool(fits))
            if voids and m.is_watertight and m.volume > 0:
                s.warn(f"{n}: {voids} sealed internal void(s) (or inverted shells)")
            M = to_manifold(m)
            if M is None:
                s.add("solid", n, False, manifold='not a valid oriented solid', note="collision checks with this part are impossible")
                continue
            if abs(M.volume() - m.volume) > max(0.5, 1e-3 * abs(m.volume)):
                s.warn(f"{n}: volume differs between kernels ({M.volume():.2f} vs {m.volume:.2f}); self-intersecting?")
            s.man[n] = M

    # ---- pairs
    def rel(s, a, b, P):
        return np.linalg.inv(P[a]) @ P[b]

    def vol(s, a, b, P):
        if a not in s.man or b not in s.man:
            return float("nan")
        R = s.rel(a, b, P); k = (a, b, np.round(R, 6).tobytes())
        if k not in s.cache_v:
            B = s.man[b].transform(R[:3])
            x, y = s.man[a].bounding_box(), B.bounding_box()
            sep = any(x[i] >= y[i + 3] or y[i] >= x[i + 3] for i in range(3))
            s.cache_v[k] = 0.0 if sep else max(0.0, (s.man[a] ^ B).volume())
        return s.cache_v[k]

    def gap(s, a, b, P, limit=3.0):
        R = s.rel(a, b, P); k = (a, b, np.round(R, 6).tobytes())
        if k not in s.cache_g:
            s.cache_g[k] = s.man[a].min_gap(s.man[b].transform(R[:3]), limit)
        return s.cache_g[k]

    def mats(s, poses):
        return {n: pose_matrix(poses.get(n)) for n in s.names}

    def path(s, A, B, steps):
        """Sample poses; steps is raised so no corner of any part moves more than --max-step mm between samples."""
        a, b = s.mats(A), s.mats(B)
        mid = [{n: interpolate(A.get(n), B.get(n), f) for n in s.names} for f in np.linspace(0, 1, 65)]
        far = 0.0
        for n in s.names:
            c = trimesh.bounds.corners(s.mesh[n].bounds)
            pts = np.array([c @ q[n][:3, :3].T + q[n][:3, 3] for q in mid])
            far = max(far, np.linalg.norm(np.diff(pts, axis=0), axis=2).sum(0).max())
        N = max(int(steps or 1), math.ceil(far / s.a.max_step), 1)
        for n in s.names:
            e = interpolate(A.get(n), B.get(n), 1.0)
            if not np.allclose(e, b[n], atol=1e-4):
                raise InputError(f"internal: interpolation for {n} misses its end pose")
        return [{n: interpolate(A.get(n), B.get(n), i / N) for n in s.names} for i in range(N + 1)], far

    def worst(s, P, names=None):
        w = (0.0, None)
        for a, b in itertools.combinations(names or s.names, 2):
            v = s.vol(a, b, P)
            if math.isnan(v):
                return (float("nan"), (a, b))
            if v > w[0]:
                w = (v, (a, b))
        return w

    def moving_pairs(s, path):
        out = []
        for a, b in itertools.combinations(s.names, 2):
            r0 = s.rel(a, b, path[0])
            if any(not np.allclose(s.rel(a, b, P), r0, atol=1e-6) for P in path):
                out.append((a, b))
        return out

    def hits(s, P, names=None):
        h = {}
        for a, b in itertools.combinations(names or s.names, 2):
            v = s.vol(a, b, P)
            if not v <= s.tol:
                h[f"{a}|{b}"] = round(v, 4)
        return h

    def run(s):
        s.parts()
        missing = [n for n in s.names if n not in s.man]
        if missing:
            s.add("motion", "ALL", False, note=f"skipped: no valid solid for {missing}")
            return
        clear = {}   # pair -> (gap, where)

        def note_gap(pairs, P, where):
            for a, b in pairs:
                g = s.gap(a, b, P)
                if (a, b) not in clear or g < clear[(a, b)][0]:
                    clear[(a, b)] = (g, where)

        if not s.states:
            s.states["(as modelled)"] = {}
        for l, poses in s.states.items():
            h = s.hits(s.mats(poses))
            s.add("state", l, not h, **({"interpenetration_mm3": h} if h else {}))
        mp_all = set()
        for w in s.mo.get("sweeps", []):
            A, B = s.state(w["from"]), s.state(w["to"])
            path, far = s.path(A, B, w.get("steps"))
            if far < 1e-6:
                raise InputError(f"sweep '{w['label']}' does not move anything")
            bad = {}; first = None
            for i, P in enumerate(path):
                for k, v in s.hits(P).items():
                    bad[k] = max(bad.get(k, 0), v)
                    first = i / (len(path) - 1) if first is None else first
            mp = s.moving_pairs(path); mp_all |= set(mp)
            for i in sorted(set(np.linspace(0, len(path) - 1, s.a.gap_samples).round().astype(int))):
                note_gap(mp, path[i], f"{w['label']}@{i / (len(path) - 1):.2f}")
            s.add("sweep", w["label"], not bad, samples=len(path), travel_mm=round(far, 2),
                  **({"first_hit_at": round(first, 3), "peak_mm3": bad} if bad else {}))
        # pairs whose relative pose differs between states are moving pairs too, even with no sweep given
        st = [s.mats(p) for p in s.states.values()]
        mp_all |= set(s.moving_pairs(st))
        for l, P in zip(s.states, st):
            note_gap(mp_all, P, f"state {l}")
        if not s.mo.get("sweeps"):
            s.warn("no sweeps given: motion between states is NOT checked")

        for w in s.mo.get("must_collide", []):
            A, B = s.state(w["from"]), s.state(w["to"])
            path, far = s.path(A, B, w.get("steps"))
            if far < 1e-6:
                raise InputError(f"must_collide '{w['label']}' does not move anything")
            by = tuple(w["by"]) if w.get("by") else None
            if by:
                s.need(*by)
            h0 = s.hits(path[0]); peak = {}; first = None
            for i, P in enumerate(path):
                h = s.hits(P)
                for k, v in h.items():
                    peak[k] = max(peak.get(k, 0), v)
                if h and first is None:
                    first = i
            strong = max(peak.values(), default=0) >= w.get("min_volume", s.a.min_block)
            right = not by or any(set(k.split("|")) == set(by) for k in peak)
            s.add("must_collide", w["label"], bool(peak) and not h0 and strong and right, blocked=bool(peak),
                  free_travel_mm=round(far * ((first or 0) - 1) / (len(path) - 1), 2) if first else (0 if first == 0 else round(far, 2)),
                  travel_mm=round(far, 2), peak_mm3=peak,
                  **({"note": "start pose already collides, so this proves nothing"} if h0 else {}),
                  **({"note": f"block is weaker than {s.a.min_block} mm3; a print would flex past it"} if peak and not strong else {}),
                  **({"note": f"blocked, but not by {by}"} if peak and not right else {}))
        if not s.mo.get("must_collide"):
            s.warn("no must_collide moves given: nothing proves the blocks really block")

        s.assembly()

        for (a, b), (g, where) in sorted(clear.items(), key=lambda x: x[1][0]):
            exempt = frozenset((a, b)) in s.allow
            s.add("clearance", f"{a} | {b}", g >= s.minc - 1e-4 or exempt,
                  min_gap_mm=(round(g, 3) if g < 3 else ">=3"), at=where, need=s.minc, **({"exempt": "allow_contact"} if exempt else {}))
        s.info["fixed_pairs_not_gap_checked"] = [f"{a}|{b}" for a, b in itertools.combinations(s.names, 2) if (a, b) not in clear]

    def assembly(s):
        asm = s.mo.get("assembly", [])
        if not asm:
            s.warn("no assembly list: insertion is NOT checked"); return
        later = []
        for i, e in enumerate(asm):
            g = e["part"] if isinstance(e["part"], list) else [e["part"]]
            s.need(*g); later.append(g)
        dup = [n for n in s.names if sum(n in g for g in later) > 1]
        if dup:
            raise InputError(f"assembly lists {dup} twice")
        base = [n for n in s.names if not any(n in g for g in later)]
        placed = list(base)
        for i, e in enumerate(asm):
            g = later[i]
            poses = s.state(e["state"]) if "state" in e else s.states[next(iter(s.states))]
            P0 = s.mats(poses)
            segs = e.get("path") or [{"direction": e["direction"], "distance": e["distance"]}]
            off, legs = np.zeros(3), []
            for sg in reversed(segs):     # walk back from the seated pose
                d = np.array(sg["direction"], float)
                if np.linalg.norm(d) < 1e-9 or sg["distance"] <= 0:
                    raise InputError(f"assembly {g}: zero direction or distance")
                v = d / np.linalg.norm(d) * sg["distance"]
                legs.append((off.copy(), off - v)); off = off - v
            bad, n = {}, 0
            for o0, o1 in legs:
                N = math.ceil(np.linalg.norm(o1 - o0) / s.a.max_step)
                for k in range(N + 1):
                    P = dict(P0); n += 1
                    for x in g:
                        P[x] = P0[x].copy(); P[x][:3, 3] += o0 + (o1 - o0) * k / N
                    for a in g:
                        for b in placed:
                            v = s.vol(a, b, P)
                            if not v <= s.tol:
                                bad[f"{a}|{b}"] = max(bad.get(f"{a}|{b}", 0), round(v, 4))
            # is the start really outside? compare boxes
            stuck = []
            for a in g:
                A = trimesh.transform_points(s.mesh[a].vertices, P0[a]) + off
                for b in placed:
                    B = trimesh.transform_points(s.mesh[b].vertices, P0[b])
                    if (A.min(0) < B.max(0)).all() and (B.min(0) < A.max(0)).all():
                        stuck.append(b)
            lab = f"{i + 1}. {'+'.join(g)}"
            s.add("assembly", lab, not bad, samples=n, against=len(placed), **({"peak_mm3": bad} if bad else {}))
            if stuck:
                s.warn(f"assembly {lab}: start pose is still inside the bounding box of {stuck}; increase distance to prove it comes from outside")
            placed += g


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("folder"); ap.add_argument("--motion", help="default <folder>/motion.json; absent = mesh and overlap checks only")
    ap.add_argument("--tolerance", type=float, help="interpenetration mm3 allowed (default 0.01)")
    ap.add_argument("--min-clearance", type=float, help="mm between moving pairs (default 0.25)")
    ap.add_argument("--max-step", type=float, default=0.5, help="mm of motion between sweep samples")
    ap.add_argument("--min-block", type=float, default=1.0, help="mm3 of overlap a must_collide block needs")
    ap.add_argument("--gap-samples", type=int, default=7, help="poses per sweep where clearance is measured")
    ap.add_argument("--bed", type=float, default=220); ap.add_argument("--max-height", type=float, default=250)
    ap.add_argument("--json", help="write full results here"); ap.add_argument("--quiet", action="store_true", help="print failures only")
    a = ap.parse_args()
    try:
        mp = a.motion or os.path.join(a.folder, "motion.json")
        if a.motion and not os.path.isfile(mp):
            raise InputError(f"no {mp}")
        mo = json.load(open(mp)) if os.path.isfile(mp) else {}
        if not mo:
            print("WARN  no motion.json: only mesh and as-modelled overlap checks run")
        c = Checker(a.folder, mo, a); c.run()
    except (InputError, KeyError, json.JSONDecodeError) as e:
        print(f"INPUT ERROR  {type(e).__name__}: {e}"); sys.exit(2)
    bad = [r for r in c.results if not r["ok"]]
    if a.json:
        json.dump(dict(ok=not bad, results=c.results, warnings=c.warnings, info=c.info), open(a.json, "w"), indent=1)
    print(f"\n{'FAIL' if bad else 'OK'}: {len(c.results) - len(bad)} passed, {len(bad)} failed, {len(c.warnings)} warnings")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
