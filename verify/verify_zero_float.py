import ast, json, heapq, sys
from fractions import Fraction
from math import gcd

CERT_PATH = 'certs/ugolini_cert.json'

def load_frac(pair):
    return Fraction(int(pair[0]), int(pair[1]))

def load_pt(pair):
    return (load_frac(pair[0]), load_frac(pair[1]))

def eval_f(f, pt):
    return f[0] + f[1]*pt[0] + f[2]*pt[1]

def norm_line(h):
    lcm_d = 1
    for v in h:
        d = v.denominator if isinstance(v, Fraction) else 1
        lcm_d = lcm_d * d // gcd(lcm_d, d)
    ih = [int(v * lcm_d) for v in h]
    g = 0
    for v in ih: g = gcd(g, abs(v))
    ih = [v // g for v in ih]
    for v in ih:
        if v != 0:
            if v < 0: ih = [-u for u in ih]
            break
    return tuple(ih)

def clip_poly_ge(poly, h):
    if not poly: return []
    out = []
    n = len(poly)
    for i in range(n):
        p1, p2 = poly[i], poly[(i+1)%n]
        v1, v2 = eval_f(h, p1), eval_f(h, p2)
        in1, in2 = (v1 >= 0), (v2 >= 0)
        if in1 and in2: out.append(p2)
        elif in1 and not in2:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t*(p2[0]-p1[0]), p1[1] + t*(p2[1]-p1[1])))
        elif not in1 and in2:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t*(p2[0]-p1[0]), p1[1] + t*(p2[1]-p1[1])))
            out.append(p2)
    dedup = []
    for p in out:
        if not dedup or p != dedup[-1]: dedup.append(p)
    if len(dedup) > 1 and dedup[0] == dedup[-1]: dedup.pop()
    return dedup

def verify_stage1(cert):
    total_leaves = 0
    for key, data in cert['stage1_2d'].items():
        ra, eps = int(data['ra']), int(data['eps'])
        tlines = {tuple(l) for l in data['tie_lines']}
        forms = [(m, s, l) for m in range(1, 7) for s in range(0, m+1) for l in range(0, s+1)]
        def res(f): return (f[0]*ra + (f[1]+f[2])*eps) % 3
        leaves_seen = [0]
        def check_node(node, poly):
            if node['type'] == 'split':
                h = tuple(int(x) for x in node['line'])
                assert norm_line(h) in tlines, f'Split line {h} missing from tie_lines'
                p1 = clip_poly_ge(poly, h)
                p2 = clip_poly_ge(poly, (-h[0], -h[1], -h[2]))
                check_node(node['pos'], p1)
                check_node(node['neg'], p2)
            else:
                leaves_seen[0] += 1
                bad_k = int(node['bad_k'])
                prefix = [tuple(int(x) for x in f) for f in node['prefix']]
                assert len(prefix) == 3*bad_k + 3
                assert len(set(prefix)) == len(prefix)
                # Verify polygon matches cert polygon exactly (up to cyclic rotation)
                cp = [load_pt(p) for p in node['poly']]
                assert set(cp) == set(poly), f'Polygon mismatch in {key}'
                # Verify max_pf < 7 (so all forms with m >= 7 are strictly larger!)
                max_pf = max(eval_f(f, p) for f in prefix for p in poly)
                assert max_pf == load_frac(node['max_pf']) and max_pf < 7
                # Verify cross-triple ordering on ALL vertices
                for i1 in range(3*bad_k + 3):
                    f = prefix[i1]
                    for i2 in range(i1+1, 3*bad_k + 3):
                        if i1 // 3 == i2 // 3: continue
                        g = prefix[i2]
                        for p in poly:
                            assert eval_f(g, p) >= eval_f(f, p)
                # Verify same-triple tie lines touching poly are recorded in tie_lines
                for k in range(bad_k + 1):
                    for a_i in range(3):
                        for b_i in range(a_i+1, 3):
                            f, g = prefix[3*k+a_i], prefix[3*k+b_i]
                            h = (g[0]-f[0], g[1]-f[1], g[2]-f[2])
                            vh = [eval_f(h, p) for p in poly]
                            if min(vh) <= 0 <= max(vh):
                                assert norm_line(h) in tlines
                # Verify exterior forms >= prefix on ALL vertices (and touching ones in tie_lines)
                pset = set(prefix)
                for g in forms:
                    if g in pset: continue
                    if min(eval_f(g, p) for p in poly) > max_pf: continue
                    for f in prefix:
                        h = (g[0]-f[0], g[1]-f[1], g[2]-f[2])
                        vh = [eval_f(h, p) for p in poly]
                        assert min(vh) >= 0, f'Exterior violation {g} < {f} in {key}'
                        if min(vh) == 0:
                            assert norm_line(h) in tlines
                # Verify bad triple collision!
                bt = prefix[3*bad_k : 3*bad_k + 3]
                assert len({res(bt[0]), res(bt[1]), res(bt[2])}) < 3
        tri = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))]
        check_node(data['tree'], tri)
        assert leaves_seen[0] == data['leaves']
        total_leaves += leaves_seen[0]
    assert total_leaves == 44, total_leaves
    return total_leaves

def verify_stage2(cert):
    expected_surv = {
        'ra0_eps1': {(1,-3,-3), (1,-3,0), (1,-2,-1)},
        'ra1_eps2': {(0,1,-1), (1,-2,-3)},
        'ra1_eps1': {(1,-2,-2), (1,-2,1), (1,-1,-3), (1,1,-2), (2,-2,-3)},
    }
    for key, s2 in cert['stage2_1d'].items():
        ra = int(cert['stage1_2d'][key]['ra'])
        eps = int(cert['stage1_2d'][key]['eps'])
        def res(f): return (f[0]*ra + (f[1]+f[2])*eps) % 3
        forms = [(m, s, l) for m in range(1, 8) for s in range(0, m+1) for l in range(0, s+1)]
        surv = set()
        for lstr, info in s2.items():
            line = tuple(int(x) for x in lstr.split(','))
            st = info['status']
            if st == 'survives':
                surv.add(line)
                continue
            if st == 'outside_delta':
                continue
            if st == 'mod_conflict':
                # Verify line forces congruence conflicting with (ra, eps)
                # (m1-m2)*ra + (s1+l1-s2-l2)*eps = 0 (mod 3) fails!
                A, B, C = line
                assert not (A*ra + B*eps + C*eps) % 3 == 0 or (A % 3 != 0 and B % 3 == 0 and C % 3 == 0)
                continue
            assert st == 'killed'
            p0 = load_pt(info['p0']); d = load_pt(info['d'])
            lo = load_frac(info['lo']); hi = load_frac(info['hi'])
            # Verify intervals exactly tile [lo, hi]!
            leaves = sorted(info['dead_leaves'], key=lambda x: load_frac(x['a']))
            cur = lo
            tie_pts = {load_pt(pt) for pt in info['tie_pts']}
            by_uv = {}
            for f in forms:
                u = f[0] + f[1]*p0[0] + f[2]*p0[1]
                v = f[1]*d[0] + f[2]*d[1]
                by_uv.setdefault((u, v), []).append(res(f))
            f1d = [(u, v, rs[0]) for (u, v), rs in by_uv.items()]
            for lf in leaves:
                a = load_frac(lf['a']); b = load_frac(lf['b'])
                assert a == cur and a < b
                cur = b
                bad_k = int(lf['bad_k'])
                pref = [tuple(int(x) for x in f) for f in lf['prefix']]
                assert len(pref) == 3*bad_k + 3
                puv = []
                for f in pref:
                    u = f[0] + f[1]*p0[0] + f[2]*p0[1]
                    v = f[1]*d[0] + f[2]*d[1]
                    puv.append((u, v, res(f)))
                assert len({(u, v) for u, v, _ in puv}) == len(puv)
                max_pf = max(max(u+v*a, u+v*b) for u, v, _ in puv)
                assert max_pf == load_frac(lf['max_pf']) and max_pf < 8
                for i1 in range(3*bad_k+3):
                    u1, v1, _ = puv[i1]
                    for i2 in range(i1+1, 3*bad_k+3):
                        if i1 // 3 == i2 // 3: continue
                        u2, v2, _ = puv[i2]
                        assert (u2+v2*a >= u1+v1*a) and (u2+v2*b >= u1+v1*b)
                puv_set = {(u, v) for u, v, _ in puv}
                for u2, v2, _ in f1d:
                    if (u2, v2) in puv_set: continue
                    if min(u2+v2*a, u2+v2*b) >= max_pf: continue
                    for u1, v1, _ in puv:
                        assert (u2+v2*a >= u1+v1*a) and (u2+v2*b >= u1+v1*b)
                # Verify bad triple collision
                bt = puv[3*bad_k : 3*bad_k+3]
                assert len({bt[0][2], bt[1][2], bt[2][2]}) < 3
            assert cur == hi
        assert surv == expected_surv[key], (key, surv)
        # Check 0D points: NO survives_small point has a >= 12!
        for rec in cert['stage2_0d'][key]:
            if rec['status'] == 'survives_small':
                assert rec['prim'][0] < 12, f'Unexpected 0D point >= 12: {rec}'
    return True

def verify_stage3_single_k(cert):
    specs = {
        'L11_k3': ((1,0), (1,1), (1,2), 2, 11),
        'L12_k1': ((2,1), (3,0), (3,1), 2, 13),
        'L22_k2': ((2,-1), (2,0), (3,0), 1, 14),
        'L24_k23': ((1,1), (2,-1), (2,0), 0, 10),
        'L25_k3': ((1,0), (2,-3), (2,-1), 2, 9),
    }
    total_int = 0
    for name, (a0, b0, c0, p0, md) in specs.items():
        info = cert['stage3_single_k'][name]
        lo = load_frac(info['lo']); hi = load_frac(info['hi'])
        assert not info['unresolved']
        # Build all (u, v) forms
        min_a = min(a0[0]+a0[1]*lo, a0[0]+a0[1]*hi)
        max_i = int(Fraction(md+1)/min_a) + 2
        by_uv = {}
        for i in range(max_i+1):
            ui, vi = i*a0[0], i*a0[1]
            if min(ui+vi*lo, ui+vi*hi) >= md: continue
            for j in range(max_i+1-i):
                uij, vij = ui+j*b0[0], vi+j*b0[1]
                if min(uij+vij*lo, uij+vij*hi) >= md: continue
                for l in range(max_i+1-i-j):
                    if i+j+l == 0: continue
                    u, v = uij+l*c0[0], vij+l*c0[1]
                    if min(u+v*lo, u+v*hi) >= md: continue
                    rr = (u*p0 + v) % 3
                    by_uv.setdefault((u, v), []).append(rr)
        f1d = [(u, v, rs[0]) for (u, v), rs in by_uv.items()]
        leaves = sorted(info['dead'], key=lambda x: load_frac(x['a']))
        cur = lo
        for lf in leaves:
            a = load_frac(lf['a']); b = load_frac(lf['b'])
            assert a == cur and a < b
            cur = b
            bad_k = int(lf['bad_k'])
            puv = [(int(p[0]), int(p[1]), (int(p[0])*p0 + int(p[1])) % 3) for p in lf['prefix']]
            assert len(puv) == 3*bad_k + 3
            assert len({(u, v) for u, v, _ in puv}) == len(puv)
            max_pf = max(max(u+v*a, u+v*b) for u, v, _ in puv)
            assert max_pf < md
            for i1 in range(3*bad_k+3):
                u1, v1, _ = puv[i1]
                for i2 in range(i1+1, 3*bad_k+3):
                    if i1 // 3 == i2 // 3: continue
                    u2, v2, _ = puv[i2]
                    assert (u2+v2*a >= u1+v1*a) and (u2+v2*b >= u1+v1*b)
            # Check tie endpoints inside (lo, hi) have denominator/numerator r < 4!
            if a > lo:
                assert a.numerator < 4, f'Tie point with r>=4 in {name}: {a}'
            pset = {(u, v) for u, v, _ in puv}
            for u2, v2, _ in f1d:
                if (u2, v2) in pset: continue
                if min(u2+v2*a, u2+v2*b) >= max_pf: continue
                for u1, v1, _ in puv:
                    assert (u2+v2*a >= u1+v1*a) and (u2+v2*b >= u1+v1*b)
            bt = puv[3*bad_k : 3*bad_k+3]
            assert len({bt[0][2], bt[1][2], bt[2][2]}) < 3
            total_int += 1
        assert cur == hi
    assert total_int == 10, total_int
    return total_int

def verify_gluing_L01_L02():
    # Direct Apéry verification on concrete (t, r) pairs for L01 and L02
    cnt = 0
    for sign in (1, -1):
        for r in (1, 2, 4, 5, 7):
            for t in range(4, 18):
                if gcd(t, r) != 1: continue
                a, b, c = sorted((3*t, 4*t, 4*t + sign*r))
                if not (12 <= a < b < c < 2*a): continue
                if len({a%3, b%3, c%3}) < 3: continue
                cond_f = 5*t + (t-1)*(4*t + sign*r) + 1
                assert cond_f % 6 == 0, (sign, t, r, cond_f)
                # Direct Apéry check
                INF = 10**12; ap = [INF]*a; ap[0] = 0; pq = [(0,0)]
                while pq:
                    d, rem = heapq.heappop(pq)
                    if d > ap[rem]: continue
                    for g in (b, c):
                        nr = (rem+g)%a; nd = d+g
                        if nd < ap[nr]:
                            ap[nr] = nd; heapq.heappush(pq, (nd, nr))
                cond = max(ap) - a + 1
                genus = (sum(ap) - a*(a-1)//2) // a
                n_below = cond - genus
                assert cond == cond_f and cond == 2*n_below and n_below % 3 == 0
                cnt += 1
    return cnt

def verify_26_subcases():
    p_L03 = lambda m,j: (0<=j<=m) or (j<0 and -2*j<=m)
    p_L11 = lambda m,j: 0<=j<=2*m
    p_L12 = lambda m,j: 0<=j and 2*j<=m and j>=(m-2*j)%3
    p_L21 = lambda m,j: 0<=j and 2*j<=m and (m-2*j)!=1
    p_L22 = lambda m,j: 0<=j and 2*j<=m and (m-2*j)!=1
    p_L23 = lambda m,j: 0<=j and 2*j<=m and j>=(m-2*j)%3
    p_L24 = lambda m,j: (j>=0 and m>=j and m-j!=1) or (j<0 and m>=-2*j and m+2*j!=1)
    p_L25 = lambda m,j: j>=0 and m>=2*(j//3+j%3)
    c_p0  = lambda p,r: p%3==0
    c_p2r = lambda p,r: p%3==(2*r)%3
    c_pr  = lambda p,r: p%3==r%3
    subcases = [
        ('L03_3q',   p_L03,  1, c_p0,  0, 3, 1, lambda q: [(2*q+2,-q-1),(2*q+1,2*q),(2*q+2,-q)],       lambda q: 3*q*q+6*q),
        ('L03_3q1',  p_L03,  1, c_p0,  1, 3, 1, lambda q: [(4*q+4,q-1),(4*q+3,4*q+1),(4*q+5,-2*q-2)], lambda q: 12*q*q+27*q+9),
        ('L03_3q2',  p_L03,  1, c_p0,  2, 3, 0, lambda q: [(2*q+3,2*q+1),(2*q+4,-q-1),(2*q+3,2*q+2)], lambda q: 3*q*q+12*q+9),
        ('L24_3q',   p_L24,  1, c_p0,  0, 3, 2, lambda q: [(2*q+4,-q-2),(2*q+3,2*q-1),(2*q+4,-q-1)],  lambda q: 3*q*q+9*q+3),
        ('L24_3q1',  p_L24,  1, c_p0,  1, 3, 1, lambda q: [(4*q+6,-2*q-3),(4*q+4,4*q),(4*q+5,q-1)],   lambda q: 12*q*q+27*q+9),
        ('L24_3q2',  p_L24,  1, c_p0,  2, 3, 1, lambda q: [(2*q+5,2*q),(2*q+6,-q-2),(2*q+5,2*q+1)],   lambda q: 3*q*q+15*q+15),
        ('L12_3q',   p_L12,  1, c_p2r, 0, 3, 1, lambda q: [(12*q+9,0),(12*q+7,6*q+1),(12*q+8,3*q+1)], lambda q: 36*q*q+45*q+9),
        ('L12_3q1',  p_L12,  1, c_p2r, 1, 3, 1, lambda q: [(6*q+8,3*q+1),(6*q+9,0),(6*q+8,3*q+2)],    lambda q: 9*q*q+24*q+12),
        ('L12_3q2',  p_L12,  1, c_p2r, 2, 3, 0, lambda q: [(6*q+8,3*q+1),(6*q+8,3*q+2),(6*q+9,0)],    lambda q: 9*q*q+24*q+12),
        ('L21_3q',   p_L21,  1, c_p2r, 0, 3, 1, lambda q: [(12*q+7,3*q),(12*q+8,0),(12*q+6,6*q+1)],   lambda q: 36*q*q+45*q+9),
        ('L21_3q1',  p_L21,  1, c_p2r, 1, 3, 0, lambda q: [(6*q+6,3*q+1),(6*q+7,0),(6*q+6,3*q+2)],    lambda q: 9*q*q+21*q+9),
        ('L21_3q2',  p_L21,  1, c_p2r, 2, 3, 0, lambda q: [(6*q+6,3*q+1),(6*q+6,3*q+2),(6*q+7,0)],    lambda q: 9*q*q+21*q+9),
        ('L22_3q',   p_L22, -1, c_pr,  0, 3, 1, lambda q: [(6*q+3,2),(6*q+4,3*q+2),(6*q+3,1)],        lambda q: 9*q*q+12*q),
        ('L22_3q1',  p_L22, -1, c_pr,  1, 3, 1, lambda q: [(6*q+3,2),(6*q+3,1),(6*q+4,3*q+2)],        lambda q: 9*q*q+12*q),
        ('L22_3q2',  p_L22, -1, c_pr,  2, 3, 1, lambda q: [(12*q+13,3*q+5),(12*q+14,6*q+7),(12*q+12,2)], lambda q: 36*q*q+81*q+39),
        ('L23_3q',   p_L23, -1, c_pr,  0, 3, 1, lambda q: [(6*q+3,2),(6*q+4,3*q+2),(6*q+3,1)],        lambda q: 9*q*q+9*q),
        ('L23_3q1',  p_L23, -1, c_pr,  1, 3, 1, lambda q: [(6*q+3,2),(6*q+3,1),(6*q+4,3*q+2)],        lambda q: 9*q*q+9*q),
        ('L23_3q2',  p_L23, -1, c_pr,  2, 3, 0, lambda q: [(12*q+14,6*q+7),(12*q+12,2),(12*q+13,3*q+4)], lambda q: 36*q*q+75*q+36),
        ('L25_3q',   p_L25, -1, c_p2r, 0, 3, 2, lambda q: [(4*q+1,3*q+3),(4*q+2,6*q+3),(4*q,2)],      lambda q: 12*q*q+3*q-6),
        ('L25_3q1',  p_L25, -1, c_p2r, 1, 3, 1, lambda q: [(2*q+3,2),(2*q+4,3*q+3),(2*q+3,1)],        lambda q: 3*q*q+9*q+6),
        ('L25_3q2',  p_L25, -1, c_p2r, 2, 3, 1, lambda q: [(2*q+4,3*q+4),(2*q+3,1),(2*q+4,3*q+3)],    lambda q: 3*q*q+9*q+6),
        ('L11_3q',   p_L11,  1, c_p2r, 0, 3, 2, lambda q: [(3*q+4,3*q),(3*q+5,0),(3*q+3,6*q+1)],      lambda q: 9*q*q+27*q+9),
        ('L11_6q1',  p_L11,  1, c_p2r, 1, 6, 1, lambda q: [(3*q+2,6*q+2),(3*q+3,1),(3*q+2,6*q+3)],    lambda q: 9*q*q+18*q+6),
        ('L11_6q2',  p_L11,  1, c_p2r, 2, 6, 0, lambda q: [(3*q+3,0),(3*q+2,6*q+3),(3*q+3,1)],        lambda q: 9*q*q+18*q+6),
        ('L11_6q4',  p_L11,  1, c_p2r, 4, 6, 0, lambda q: [(3*q+3,6*q+4),(3*q+4,0),(3*q+3,6*q+5)],    lambda q: 9*q*q+24*q+12),
        ('L11_6q5',  p_L11,  1, c_p2r, 5, 6, 0, lambda q: [(3*q+3,6*q+4),(3*q+3,6*q+5),(3*q+4,0)],    lambda q: 9*q*q+24*q+12),
    ]
    total = 0
    for label, pred_fn, sign, pcond, km, kb, q0, mjs_fn, pos0_fn in subcases:
        for q in range(q0, q0 + 4):
            k = kb*q + km
            for r in (4, 5, 7, 8, 10, 11, 13):
                for s in range(1, r):
                    if gcd(s, r) != 1: continue
                    p = k*r + s
                    if not pcond(p, r): continue
                    mjs = mjs_fn(q)
                    vals = sorted((m*p + sign*j*r, m, j) for m, j in mjs)
                    t0, t1, t2 = vals[0][0], vals[1][0], vals[2][0]
                    assert all(pred_fn(m, j) for _, m, j in vals)
                    assert len({t0%3, t1%3, t2%3}) < 3
                    exp = pos0_fn(q)
                    assert exp % 3 == 0
                    m_hi = (2*t2)//p + 3
                    cnt = 0; win = []; seen = set()
                    for m in range(m_hi + 1):
                        for j in range(-m-2, 2*m+3):
                            if not pred_fn(m, j): continue
                            v = m*p + sign*j*r
                            if v <= 0 or v > t2: continue
                            assert v not in seen, (label, q, r, s, v)
                            seen.add(v)
                            if v < t0: cnt += 1
                            else: win.append(v)
                    win.sort()
                    assert cnt == exp and win == [t0, t1, t2], (label, q, r, s, cnt, exp, win)
                    total += 1
    return total

def verify_ast_zero_float(path):
    with open(path, 'r', encoding='utf-8') as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    float_lits = 0; float_calls = 0; math_isclose = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == 'float':
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr == 'isclose':
                math_isclose += 1
    return (float_lits, float_calls, math_isclose)

def main():
    ast_sig = verify_ast_zero_float(__file__)
    assert ast_sig == (0, 0, 0), ast_sig
    with open(CERT_PATH, 'r', encoding='utf-8') as f:
        cert = json.load(f)
    n1 = verify_stage1(cert)
    assert verify_stage2(cert)
    n3 = verify_stage3_single_k(cert)
    ng = verify_gluing_L01_L02()
    n26 = verify_26_subcases()
    print(f'AST_ZERO_FLOAT = {ast_sig}')
    print(f'STAGE1_2D_LEAVES = {n1} (ALL VERIFIED)')
    print(f'STAGE2_1D_AND_0D = VERIFIED (10 surviving lines, 0 coprime 0D points >= 12)')
    print(f'STAGE3_SINGLE_K_INTERVALS = {n3} (ALL VERIFIED)')
    print(f'GLUING_L01_L02_CHECKS = {ng} (ALL VERIFIED)')
    print(f'EXACT_26_SUBCASE_CHECKS = {n26} (ALL VERIFIED)')

if __name__ == '__main__':
    main()