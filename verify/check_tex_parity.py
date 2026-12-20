"""Parse tables and numbers directly from paper/main.tex and verify exact parity
against certs/ugolini_cert.json, lean/Ugolini3Perm.lean, and exact semigroup arithmetic."""
import json
import math
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
with open(os.path.join(ROOT, "paper", "main.tex"), "r", encoding="utf-8") as f:
    tex = f.read()
with open(os.path.join(ROOT, "certs", "ugolini_cert.json"), "r", encoding="utf-8") as f:
    cert = json.load(f)
with open(os.path.join(ROOT, "lean", "Ugolini3Perm.lean"), "r", encoding="utf-8") as f:
    lean_src = f.read()

# 1. Hygiene checks
assert tex.count(r"\documentclass") == 1, "Multiple documentclass found"
assert not re.findall(r"--|\u2014|\u2013", tex), "Forbidden dash found in main.tex"
assert "Llu\u00eds" not in tex and "Llu\\'is" not in tex, "Accented author name found"
assert "axiom-free" not in tex.lower(), "Avoid claiming axiom-free"

# 2. Cert counts and Lean theorem count
c_leaves = [cert["stage1_2d"][k]["leaves"] for k in ("ra0_eps1", "ra1_eps2", "ra1_eps1")]
c_ties = [len(cert["stage1_2d"][k]["tie_lines"]) for k in ("ra0_eps1", "ra1_eps2", "ra1_eps1")]
c_maxk = [cert["stage1_2d"][k]["max_bad_k"] for k in ("ra0_eps1", "ra1_eps2", "ra1_eps1")]
c_pts = [len(cert["stage2_0d"][k]) for k in ("ra0_eps1", "ra1_eps2", "ra1_eps1")]
assert c_leaves == [8, 8, 28] and sum(c_leaves) == 44
assert c_ties == [33, 34, 68] and sum(c_ties) == 135
assert c_maxk == [6, 6, 12]
assert c_pts == [16, 12, 45] and sum(c_pts) == 73
assert len(cert["stage3_single_k"]) == 5

lean_thms = re.findall(r"^theorem\s+([A-Za-z0-9_]+)", lean_src, re.M)
assert len(lean_thms) == 111, f"Lean theorem count {len(lean_thms)} != 111"
assert "$111$" in tex, "111 not found in main.tex"
for s in ("$44$", "$8+8+28$", "$135$", "$73$", "$33 + 34 + 68 = 135$", "$16 + 12 + 45 = 73$", "1{,}456", "$568$", "$20$"):
    assert s in tex, f"Missing expected literal {s} in main.tex"

# 3. Verify Stage 1 leaf 0 in tree
def find_first_leaf(node):
    if node.get("type") == "leaf":
        return node
    return find_first_leaf(node["neg"]) if node.get("neg", {}).get("type") == "leaf" else find_first_leaf(node["pos"])

def first_leaf_dfs(node):
    if node.get("type") == "leaf":
        return node
    return first_leaf_dfs(node["pos"])

l0 = first_leaf_dfs(cert["stage1_2d"]["ra0_eps1"]["tree"])
assert l0["bad_k"] == 2, f"leaf0 bad_k={l0['bad_k']}"
assert [list(x) for x in l0["prefix"][-3:]] == [[3, 0, 0], [2, 2, 0], [2, 2, 1]], l0["prefix"][-3:]
print(f"LEAF0_VERIFIED: D={4} verts={l0['poly']} bad_k={l0['bad_k']} last3={l0['prefix'][-3:]}")

# 4. Exact semigroup helpers
def in_J(line, m, j):
    if m < 1:
        return False
    if line == "L03":
        return (0 <= j <= m) or (j < 0 and -2 * j <= m)
    if line == "L11":
        return 0 <= j <= 2 * m
    if line in ("L12", "L23"):
        return j >= 0 and 2 * j <= m and (m - 2 * j) % 3 <= j
    if line in ("L21", "L22"):
        return j >= 0 and 2 * j <= m and (m - 2 * j) != 1
    if line == "L24":
        return (j >= 0 and m - j >= 0 and m - j != 1) or (j < 0 and m + 2 * j >= 0 and m + 2 * j != 1)
    if line == "L25":
        return j >= 0 and m >= 2 * (j // 3 + j % 3)
    raise ValueError(line)

def sigma_of(line):
    return -1 if line in ("L22", "L23", "L25") else 1

def p_mod3(line, r):
    if line in ("L03", "L24"):
        return 0
    if line in ("L22", "L23"):
        return r % 3
    return (2 * r) % 3

def J_list(line, m):
    lo = -(m // 2) - 1 if line in ("L03", "L24") else 0
    hi = 2 * m + 1 if line in ("L11", "L25") else m + 1
    return [j for j in range(lo, hi) if in_J(line, m, j)]

def S_closed(line, M):
    if M <= 0:
        return 0
    if line == "L03":
        return M * (M + 3) // 2 + (M // 2) * ((M // 2) + (M % 2))
    if line == "L11":
        return M * (M + 2)
    if line in ("L12", "L23"):
        if M < 6:
            return [0, 0, 1, 3, 4, 6][M]
        u, t = divmod(M, 6)
        return 9 * u * u + [1, 3 * u, 6 * u + 1, 9 * u + 3, 12 * u + 4, 15 * u + 6][t]
    if line in ("L21", "L22"):
        u = M // 2
        return u * (u + 1) if M % 2 == 0 else u * (u + 2)
    if line in ("L24", "L25"):
        if M == 1:
            return 1
        u = M // 2
        return 3 * u * u + 1 if M % 2 == 0 else 3 * u * u + 3 * u + 1
    raise ValueError(line)

def eval_poly(expr, q):
    e = expr.replace("{+}", "+").replace("{-}", "-").replace("q^2", "q*q")
    e = re.sub(r"(\d)q", r"\1*q", e).replace(" ", "")
    return eval(e, {"q": q})

def parse_pair_list(s):
    return [(m.group(2).strip(), m.group(3).strip(), m.group(1) is not None)
            for m in re.finditer(r"(\\mathbf\{)?\(([^,]+),([^)]+)\)", s)]

# 5. Parse and verify ALL 26 rows of Table tab:subcases
tab = tex.split(r"\label{tab:subcases}")[1].split(r"\bottomrule")[0]
rows = [ln.strip() for ln in tab.splitlines() if ln.strip().startswith("$L_{")]
assert len(rows) == 26, f"Expected 26 rows, got {len(rows)}"

checks = 0
for row in rows:
    cols = [c.strip().rstrip("\\").strip() for c in row.split("&")]
    assert len(cols) == 7
    line = cols[0].replace("$", "").replace("{", "").replace("}", "").replace("_", "").replace(",", "")
    k_expr = cols[1].replace("$", "")
    q0 = int(cols[2].replace("$", ""))
    plist = parse_pair_list(cols[3])
    assert len(plist) == 3
    M_expr = cols[4].replace("$", "")
    part_expr = cols[5].replace("$", "")
    pos0_expr = cols[6].replace("$", "")
    sig = sigma_of(line)

    for q in range(q0, q0 + 6):
        M, p_sum, pos0 = eval_poly(M_expr, q), eval_poly(part_expr, q), eval_poly(pos0_expr, q)
        assert S_closed(line, M) + p_sum == pos0, f"POLY FAIL {line} {k_expr} q={q}"
        assert pos0 % 3 == 0

    for q in (q0, q0 + 1, q0 + 2):
        k = eval_poly(k_expr, q)
        for r in (4, 5, 7):
            s_cands = [1, r - 1] + ([2] if r == 5 else [2, 3, 4] if r == 7 else [])
            for s in s_cands:
                if math.gcd(s, r) != 1:
                    continue
                p = k * r + s
                if p % 3 != p_mod3(line, r):
                    continue
                pts = [(eval_poly(me, q), eval_poly(je, q), bld) for me, je, bld in plist]
                assert all(in_J(line, m, j) for m, j, _ in pts)
                vs = sorted((m * p + sig * j * r, m, j, bld) for m, j, bld in pts)
                t0, t1, t2 = vs[0][0], vs[1][0], vs[2][0]
                assert t0 < t1 < t2
                bvs = [x for x in vs if x[3]]
                assert len(bvs) == 2 and (bvs[0][0] - bvs[1][0]) % 3 == 0, f"COLL FAIL {line} {k_expr} q={q} r={r} s={s}: {vs}"
                M_full, pos0 = eval_poly(M_expr, q), eval_poly(pos0_expr, q)
                elems = []
                m_max = max(m for m, _, _ in pts) + 3
                for m in range(1, m_max + 1):
                    for j in J_list(line, m):
                        v = m * p + sig * j * r
                        if v <= t2:
                            elems.append((v, m, j))
                            if m <= M_full:
                                assert v < t0
                assert len(elems) == len({x[0] for x in elems})
                assert sum(1 for x in elems if x[0] < t0) == pos0
                assert sorted(x[0] for x in elems if t0 <= x[0] <= t2) == [t0, t1, t2]
                js = [x[2] for x in elems]
                assert max(js) - min(js) < p
                checks += 1

# 6. Check Table tab:lines has 10 rows, Table tab:families has 16 rows
lines_tab = tex.split(r"\label{tab:lines}")[1].split(r"\bottomrule")[0]
assert sum(1 for ln in lines_tab.splitlines() if ln.strip().startswith("$L_{")) == 10
fam_tab = tex.split(r"\label{tab:families}")[1].split(r"\bottomrule")[0]
assert sum(1 for ln in fam_tab.splitlines() if ln.strip().startswith("$H_{")) == 16


# 7. R2 parity assertions (22 small, 135=71+43+11+10, exact c=63, 10 Stage-3 rows)
for lit in ("$22$", "$71$", "$43$", "$11$", "$c(G) = 63$", "$F(G) = 73 - 11 = 62$"):
    assert lit in tex, f"Missing R2 literal {lit}"
s3_tab = tex.split(r"\label{tab:stage3}")[1].split(r"\bottomrule")[0]
assert sum(1 for ln in s3_tab.splitlines() if ln.strip().startswith("$L_{")) == 10
assert "c = 64" not in tex and "c=64" not in tex
print(f"CHECK_TEX_PARITY=OK (lean_thms={len(lean_thms)}, table_subcase_rows=26, concrete_table_checks={checks})")
