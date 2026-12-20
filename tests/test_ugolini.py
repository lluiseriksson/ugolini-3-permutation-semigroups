import json, heapq
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'verify'))
import verify_zero_float as vzf

def test_ast_zero_float():
    sig = vzf.verify_ast_zero_float(str(ROOT / 'verify' / 'verify_zero_float.py'))
    assert sig == (0, 0, 0)

def test_stage1_44_leaves():
    cert = json.loads((ROOT / 'certs' / 'ugolini_cert.json').read_text(encoding='utf-8'))
    assert vzf.verify_stage1(cert) == 44

def test_stage2_10_lines_and_0d():
    cert = json.loads((ROOT / 'certs' / 'ugolini_cert.json').read_text(encoding='utf-8'))
    assert vzf.verify_stage2(cert) is True

def test_stage3_single_k_10_intervals():
    cert = json.loads((ROOT / 'certs' / 'ugolini_cert.json').read_text(encoding='utf-8'))
    assert vzf.verify_stage3_single_k(cert) == 10

def test_gluing_L01_L02():
    assert vzf.verify_gluing_L01_L02() == 35

def test_all_26_subcases():
    assert vzf.verify_26_subcases() == 1456

def is_3perm_full(a, b, c):
    if not (1 <= a < b < c < 2*a) or gcd(gcd(a, b), c) != 1:
        return False
    if len({a%3, b%3, c%3}) < 3:
        return False
    INF = 10**12; ap = [INF]*a; ap[0] = 0; pq = [(0,0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > ap[r]: continue
        for g in (b, c):
            nr = (r+g)%a; nd = d+g
            if nd < ap[nr]:
                ap[nr] = nd; heapq.heappush(pq, (nd, nr))
    lim = max(ap) + 2*a + 6
    elems = []
    for r in range(a):
        v = ap[r]
        while v <= lim:
            elems.append(v); v += a
    elems.sort()
    return elems[1:4] == [a, b, c] and all(
        len({elems[3*i+1]%3, elems[3*i+2]%3, elems[3*i+3]%3}) == 3
        for i in range((len(elems)-1)//3)
    )

def test_all_16_families_sufficient():
    fams = [
        lambda k: (3*k, 3*k+1, 6*k-1),      # H1
        lambda k: (6*k+1, 6*k+2, 9*k+3),    # H2
        lambda k: (6*k+1, 9*k+2, 9*k+3),    # H3
        lambda k: (6*k+1, 6*k+3, 6*k+5),    # H4
        lambda k: (6*k+1, 12*k-4, 12*k),    # H5 (k>=2)
        lambda k: (3*k+1, 6*k-1, 6*k),      # H6
        lambda k: (3*k+2, 3*k+3, 3*k+4),    # H7
        lambda k: (12*k+2, 12*k+4, 18*k+3), # H8
        lambda k: (3*k+2, 6*k+1, 6*k+3),    # H9
        lambda k: (6*k+3, 6*k+5, 12*k+4),   # H10
        lambda k: (6*k+4, 6*k+5, 9*k+6),    # H11
        lambda k: (12*k+4, 18*k+3, 18*k+5), # H12
        lambda k: (6*k+5, 9*k+6, 9*k+7),    # H13
        lambda k: (6*k+5, 12*k+4, 12*k+6),  # H14
        lambda k: (12*k+8, 12*k+10, 18*k+15), # H15
        lambda k: (12*k+8, 18*k+13, 18*k+15), # H16
    ]
    for idx, fn in enumerate(fams, 1):
        k0 = 2 if idx == 5 else 1
        for k in range(k0, k0 + 4):
            assert is_3perm_full(*fn(k)), (idx, k, fn(k))

def test_small_a_le_11_exact():
    found = []
    for a in range(1, 12):
        for b in range(a+1, 2*a):
            for c in range(b+1, 2*a):
                if is_3perm_full(a, b, c):
                    found.append((a, b, c))
    assert len(found) == 20
    assert (11, 13, 21) in found