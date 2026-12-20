import json
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 55

with open('certs/ugolini_cert.json', 'r', encoding='utf-8') as f:
    cert = json.load(f)

def mp_frac(pair):
    return mp.mpf(int(pair[0])) / mp.mpf(int(pair[1]))

def poly_area_mp(poly):
    n = len(poly)
    s = mp.mpf(0)
    for i in range(n):
        x1, y1 = poly[i]; x2, y2 = poly[(i+1)%n]
        s += x1*y2 - x2*y1
    return abs(s) / 2

def collect_leaves(node):
    if node['type'] == 'leaf': return [node]
    return collect_leaves(node['pos']) + collect_leaves(node['neg'])

# High-precision numerical cross-check: sum of 2D leaf areas == 1/2 to 50 digits!
for key in ('ra0_eps1', 'ra1_eps2', 'ra1_eps1'):
    leaves = collect_leaves(cert['stage1_2d'][key]['tree'])
    tot = mp.mpf(0)
    for lf in leaves:
        poly = [(mp_frac(p[0]), mp_frac(p[1])) for p in lf['poly']]
        tot += poly_area_mp(poly)
        # Check prefix order at polygon centroid to 50 digits
        cx = sum(p[0] for p in poly) / len(poly)
        cy = sum(p[1] for p in poly) / len(poly)
        for f in lf['prefix']:
            val = mp.mpf(f[0]) + mp.mpf(f[1])*cx + mp.mpf(f[2])*cy
            assert val < mp.mpf(7)
    err = abs(tot - mp.mpf('0.5'))
    assert err < mp.mpf('1e-50'), f'{key}: err={err}'
    print(f'MPMATH_50D [{key}]: area_sum = {mp.nstr(tot, 50)}, |err| = {mp.nstr(err, 6)}')

# Check Stage 3 interval length sums to 50 digits
for name, info in cert['stage3_single_k'].items():
    lo = mp_frac(info['lo']); hi = mp_frac(info['hi'])
    tot = sum((mp_frac(lf['b']) - mp_frac(lf['a']) for lf in info['dead']), mp.mpf(0))
    err = abs(tot - (hi - lo))
    assert err < mp.mpf('1e-50'), f'{name}: err={err}'
    print(f'MPMATH_50D [{name}]: len_err = {mp.nstr(err, 6)}')

print('MPMATH_50D_CROSSCHECK = PASS')