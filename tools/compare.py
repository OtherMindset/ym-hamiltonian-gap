#!/usr/bin/env python3
"""Compares regenerated outputs with the shipped certificates.  Python standard library only.

  compare.py bytes    NEW REF [--strict]   files or folders, byte for byte
  compare.py tables   NEW REF              level tables (format src/levels/FORMAT.md): byte for byte, else level by level
  compare.py energies NEW REF              trial-energy files of rig: byte for byte, else field by field
  compare.py cells    NEW REF              cell files (JSON): all fields except the run time "seconds"

Exit status 0 unless --strict is given and something differs, or a file of REF is missing in NEW.
A difference is not by itself an error of the certificate: trial vectors and eigenvectors proposed in floating point
may differ between machines, and every enclosure computed from them is valid by itself.  REPRODUCE.md says which
files are expected to be identical.  Each call appends one summary line to build/COMPARISON.txt if that folder exists."""
import sys, os, json, hashlib
from fractions import Fraction as Fr
from decimal import Decimal

def files(p):
    if os.path.isfile(p): return {os.path.basename(p): p}
    return {f: os.path.join(p, f) for f in sorted(os.listdir(p)) if os.path.isfile(os.path.join(p, f)) and not f.startswith('.')}
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()

def table_levels(p):
    L = []
    for l in open(p):
        q = l.split()
        if q and q[0] == 'L': L.append((Fr(q[1]), int(q[2])))
    return L
def expand_cmp(A, B):
    """A, B: (value, multiplicity) lists of equal total; returns (largest new-ref, smallest new-ref) over all levels"""
    i = j = 0; a = A[0][1]; b = B[0][1]; hi = lo = A[0][0] - B[0][0]
    while True:
        d = A[i][0] - B[j][0]; hi = max(hi, d); lo = min(lo, d); m = min(a, b); a -= m; b -= m
        if a == 0:
            i += 1
            if i < len(A): a = A[i][1]
        if b == 0:
            j += 1
            if j < len(B): b = B[j][1]
        if i == len(A) or j == len(B): return hi, lo, (i == len(A) and j == len(B))
def diff_table(n, r):
    A, B = table_levels(n), table_levels(r)
    if sum(m for _, m in A) != sum(m for _, m in B): return 'different numbers of levels'
    hi, lo, ok = expand_cmp(A, B)
    part = lambda fn, c: [l for l in open(fn) if l[:1] == c]
    lev = 'all level values equal' if hi == 0 and lo == 0 and ok else 'level values differ: new-ref in [%.3e, %.3e]%s' % (float(lo), float(hi), '' if ok else ' (lists end differently)')
    return '%s; tail lines (T) %s; trial lines (R) %s; comment lines %s' % (lev, *('equal' if part(n, c) == part(r, c) else 'differ' for c in 'TR#'))
def diff_energy(n, r):
    a = [l.split() for l in open(n) if l.startswith('RIG')]; b = [l.split() for l in open(r) if l.startswith('RIG')]
    if [x[1:3] for x in a] != [x[1:3] for x in b]: return 'different couplings'
    worst = 0.; nl = 0
    for x, y in zip(a, b):
        if x != y: nl += 1
        if x[3] != y[3]: return 'different numbers of configurations (%s, %s): another trial vector' % (x[3], y[3])
        for u, v in zip(x[4:12], y[4:12]):
            u, v = float.fromhex(u), float.fromhex(v); worst = max(worst, abs(u - v) / max(abs(u), abs(v), 1e-300))
    return '%d of %d lines differ, largest relative difference of a field %.2e' % (nl, len(a), worst)
def load_cell(p):
    d = json.load(open(p), parse_float=Decimal); d.pop('seconds', None); return d
def diff_cell(n, r):
    a, b = load_cell(n), load_cell(r); out = []
    if a.get('gap') != b.get('gap'): out.append('gap %s (ref %s)' % (a.get('gap'), b.get('gap')))
    for g in ('pieces', 'tori'):
        for k in sorted(set(a.get(g, {})) | set(b.get(g, {}))):
            x, y = a.get(g, {}).get(k), b.get(g, {}).get(k)
            if x != y: out.append('%s %s (ref %s)' % (k, None if x is None else [str(z) for z in x], None if y is None else [str(z) for z in y]))
    if a.get('uncertified_inputs') != b.get('uncertified_inputs'): out.append('uncertified_inputs differ')
    if not out and a != b: out.append('other fields differ')
    return '; '.join(out)

def main():
    mode, new, ref = sys.argv[1:4]; strict = '--strict' in sys.argv
    N, R = files(new), files(ref)
    if os.path.isfile(new) and os.path.isfile(ref): N = {'file': new}; R = {'file': ref}
    same = []; diff = []; missing = [f for f in R if f not in N]; extra = [f for f in N if f not in R]
    for f in R:
        if f not in N: continue
        if mode == 'cells':
            d = diff_cell(N[f], R[f])
            (diff if d else same).append((f, d))
        elif sha(N[f]) == sha(R[f]): same.append((f, ''))
        else: diff.append((f, {'tables': diff_table, 'energies': diff_energy}.get(mode, lambda a, b: 'bytes differ')(N[f], R[f])))
    what = {'cells': 'equal in every field but "seconds"'}.get(mode, 'byte-identical')
    line = 'compare %s: %d of %d %s; %d different; %d missing; %d extra  [%s vs %s]' % (mode, len(same), len(R), what, len(diff), len(missing), len(extra),
        os.path.relpath(new), os.path.relpath(ref))
    print(line)
    for f, d in diff: print('  DIFFERENT', f, ':', d)
    for f in missing: print('  MISSING in new:', f)
    for f in extra: print('  extra in new (no reference):', f)
    b = os.environ.get('YMGAP_BUILD', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'build'))
    if os.path.isdir(b):
        with open(os.path.join(b, 'COMPARISON.txt'), 'a') as fh:
            fh.write(line + '\n'); [fh.write('  DIFFERENT %s : %s\n' % x) for x in diff]; [fh.write('  MISSING %s\n' % x) for x in missing]
    sys.exit(1 if (missing or (strict and diff)) else 0)
if __name__ == '__main__': main()
