# SPDX-License-Identifier: GPL-3.0-or-later
# Part of grh-lean-bach-bridge. New file. A Python mirror of the Lean checker
# (code/J2Cert/Check.lean), for debugging and cost estimates only; untrusted, not part of the proof.
# usage: python3 -I check_cert.py CERT.txt PRIMES.txt
import sys, math
def yOf(q): k = q.bit_length()-1; return 21*k*k*6931471803**2 // (5*10**20)
P = {}
for line in open(sys.argv[2]):
    a = list(map(int, line.split())); p, g = a[0], a[1]; fs = list(zip(a[2::2], a[3::2])); P[p] = (g, fs)
# prime table check
it_tab = 0
for p,(g,fs) in P.items():
    assert math.prod(l**e for l,e in fs) == p-1 and all(l in P and l < p for l,_ in fs)
    assert pow(g, p-1, p) == 1 and all(pow(g, (p-1)//l, p) != 1 for l,_ in fs)
    it_tab += (p-1).bit_length() + sum(((p-1)//l).bit_length() for l,_ in fs)
iters = 0; steps = 0; maxe = 0; rs = {}; chunk_it = [0]*8; nq=0
for line in open(sys.argv[1]):
    a = list(map(int, line.split())); q = a[0]; r = a[1]; gs = a[2:2+r]; t = a[2+r]; pos = 3+r
    y = yOf(q); assert all(s <= y and math.gcd(s, q) == 1 for s in gs)
    rs[r] = rs.get(r,0)+1; d = 1; it_q = 0; nq += 1
    for _ in range(t):
        p = a[pos]; pos += 1; assert p in P; D = d*p
        if d % p == 0 or p != 2:
            ex = a[pos:pos+r]; pos += r; h = 1
            for s,e in zip(gs, ex): h = h*pow(s, e, D) % D; it_q += e.bit_length(); maxe = max(maxe, e)
            assert h % d == 1 % d
            if d % p == 0: assert h % D != 1 and pow(h, p, D) == 1; it_q += p.bit_length()
            else: assert h % p == P[p][0] % p
            steps += 1
        d = D
    assert d == q and pos == len(a)
    iters += it_q; chunk_it[q // 16384] += it_q
print("q checked", nq, "steps", steps, "word+order modpow iterations", iters, "max exponent", maxe)
print("generators per q", sorted(rs.items()))
print("iterations per chunk", chunk_it)
print("prime table: primes", len(P), "iterations", it_tab)
