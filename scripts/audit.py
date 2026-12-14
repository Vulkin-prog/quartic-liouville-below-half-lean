#!/usr/bin/env python3
"""Stand-alone checker for the weighted certificate, standard library only.
Input is the archive's certificates/dichotomie_40_44 directory.
No execution of the generator, its C++ component, or the archive's code.
"""
from functools import cache
from fractions import Fraction as Q
import gzip
from hashlib import sha256
from itertools import product
import json
from math import lcm
from pathlib import Path
import sys

B = Q(196567331,402653184)
MIN5 = (1-2*B)/32
U = (1-2*B)/4
TARGET = Q(27068776223,4126983340425216)
E = range(32)
END = {i for i in range(16) if i%2}
FLOOR = Q(138611,79650727)
TESTS = Path(__file__).resolve().parents[1]/"docs/tests.json.gz"


def flip(w,n):
    return int(format(w,"0%db"%n)[::-1],2)


def pair(w,n):
    return min(w,2**n-1-w)


def pack(S):
    return sum(1<<j for j in S)


def edge(w):
    return min(w,63-w)


def cinch(w,n):
    v = flip(w,n)
    return tuple(sorted({w,v,2**n-1-w,2**n-1-v}))


def scores(root,name,digest):
    data = (root/"b42"/name).read_bytes()
    assert sha256(data).hexdigest() == digest
    return map(json.loads,data.splitlines())


def payments(face,n,entries):
    scale,prices = entries
    assert isinstance(scale,int) and scale > 0
    assert all(face>>(63-w)&1 == face>>w&1 for w in E)
    if type(prices) is int:
        assert prices > 0
        prices = [[0 if face>>w&1 else prices for w in E]]*n
    assert len(prices)==n and all(len(row)==32 for row in prices)
    assert all(type(v) is int and v>=0 for row in prices for v in row)
    return scale,prices


@cache
def layout(n):
    k = n-1
    # Keep one representative from each reflected pair of positions.
    pairs = [(i,j) for i in range(k) for j in range(i+1,n-i)]
    rel = []
    for i in range(2**(k-1)):
        j = pair(flip(i,k),k)
        if i < j:
            rel.append((i,j))
    orbits = sorted({cinch(i,5) for i in range(1,16,2)})
    # A full sign-pair table, independent of the sparse matrix multiplication.
    tab = []
    for w in range(2**(n-1)):
        def v(i,j):
            return 1-2*(((w>>i)^(w>>j))&1)
        p = [(v(i,j)+v(k-i,k-j))//2 for i,j in pairs]
        q = (v(0,1)*v(2,3)+v(k,k-1)*v(k-2,k-3))//2
        tab.append((p,q,pair(w>>1,k),pair(w%(2**k),k),(w>>((n-5)//2))%32,
                    [edge((w>>i)%64) for i in range(n-5)]))
    return len(pairs),rel,orbits,tab


def stationary(n,values,h,face,test):
    scale,prices = payments(face,n-5,test)
    r,rels,orbits,tab = layout(n)
    vec = [0]*(r+len(rels)+2+len(orbits))
    for j,c in values:
        vec[j] += c
    bias0 = r+len(rels)
    bias = vec[bias0]-vec[bias0+1]
    trans = [0]*(1<<(n-2))
    for j,(x,y) in enumerate(rels,r):
        trans[x] += vec[j]
        trans[y] -= vec[j]
    cyl = [0]*32
    low = -abs(bias)*B
    for j,o in enumerate(orbits,bias0+2):
        c = vec[j]
        assert c>=0
        for w in o:
            assert (w>>4)!=(w&1)
            cyl[w] += c
            low += c*(Q(1,96) if ((w>>1)^(w>>3))&1 else FLOOR)
    assert low > h
    # Scores and prices are invariant under global sign reversal.
    for p,q,x,y,z,windows in tab:
        value = sum(map(int.__mul__,p,vec))+q*bias+trans[x]-trans[y]+cyl[z]
        if value > h:
            assert scale*(value-h) <= sum(row[v] for row,v in zip(prices,windows,strict=True))
    return scale*(low-h),[sum(col) for col in zip(*prices)]


def division(n,r,weights,h,face,test):
    q = lcm(*range(1,(n-1)//5+1))
    steps = [(d,j) for d in range(1,(n-1)//5+1)
             for j in range((-r)%d,n-5*d,d)]
    scale,prices = payments(face,len(steps),test)
    at = [[] for _ in range(n)]
    for (d,j),row in zip(steps,prices):
        at[j].append((d,row))
    links = [[] for _ in range(n)]
    budget = -h*scale
    for i,j,c in weights:
        assert 0<=i<j<n
        budget += abs(c)*scale
        links[i].append((j,2*abs(c)*scale,c<0))
    # Reverse the generator order. On each suffix, subtract all fixed costs
    # and the losses against the unconstrained pair-score upper bound.
    bits = [0]*n
    def verify(i,left):
        if left <= 0:
            return
        assert i>=0
        for b in range(1 if i==n-1 else 2):
            bits[i] = b
            room = left
            for j,loss,neg in links[i]:
                if (b!=bits[j])!=neg:
                    room -= loss
            for d,row in at[i]:
                w = b
                for a in range(i+d,i+6*d,d):
                    w = 2*w+bits[a]
                room -= row[edge(w)]
            verify(i-1,room)
    verify(n-1,budget)
    # Distribute each reading among the d lifts, then take a column maximum.
    amounts = [[0]*32 for _ in range(q)]
    for (d,j),row in zip(steps,prices):
        residue = ((r+j)//d)%(q//d)
        for t in range(residue,q,q//d):
            for e in E:
                amounts[t][e] += row[e]*(q//d)
    return Q(-h*scale),[max(col) for col in zip(*amounts)]


def all_scores(root,archive):
    ans = {}
    for m,n,co,h,_ in scores(root,"cert13.jsonl",
            "84ab51ce6691ba075563d6e51c042119fd0ca63f5482a0f3e003e2729b33faf5"):
        face = int(m,16)
        ans[face] = stationary(n,co,h,face,archive[face])
    assert len(ans)==8973
    print("Stationary scores checked",len(ans),flush=True)
    for m,r,n,num,co in scores(root,"dilate.jsonl",
            "5ff1342f2e25426ceb7f2e2024f3581315286034bfd320b7290a3f7e6ec678dc"):
        face = int(m,16)
        weights,h = co if num else ([], -1)
        ans[face] = division(n,r,weights,h,face,archive[face])
    assert len(ans)==9245 and ans.keys()==archive.keys()
    print("Division scores checked",272,flush=True)
    for m,cycle in [(0xbdd3e33e7cc7cbbd,0),(0x3dd3e73e7ce7cbbc,21)]:
        def payment(e):
            b = format(e,"06b")[:5]
            if b[:-1].count("1")%2 or b[1:].count("1")%2:
                return 0
            if int(b,2)==cycle//2:
                return 0 if e==cycle else 22358821760
            return 100000000
        pay = list(map(payment,E))
        assert sum(pay)==22958821760
        ans[m] = (100000000*U-289815,pay)
    return ans

SRC = [w//2 for w in E]
DST = [pair(w,5) for w in E]


def missing(edges):
    # All edges on circuits. Compute reachability by walks in the quotient.
    G = [set() for _ in range(16)]
    for w in edges:
        G[SRC[w]].add(DST[w])
    for u in range(16):
        stack = list(G[u])
        while stack:
            a = stack.pop()
            extra = G[a]-G[u]
            stack.extend(extra)
            G[u].update(extra)
    recurring = {w for w in edges if SRC[w] in G[DST[w]]}
    vertices = {DST[w] for w in recurring}
    assert vertices=={SRC[w] for w in recurring}
    assert len(vertices)<13 or not END <= vertices
    return 2*MIN5,[int(w not in recurring) for w in E]


def check_all(ans,choice):
    rev = [pair(flip(w,6),6) for w in E]
    assert all(rev[rev[i]]==i for i in E)
    groups = sorted({tuple(sorted({i,rev[i]})) for i in E})
    count,small,minimum = 0,0,Q(1)
    for select in product((False,True),repeat=len(groups)):
        edges = [e for group,b in zip(groups,select) if b for e in group]
        if len(edges) not in (20,21):
            continue
        count += 1
        mask = pack(edges)+pack(63-e for e in edges)
        if mask in choice:
            low,pay = ans[choice.pop(mask)]
        else:
            low,pay = missing(edges)
            small += 1
        # Simultaneous relaxations instead of in-place ones.
        h = [0]*16
        for _ in range(15):
            new = h[:]
            for w in edges:
                u,v = SRC[w],DST[w]
                new[v] = max(new[v],h[u]+pay[w])
            if new==h:
                break
            h = new
        debit = [max(0,pay[w]+h[SRC[w]]-h[DST[w]]) for w in E]
        assert all(debit[w]==0 for w in edges)
        c = 2*sum(debit)
        assert c>0 and low>=c*TARGET
        minimum = min(minimum,low/c)
    assert not choice and count==110880 and small==84960
    assert minimum==TARGET and minimum>Q(1,152463)
    print("All",count,"mask tests checked. Exact minimum",minimum)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    a,b = json.loads(gzip.decompress(TESTS.read_bytes()))
    assert len(a)==9245 and len(b)==25920
    check_all(all_scores(Path(sys.argv[1]),dict(a)),dict(b))
