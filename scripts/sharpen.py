#!/usr/bin/env python3
"""Stationary and division scores per failed reading. Requires Python, NumPy and g++.
Run with the path to the archive's certificates/dichotomie_40_44 directory.
"""
from functools import cache
from math import lcm
from subprocess import run
from tempfile import TemporaryDirectory
import numpy as np
from six import B, U, MIN5, E, Q, Path, compare, json, load, sys


@cache
def rows(n, mod):
    # Taking one representative from each complement pair suffices.
    half = 1 << (n-1)
    vv = range(half)
    mat = np.array([[mod.reading(t,w,n) for w in vv] for t in mod.basis(n)], dtype=np.int64)
    words = np.arange(half)
    return mat, np.array([(words >> i) & 63 for i in range(n-5)])


def edge_costs(scores,h,windows,face,reads,q,r):
    # On a word violating k readings, split the positive excess evenly.
    # Maximize these shares separately for each reading and edge class.
    L = lcm(*range(1,len(reads)+1))
    agg = [[0]*q for _ in E]
    rows = []
    assert (max(abs(int(scores.min())),abs(int(scores.max())))+abs(h))*L < 2**62
    edges = np.minimum(windows,63-windows)
    outside = np.array([1-(face >> i & 1) for i in E])[edges]
    costs = outside.sum(axis=0)
    excess = np.maximum(scores-h,0) * L
    assert (excess[costs == 0] == 0).all()
    shares = excess//np.maximum(costs,1)
    assert (shares*costs == excess).all()
    for i,(d,j) in enumerate(reads):
        v = np.zeros(32,dtype=np.int64)
        np.maximum.at(v,edges[i],shares*outside[i])
        rows.append(v.tolist())
        for t in range(q):
            if (t*d-r-j)%q == 0:
                for w in E:
                    agg[w][t] += q//d * int(v[w])
    return [max(row) for row in agg], L,rows


def stationary(mod, file, finer, base):
    # Each column has absolute value <= 2. Bound all fixed-width dot products.
    A = {}
    for z in file.read_text().splitlines():
        m,n,pairs,h,l = json.loads(z)
        face = int(m,16)
        assert 7 <= n <= 13 and n%2 and face not in A
        assert n in (7,9,11,13) and all((face>>i ^ face>>(63-i))%2 == 0 for i in E)
        assert len(set(j for j,_ in pairs)) == len(pairs)
        old, new, bias = 0, 0, 0
        for j,c in pairs:
            assert 0 <= j < len(mod.basis(n)) and isinstance(c,int)
            t = mod.basis(n)[j]
            if t[0] == "e":
                assert c >= 0
                bits = mod.binary(t[1][0],5)
                old += c*len(t[1])*(Q(1,96) if bits[1]!=bits[3] else Q(1,2000))
                new += c*len(t[1])*(Q(1,96) if bits[1]!=bits[3] else Q(138611,79650727))
            if t[0] == "q":
                bias += c*t[1]
        assert Q(l) == old-Q(1,2)*abs(bias) and h < Q(l)
        L = new-B*abs(bias)
        assert 2*sum(abs(c) for _,c in pairs)+abs(h) < 2**62
        mat, wins = rows(n,mod)
        ids, coefs = zip(*pairs)
        scores = np.array(coefs, dtype=np.int64) @ mat[list(ids),:]
        costs = np.array([1-(face >> i & 1) for i in range(64)])[wins].sum(axis=0)
        assert int(scores[costs == 0].max()) == h
        pen = max(Q(int(scores[costs == k].max())-h,int(k)) for k in np.unique(costs) if k)
        assert pen > 0
        base[face] = [pen.denominator,pen.numerator]
        A[face] = (L-h)/pen/(n-5)
        if A[face] < Q(1,4500):
            pay,L0,rows0 = edge_costs(scores,h,wins,face,[(1,i) for i in range(n-5)],1,0)
            finer[face] = (pay,L0*(L-h),[L0,rows0])
    assert len(A) == 8973
    return A


def division(file,finer,base):
    cmds, cases = [], []
    for z in file.read_text().splitlines():
        m,r,n,num,co = json.loads(z)
        mask = int(m,16)
        weights,h = co if num else ([], -1)
        cmds.append(f"{mask} {r} {n} {h} {len(weights)}")
        for i,j,c in weights:
            cmds.append(f"{i} {j} {c}")
        cases.append((mask,r,n,weights,h))
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"violations"
        run(["g++","-std=c++17","-O3","-Wall","-Wextra","-fsanitize=undefined",
             "-fno-sanitize-recover=all",Path(__file__).with_name("violations.cpp"),"-o",exe],check=True)
        results = run([exe], input="\n".join(cmds)+"\n", capture_output=True,
                      text=True,check=True).stdout.splitlines()
    vals = {}
    for z,(mask,r,n,weights,h) in zip(results,cases,strict=True):
        m,top,bottom,w,steps = map(int,z.split())
        assert mask == m and m not in vals and 1 <= steps <= 2**n
        x = [(w>>i)&1 for i in range(n)]
        assert top == sum(c*(1-2*(x[i]^x[j])) for i,j,c in weights)-h
        ds = range(1,(n-1)//5+1)
        q = lcm(*ds)
        reads = [(d,j) for d in ds for j in range(n-5*d) if (r+j)%d == 0]
        words = [sum(x[j+i*d]<<(5-i) for i in range(6)) for d,j in reads]
        assert bottom == sum(1-(m>>b&1) for b in words)
        # Exact cost on each cofactor residue class, aggregated before majorizing.
        K = max(sum(q//d for d,j in reads if (t*d-r-j)%q == 0) for t in range(q))
        base[m] = [bottom,top]
        vals[m] = Q(-h*bottom,top*K)
        if vals[m] < Q(1,4500) and n <= 17:
            v = np.arange(1 << (n-1),dtype=np.int64)
            bits = [(v>>i)&1 for i in range(n)]
            f = sum((c*(1-2*(bits[i]^bits[j])) for i,j,c in weights),np.zeros_like(v))
            windows = np.array([sum(bits[j+i*d]<<(5-i) for i in range(6)) for d,j in reads])
            pay,L0,rows0 = edge_costs(f,h,windows,m,reads,q,r)
            finer[m] = (pay,L0*(-h),[L0,rows0])
    assert len(vals)==272
    return vals


def sharpen(root):
    mod = load(root)
    finer, archive, choices = {}, {}, {}
    A = stationary(mod,root/"b42/cert13.jsonl",finer,archive)
    C = division(root/"b42/dilate.jsonl",finer,archive)
    assert set(A).isdisjoint(C)
    faces = A | C
    # Charge non-cycle starts once and the unique departure with the weighted cost.
    special = {}
    for face,(pay,lower,charges) in finer.items():
        assert sum(pay) and all(not (face>>w&1) or pay[w]==0 for w in E)
        if Q(lower)*((64-face.bit_count())//2) > faces[face]*sum(pay):
            archive[face] = charges
            special[face] = pay
            faces[face] = Q(lower)
    half = [589,581,565,541,509,470,425,374,317,256,192,125,56]
    S = [sum(half[:i]) for i in range(14)]
    A0 = 2*sum(w*w for w in half)
    B0 = 16
    def phi(i,j):
        return 4*max(0,S[i]+S[j]-5000)**2
    T = phi(13,13)
    R = sum((phi(i+1,j+1)+phi(i,j)-phi(i+1,j)-phi(i,j+1))*((i+j+2)*B0-5)
            for i in range(13) for j in range(13))
    assert T==100000000 and A0==4637040 and R==22358821760
    d5 = {0,6,10,12,19,21,25,31}
    base = mod.pack(w for w in range(64) if w%32 not in d5 and w//2 not in d5)
    for i in (0,21):
        F = base | mod.pack([i,63-i])
        assert F not in faces
        assert set(j for j in E if j//2 in d5 and F>>j&1) == {i}
        assert i%32 in (i//2,31-i//2)
        special[F] = [R if w == (i^1) else T*int(w//2 in d5 and w!=i) for w in E]
        faces[F] = U*T-Q(A0,B0)
    result = compare(mod,faces,special,2*MIN5,choices)
    if "--export" in sys.argv or "--check" in sys.argv:
        import gzip
        path = Path(__file__).resolve().parents[1]/"docs/tests.json.gz"
        wire = json.dumps([sorted(archive.items()),sorted(choices.items())],
                          separators=(",",":")).encode()
        if "--export" in sys.argv:
            path.write_bytes(gzip.compress(wire,mtime=0))
        else:
            assert wire == gzip.decompress(path.read_bytes())
    result.update(refined=len(special)-2,block_length=B0,run_length=26*B0, stationary=str(min(A.values())), division=str(min(C.values())))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    text = json.dumps(sharpen(Path(sys.argv[1])), indent=2, sort_keys=True) + "\n"
    if "--check" in sys.argv:
        assert text == (Path(__file__).resolve().parents[1]/"docs/sharpen.json").read_text()
    print(text, end="")
