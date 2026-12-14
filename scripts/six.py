#!/usr/bin/env python3
"""Replay Brice Pouly's frozen b42 scores and improve the loss on transient edges.
Run with the path to the archive's certificates/dichotomie_40_44 directory.
Source release https://doi.org/10.5281/zenodo.24443184 (CC BY 4.0).
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import importlib.util
import json
import sys

FILES = {
    "verifier.py": "d17a2ee45008371ab258193f3c66d1aa156dcfdf74d3743c195b9464ab203062",
    "b42/cert13.jsonl": "84ab51ce6691ba075563d6e51c042119fd0ca63f5482a0f3e003e2729b33faf5",
    "b42/dilate.jsonl": "5ff1342f2e25426ceb7f2e2024f3581315286034bfd320b7290a3f7e6ec678dc",
}
B = Q(196567331, 402653184)
MIN5 = (1-2*B)/32
U = (1-2*B)/4
E = range(32)
SRC = [w//2 for w in E]
DST = [min(w, 31-w) for w in E]
ALL = (1 << 64)-1


def load(root):
    assert __debug__
    for path, digest in FILES.items():
        assert sha256((root/path).read_bytes()).hexdigest() == digest
    spec = importlib.util.spec_from_file_location("archived_verifier", root/"verifier.py")
    mod = importlib.util.module_from_spec(spec)
    previous = sys.dont_write_bytecode
    try:
        sys.dont_write_bytecode = True
        spec.loader.exec_module(mod)
    finally:
        sys.dont_write_bytecode = previous
    return mod


def masks(mod):
    # A sign and reversal orbit has size two or four. Add orbits until none fits.
    items = [(mod.pack(o), len(o)) for o in mod.ORBITS]
    assert set(s for _,s in items) == {2,4}
    states = [0]
    for m, k in items:
        states += [z | m for z in states if z.bit_count()+k <= 42]
    return [z for z in states if z.bit_count() >= 40]


def repeated_pairs(mask):
    """Collapse antipodes and find all recurrent edges by transitive closure."""
    reach = [1 << i for i in range(16)]
    chosen = [w for w in E if mask >> w & 1]
    for w in chosen:
        reach[SRC[w]] |= 1 << DST[w]
    for v in range(16):
        for i in range(16):
            if reach[i] >> v & 1:
                reach[i] |= reach[v]
    return sum((1 << w) + (1 << (63-w)) for w in chosen if reach[DST[w]] >> SRC[w] & 1)


def multiplier(mask, face, pay=None):
    """Vertex potential. Its total contribution to the stationary flow vanishes."""
    if pay is None:
        pay = [int(not (face >> w & 1)) for w in E]
    chosen = [w for w in E if mask >> w & 1]
    h = [0]*16
    for _ in range(16):
        changed = False
        for w in chosen:
            i,j = SRC[w],DST[w]
            if h[j] < h[i] + pay[w]:
                h[j] = h[i] + pay[w]
                changed = True
        if not changed:
            break
    charges = [max(0, pay[w]+h[SRC[w]]-h[DST[w]]) for w in E]
    assert all(charges[w] == 0 for w in chosen)
    return 2*sum(charges)


def scores(root, mod):
    faces = {}
    for line in (root/"b42/cert13.jsonl").read_text().splitlines():
        m,n,co,h,l = json.loads(line)
        face = int(m,16)
        faces[face] = 1024*mod.validate(face,n,co,h,l)
    for line in (root/"b42/dilate.jsonl").read_text().splitlines():
        m,r,n,c,co = json.loads(line)
        face = int(m,16)
        faces[face] = 1024*mod.validate_dilations(face,r,n,c,co)
    assert len(faces) == 9245
    assert min(faces.values()) == 1024*Q(8707,2064851523584)
    d5 = {w for w in E if (w%16).bit_count()%2 == 0 and (w//2).bit_count()%2 == 0}
    base = mod.pack(w for w in range(64) if w%32 not in d5 and w//2 not in d5)
    assert len(d5) == 8 and base.bit_count() == 40
    for extra in ((0,63),(21,42)):
        face = base | mod.pack(extra)
        assert [w for w in range(64) if w//2 in d5 and face >> w & 1] == list(extra)
        faces[face] = U**2/4
    return faces


def compare(mod, faces, special=None, missing=MIN5, choices_out=None):
    keys = sorted(faces)
    containing = [sum(1 << i for i,m in enumerate(keys) if m >> w & 1) for w in E]
    best, worst = Q(1), None
    distribution = Counter()
    saved = Counter()
    n = 0
    for m in masks(mod):
        n += 1
        rec = repeated_pairs(m)
        c = multiplier(m, rec)
        assert 0 < c <= 384
        distribution[c] += 1
        vertices = (rec | (rec>>32)) & ((1<<32)-1)
        if vertices.bit_count() < 26 or any(not (vertices >> w & 1) for w in mod.END):
            bound = missing/c
            label = "missing"
            F = rec
        else:
            avail = (1 << len(keys))-1
            for w in E:
                if rec >> w & 1:
                    avail &= containing[w]
            assert avail
            choices = []
            while avail:
                i = (avail & -avail).bit_length()-1
                avail &= avail-1
                F = keys[i]
                assert rec & ~F == 0
                k = multiplier(m,F, (special or {}).get(F))
                assert k > 0
                choices.append((faces[F]/k, F, k))
            bound, F, c = max(choices)
            if choices_out is not None:
                choices_out[m] = F
            label = "witness"
        saved[label] += 1
        if bound < best:
            best, worst = bound, [format(m,"016x"),format(F,"016x"),c,label]
    assert n == 110880
    return dict(raw=n, cases=dict(saved), recurrent_multiplier_histogram=dict(sorted(distribution.items())),
                least=str(best), reciprocal_integer=best.denominator//best.numerator+1, critical=worst,
                least_score=str(min(faces.values())), witnesses=len(faces)-2)


def replay(root):
    mod = load(root)
    return compare(mod, scores(root, mod))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    text = json.dumps(replay(Path(sys.argv[1])), indent=2, sort_keys=True) + "\n"
    if "--check" in sys.argv:
        assert text == (Path(__file__).resolve().parents[1]/"docs/six.json").read_text()
    print(text, end="")
