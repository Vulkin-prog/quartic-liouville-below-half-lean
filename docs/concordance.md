# Source concordance

Brice Pouly, [An explicit bound below one half for a quartic Liouville correlation](https://doi.org/10.5281/zenodo.24443184). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 34 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `quartic-liouville.pdf`


### `quartic-liouville-sources/manuscript/introduction.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 3 | 38–55 | `The quartic bound` |
| Corollary 1.2 | 3 | 64–78 | `Both signs and four-letter words` |
| Theorem 1.3 | 4 | 102–124 | `Short sign words` |
| Theorem 1.4 | 5 | 148–156 | `Entropy required by a quartic bias` |

### `quartic-liouville-sources/manuscript/dyadic.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 2.1 | 8 | 56–74 | `Oriented laws at the two endpoints` |
| Corollary 2.2 | 9 | 135–143 | `Majority defect on a fixed origin class` |

### `quartic-liouville-sources/manuscript/core.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 3.1 | 9 | 23–40 | `An arithmetic law on every affine line` |
| Proposition 3.2 | 10 | 107–122 | `Reduction to totally ergodic systems` |
| Lemma 4.1 | 11 | 167–176 | `A fourth Fourier moment on a connected group` |
| Proposition 4.2 | 12 | 221–230 | `Reduction with the norm-dependent error` |
| Lemma 4.3 | 13 | 312–316 | `It suffices to use the circle` |

### `quartic-liouville-sources/manuscript/certificate.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 5.1 | 17 | 268–277 | `Certified circle estimate` |

### `quartic-liouville-sources/manuscript/consequences.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 6.1 | 18 | 23–33 | `The five-letter distribution` |
| Proposition 6.2 | 19 | 80–94 | `Quantitative bounds for sixteen specified words` |
| Theorem 6.3 | 20 | 214–224 | `Twenty-six five-letter words` |
| Theorem 7.1 | 21 | 263–276 | `Forty-four six-letter words` |
| Theorem 8.1 | 23 | 442–452 | `Twenty-eight words from the earlier quartic bound` |
| Corollary 8.2 | 25 | 603–610 | `Improved threshold` |
| Theorem 9.1 | 26 | 645–654 | `thm:entropy-cost` |

### `quartic-liouville-sources/manuscript/entropy_bridge.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 9.2 | 28 | 22–31 | `Powers, restrictions, and factor maps` |
| Lemma 9.3 | 28 | 59–64 | `Division and independence of one site from the clock` |
| Lemma 9.4 | 29 | 130–140 | `Centring on all finite cyclic components` |
| Lemma 9.5 | 30 | 161–174 | `Characteristic-factor transfer inside the original law` |
| Proposition 9.6 | 30 | 204–221 | `Transfer of the fibre costs` |

### `quartic-liouville-sources/manuscript/ordinary.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 10.1 | 32 | 13–37 | `A transfer under fixed-ratio isotopy` |
| Proposition 10.2 | 33 | 76–88 | `Isotopy for even affine Liouville products` |
| Corollary 10.3 | 34 | 139–154 | `Ordinary averages on each fixed progression` |
| Theorem 10.5 | 34 | 179–188 | `thm:all-prefixes` |
| Proposition 10.6 | 35 | 245–255 | `Four equally spaced signs on every prefix` |

### `quartic-liouville-sources/manuscript/mobius.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 11.1 | 36 | 19–38 | `thm:mobius-energy` |

### `quartic-liouville-sources/manuscript/fixed_side.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma C.1 | 52 | 9–21 | `lem:fixed-side` |

### `quartic-liouville-sources/manuscript/aff3.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem D.1 | 55 | 51–66 | `Three-copy affine classification` |

### `quartic-liouville-sources/manuscript/cocycle_models.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition E.1 | 57 | 26–40 | `A centred residual after mixing` |
| Proposition E.2 | 58 | 91–106 | `Comparison for a fixed set of primes` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
