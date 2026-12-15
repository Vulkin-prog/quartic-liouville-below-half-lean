# An explicit bound below one half for a quartic Liouville correlation

Partial Lean 4.37.0-rc2 formalization of [Brice Pouly’s article](https://doi.org/10.5281/zenodo.24443184).
This is a single prospective Palomar record.
A [separately checked Lean proof](docs/chowla.md) now gives **limit zero**
for both quartics in every fixed residue class, for all prefixes and all
widening harmonic windows. Every fixed word at any positive step has exact
frequency $2^{-k}$. This route uses proofs by Vojdanovski and the GRH
development in binary-goldbach-chowla. See [the reproduction commands](scripts/chowla/README.md),
[credits](scripts/chowla/NOTICE) and [axiom report](docs/chowla.json).
The original ergodic argument and several ancillary results are still open
in this project. The separate proof is outside the comparator target.

* [Dyadic laws](QuarticBelowHalf/Dyadic.lean) include the complete family of oriented endpoint distributions.
* [Five letters](docs/five-letters.md) gives a new 26-site proof, a stronger run bound $138611/79650727$, an exact count of probabilities above a threshold and two step-five comparisons.
* [Six letters](docs/six-letters.md) gives a new **conditional** threshold $1/152463$ for the 44th largest probability. A [stand-alone integer checker](scripts/audit.py) verifies the finite data outside Lean. The law and table hypotheses are explicit in [the Lean implication](QuarticBelowHalf/Readings.lean).
* [Harmonic transfer](QuarticBelowHalf/Sequential.lean) extends Lemma 10.1 to real normed spaces. [Ordinary progressions](QuarticBelowHalf/Progressions.lean) keeps a finite boundary term.

[Coverage of all 34 source statements](docs/findings.md) · [Concordance](docs/concordance.md) · [Release manifest](docs/source.json)

## Reproduction

Use the pinned toolchain and Mathlib cache. Supply the original files to
the source check. Set `D` to the extracted `certificates/dichotomie_40_44`
directory for the price-table check.

```sh
lake build
python3 scripts/axioms.py --check
python3 scripts/audit.py "$D"
python3 scripts/check_sources.py
lake comparator --paranoid --json
```

The last command requires the external comparator checkers. All 59 deliberate
statement holes in [Challenge](Challenge.lean) are listed in [the comparator
configuration](comparator.json) with proofs in [Solution](Solution.lean) and
[the library](QuarticBelowHalf). The [axiom audit](docs/axioms.json) covers
268 declarations. See [local validation](docs/validation.json),
[the local comparator](docs/comparator-report.json) and
[local Verso rendering](docs/rendering.json). Palomar runs its own checks.

The article remains under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The software uses [Apache-2.0](LICENSE). See [NOTICE](NOTICE) and
[formalization metadata](formalization.yaml) for attribution and AI assistance.

## Independent replay of the original computational package

All [21 stages, 74 commands and 40 byte comparisons](docs/replay.json) passed with the source certificate tree unchanged. This includes the main 3,072-cell calculation and the entropy profile. See [the audit notes](docs/findings.md#full-source-replay).

Use a fresh extraction of the original source archive, with `SRC` pointing to the directory containing `reproduce_all.py`. Choose a new absolute directory `RUN` outside it. From the repository root run

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B "$SRC/reproduce_all.py" --level full --jobs 2 --run-dir "$RUN"
python3 scripts/summarize_replay.py "$RUN/report.json"
```

The summary command reads the run logs and both sets of comparison files in place. Keep the run and the extraction in their original locations until it finishes.
