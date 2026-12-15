# Mathematical log and limits of the formalization

The [source map](concordance.md) records all 34 statement locations in the
[article](https://doi.org/10.5281/zenodo.24443184). Names below without a module
prefix are in `QuarticBelowHalf`. The [independent statements](../Challenge.lean)
give the exact hypotheses.

## Changes supported by the development

1. A finite square test on 26 sites replaces infinite run intensities and
   improves the smaller specified-word floor to $138611/79650727$.
   [The derivation](five-letters.md) also explains the bit coordinates,
   the exact count in a probability superlevel set and the two exact
   step-five thresholds.
2. Charging departures and failed readings individually, while cancelling
   a stationary potential, gives the candidate $1/152463$ for the 44th
   mass under $|a|\le B$. [The proof and audit instructions](six-letters.md)
   separate the Lean argument from the external table. The two exceptional
   masks determine the new minimum. The previous worst division face no
   longer determines it.
3. The transfer to ordinary prefixes works for any real normed vector
   space, using only fractions $j/k$ of the endpoint. At scale $n$, if all
   prefix errors at $\lfloor nj/k\rfloor$ against the current mean are at
   most $n/k$, every intermediate prefix error is at most $5n/k$.
   Summation by parts adds at most $10n/(k(u+1))$ to the unnormalised
   harmonic comparison on $(u,n]$. Taking $u=\lfloor n/d\rfloor$, the
   mesh condition $k>40d/\varepsilon$ suffices for a final error
   $\varepsilon$ when the harmonic bound allows $\varepsilon/2$.
   No compactness or completeness of the value space is used.
4. In the free-origin case a finite estimate retains the edge loss.
   For a prefix of $m+t$ terms, twice its absolute sum of quartics is
   at most $m+2t+\sum_{j<m}x_j x_{j+4t}$. The one-sided upper estimate
   on this binary sum suffices. Here $t=h/q$ in the parametrized class.

No counterexample to a published statement was found in the covered arguments.
The second and third changes require careful choices of normalization.
In particular $P_w$ in a graph is twice an individual word probability.
The sign bit in the external files has the opposite convention from the
Boolean code of the five-letter Lean development.

## Correspondence

The [separate Chowla build](chowla.md) gives unconditional arithmetic conclusions.
The entries below distinguish those results from progress on the original
methods and their hypotheses.

| Source | Lean result or concrete outstanding work |
|---|---|
| Theorem 1.1 | `WindowLaws.quartic_limits` proves convergence to zero on the exact windows. The original proof still needs the affine lift, the ergodic reduction, vertical disintegration and the universal circle inequality. |
| Corollary 1.2 | `sign_floor`, `four_mass` and `four_floor` give the finite-law assertion including arbitrary orderings. The separate proof gives the exact limits by `signs_exact`, `sixteenths` and `steps_exact`. |
| Theorem 1.3 | The three count implications are `published_five`, `sharpened_six` and `step_second`. See the different hypotheses in §§6–8 below. `WindowLaws.steps_exact` gives actual natural and harmonic densities for every fixed word. |
| Theorem 1.4 | Equality for Liouville follows from the exact frequencies and zero bias, with the entropy identification in prose. The original bridge in §9 is pending. |
| Proposition 2.1 | `majority_mean`, `endpoints` and `all_endpoints` prove the oriented law and both directions of the endpoint characterization. The underlying polynomial identity is `dyadic_product`. |
| Corollary 2.2 | `class_defect` gives the exact threshold for an oriented law. Only the sum of the three upper bounds is needed. The fixed-class harmonic reindexing and the two-point limit have to be supplied. |
| Lemma 3.1 | Missing. One needs a joint countable sign law with all the stated affine invariances, the class-preserving arithmetic transfer and orthogonality at distinct coordinates. A finite marginal gives none of the required simultaneous extractions by itself. |
| Proposition 3.2 | Missing. In particular centring on ergodic components after adjoining all finite factors needs a measure-theoretic proof. |
| Lemma 4.1 | Missing. The key input is the Riesz–Sobolev inequality on connected compact abelian groups and its application to arbitrary measurable functions by an extreme-point argument. |
| Proposition 4.2 | Missing. Conditional expectations on the Host–Kra factor of order two, the limiting progression joining and vertical Fourier expansion have yet to be constructed. |
| Lemma 4.3 | Missing. Finite spectrum reduction must control all resonances and norms when descending from the group to the circle. |
| Proposition 5.1 | External numerical replay. The code checks the stated finite recursion. Lean would require a link from every centred bounded circle function to the integer regions, then a certified pruning algorithm on the full grid. |
| Lemma 6.1 | `five_walsh`, `pos_levels`, `half` and `gap_bound`. All finite algebra follows from sign symmetry, the specified fourth moments, pair orthogonality and the stationarity of five-site expectations. Only finitely many sites are needed. |
| Proposition 6.2 | `specified` and `sixteen` prove the stronger finite-law floor, with `exit_gain` for one run and `run_exit` for the two modulations. |
| Theorem 6.3 | `exact_count` and `twenty_six` give a parametric count. `published_five` inserts the published quartic bound as a premise. |
| Theorem 7.1 | `forty_four` proves a general circulation implication. `integrate_score`, `exceptional_test` and `sharpened_six` give the ingredients and the conditional numerical result with $B$. The external 110880 tests are not loaded as Lean axioms. The statement without $B$ and with $u$ free remains outside the comparison. |
| Theorem 8.1 and Corollary 8.2 | `family_mass`, `twenty_eight`, `step_first` and `step_second`. `integrate_dual` proves the averaged column inequality. The integer column checks, the clock division law and two cross-step comparisons are external. The negative and positive families are distinguished in `stepInputs`. |
| Theorem 9.1 | Open. The numerical envelope alone does not identify the entropy rate or conditional energy in the same extraction. |
| Lemmas 9.2, 9.3 and 9.4 | Require entropy identities for restrictions, the joint profinite law and centring on all finite cyclic components. These are separate from sign reversal of a finite marginal. |
| Lemma 9.5 and Proposition 9.6 | The characteristic-factor transfer inside the original law and transport of the fibre costs remain open. |
| Lemma 10.1 | Proved by `ordinary_bound` in the sequential ε-form, for real normed spaces. `logWindows` uses just the integer windows from the hypothesis. `ratioV` uses $r=k/j\ge1$. The filter can be the restriction of `atTop` to the complement of the exceptional set. |
| Proposition 10.2 | `signed_affine` for distinct roots, with reduction of repeated roots in prose. |
| Corollary 10.3 | `WindowLaws.parameterized` gives zero without an exceptional set. |
| Theorem 10.5 | `canonical_zero` covers the integer prefixes. For real endpoints multiply by the floor-to-endpoint ratio tending to one. The pointwise dyadic identity is proved. The original proof needs the ordinary two-point estimate, control of the quarter-shell boundary errors and a diagonal selection over almost extremal prefixes. The transfer with isotopy does not give this all-prefix conclusion. |
| Proposition 10.6 | `cancel_four`, `ap_interval` and `ap_ordinary` on the parametrized sequence. `quartic_limits` gives the ordinary limit zero without the divisibility restriction. Translation by one does not preserve the class $0\bmod 3$ for the canonical quartic. |
| Theorem 11.1 and Lemma C.1 | The squarefree local densities, order of the two limits and signed-energy estimate require a fixed-side correlation result retaining the finite coordinate. No uniformity in varying moduli is assumed here. |
| Theorem D.1 | `dyadic_product` checks the integral representative. The finite rational overlap enumeration and exhaustiveness up to affine symmetries remain outside Lean. |
| Propositions E.1 and E.2 | The mod-three mixture and finite-prime local factors require separate valuation counts and harmonic tail estimates. |

The full project exceeds a few days of proof engineering principally because
of the analytic and ergodic inputs above. An alternative to the direct
large-table proof was implemented for short words. A next finite project
would be to make the price table into a checked proof object by treating
the word search as a tree of pruned suffixes and verifying the inequalities
at each internal node. The harmonic input is now available from the separate build.

The article is unchanged. The project is a partial record under development.
No submission, publication of a revised paper or external acceptance is implied.

## Full source replay

The [portable summary](replay.json) covers all 21 stages of the archived driver. All 74 child commands returned zero and all 40 output files matched their references exactly. The original driver recorded the certificate tree as unchanged. The extractor checked both sides of every file comparison again and checked all log digests. This includes the two 3,072-cell recursions and the scalar entropy check. These computations remain outside the Lean kernel.

We ran the full suite twice. During the first run, importing a Python verifier from a separate diagnostic wrote a bytecode cache in the source tree. The final integrity guard correctly flagged this extra file after the numerical comparisons passed. We repeated the entire suite in a fresh extraction with bytecode output disabled. The report above comes from the clean run. All forty comparison digests coincide across runs. Two stdout logs varied, due respectively to job order and to a printed duration and directory. The summary normalizes just those two logs after checking the raw hashes. It never normalizes numerical comparison files.
