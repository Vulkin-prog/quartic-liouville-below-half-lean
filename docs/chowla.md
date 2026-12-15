# Zero limits and exact word frequencies

The shortest route now available to the arithmetic conclusions of
[the paper](https://doi.org/10.5281/zenodo.24443184) uses two other Lean
developments. It changes what can be said about Liouville. The paper's
universal inequalities for abstract systems and its numerical certificates
still have independent content.

## Results checked in Lean

Write $C(n)=\lambda(n)\lambda(n+1)\lambda(3n+1)\lambda(3n+2)$.
Fix any integer $r$, any positive modulus $q$ and any positive step $h$.
[The application](../scripts/chowla/Application.lean.in) uses
`WindowLaws.Both`, which asserts both of the following limits with the same
value.

* Among positive starts up to $N$ in the class $r\bmod q$, divide by the
  actual number of such starts and take $N\to\infty$.
* Among starts in $(U_j,V_j]$ in the same class, use weight $1/n$ and
  divide by the sum of those weights. Take any real endpoints with
  $1\le U_j\le V_j$ eventually and $\log(V_j/U_j)\to\infty$.

| Conclusion | Theorem in `WindowLaws` | Consequence for the paper |
|---|---|---|
| Mean zero for $C$ and for the four successive positions at step $h$ | `quartic_limits` | Theorems 1.1 and 10.5, Proposition 10.6. No divisibility relation between $q$ and $h$ is needed. |
| Both signs of $C$ have frequency $1/2$ | `signs_exact` | Corollary 1.2 |
| Each specified word on the four canonical forms has frequency $1/16$ | `sixteenths` | Corollary 1.2 |
| Every specified word of length $k$ and step $h$ has frequency $2^{-k}$ | `steps_exact` | Corollary 1.2 and Theorem 1.3. This gives all 32 words at either step one or step five and all 64 six-letter words at step one. |
| The ordinary mean of $C(qn+a)$ tends to zero for every integer $a$ | `parameterized` | Corollary 10.3 with no exceptional prefixes. Here the mean uses all positive parameters. Nonpositive arguments contribute zero. |

The general `all_products` handles a nonempty finite set of forms
$A_i n+B_i$ with $A_i>0$, $B_i\ge0$ and distinct rational roots.
`all_words` includes even the empty word. The Walsh expansion is proved
pointwise for positive starts. Each nonconstant term has mean zero.
`signed_affine` also permits negative offsets in the ordinary unweighted
limit. Every family is fixed before taking limits. None of these statements
gives a rate uniform in the forms, step, window width or modulus.

## Why the inputs compose

[Vlado Vojdanovski's ordinary Chowla proof](https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d)
takes a primitive-character zero statement as input.
[The GRH development in binary-goldbach-chowla](https://github.com/Goldbach-Proofs/binary-goldbach-chowla/tree/ed8973cdab5372e520a9be0f301d96791eddc615)
proves nonvanishing in a right half-plane. The two formulations require
a proof of compatibility.

[ZeroBridge.primitive](../scripts/chowla/ZeroBridge.lean.in) handles level
one by the zeta theorem, checking the pole and the negative even integers.
At higher level a primitive character is nontrivial. The parity-specific
trivial zero exclusions ensure the gamma factor is nonzero. A zero of the
completed function reflects to the inverse character at $1-s$. The two
right half-plane exclusions force $\Re s=1/2$.
[ZeroBridge.realize](../scripts/chowla/GRHBridge.lean.in) supplies the two
proved inputs. [UnconditionalChowla](../scripts/chowla/Unconditional.lean.in)
then supplies the affine theorem. In particular, GRH does not appear as a
premise or an axiom of the resulting limit.

To pass to arbitrary windows, let $S(n)=\sum_{i=1}^n f(i)$.
If $S(n)\le C$ for every $n$, summation by parts gives

$$
\sum_{a<n\le b} f(n)/n \le (C-S(a))/(a+1).
$$

Apply this to both signs after subtracting $\varepsilon$. If
$|S(n)|\le\varepsilon n+C$ with $C\ge0$, the harmonic error is at most
$\varepsilon H+2(C+\varepsilon)$ for the full interval mass $H$.
The same one-sided inequality for $1-2q\,1_{n\equiv r}$ gives
$H\le 2qH_{r,q}+3q$. Hence the selected mass diverges. Apply the error
estimate to the class indicator times the centred observable and divide by
$H_{r,q}$. This also works when the left endpoint stays bounded.

## What this changes

A harmonic law has all the fair finite block frequencies by `steps_exact`.
In the language of the paper, the block entropy is therefore $k$ bits at
length $k$ and its rate is one. Together with `canonical_zero`, Theorem 1.4
then reads $0=0$. This last identification of the law and entropy is a
mathematical consequence in prose. The original entropy method of §9 is
a distinct problem.

The same distinction matters for Proposition 10.2. For positive slopes one
can divide each integer affine form by its positive content, with the
corresponding constant Liouville sign. Equal primitive forms cancel in
pairs away from finitely many nonpositive values. If a form remains, the
signed-offset result applies. Otherwise the product is eventually constant.
Thus all fixed products have full ordinary limits and there is no need to
select an exceptional set for rational dilations. The reduction of repeated
roots is described here in prose.

The attribution belongs with the proof. These consequences use the two
linked developments and should not be presented as results of the original
circle estimate. Any revision needs a clear chronological account.
[Detailed credits](../scripts/chowla/NOTICE) include the upstream authors,
software and local adaptations.

## Verification boundary

[Reproduction instructions](../scripts/chowla/README.md) and
[the local report](chowla.json) cover two pinned ports, four local proof
modules, 49 axiom queries and replay of the application. Only
`Classical.choice`, `propext` and `Quot.sound` are allowed by the check.
The 59 statements in the [standard comparison](../Challenge.lean) are
checked separately. They do not certify the large auxiliary build.
No review or acceptance by Palomar is implied.

An additional [fresh kernel replay](chowla-fresh.json) succeeded on
`Unconditional` and its dependencies. It traverses the two imported
proof developments, including the proof that discharges the zero hypothesis.
The source files and compiled objects of all three bridges were byte-identical
to the corresponding files used for the application replay. To repeat both
checks together, use `--fresh` as described in the reproduction instructions.
