# Finite bounds for five-letter cylinders

## A square on 26 sites

The proof of Proposition 6.2 in [the article](https://doi.org/10.5281/zenodo.24443184)
uses intensities of maximal runs in a two-sided process. The following finite
argument works on a single marginal. It also improves one constant.

Take 26 signs $Y_0,\dots,Y_{25}$ with pairwise zero product means off the
diagonal. Let $R$ be the mass of a constant block of length four, counting
both signs. Let $2p$ be the mass of a run of four signs followed by the
opposite sign. Use the same values at every relevant start. The five-letter
Walsh identities and positivity give $R=(1+a)/8\ge 1/12-2p/3$. These
identities hold as well for the alternating substitution $Y_j=(-1)^jX_j$.
For sign-symmetric stationary marginals, a parity change at the start has
no effect on a run event.

On each half of the 26 sites read these weights **outward** from the centre.

$$
(589,581,565,541,509,470,425,374,317,256,192,125,56).
$$

Each half has total 5000. For cumulative weights $A_i$ on the first $i$
sites of a half, let

$$
H(i,j)=4(A_i+A_j-5000)_+^2,\qquad
c_{ij}=H(i+1,j+1)-H(i+1,j)-H(i,j+1)+H(i,j).
$$

All $c_{ij}$ are nonnegative by convexity of the squared positive part.
Let $E_{ij}$ be the event that the $i+1$ inner sites on the left and $j+1$
inner sites on the right are all equal. If the two central signs differ,
none of these events holds. Otherwise the events that hold form precisely
the rectangle of initial lengths of the central run. Writing $S$ for the
weighted sum and $r,s$ for those lengths, telescoping gives

$$
\sum_{0\le i,j<13}c_{ij}{\bf1}_{E_{ij}}=H(r,s)\le S^2 .
$$

Indeed the remaining signs can oppose the central sign with total weight at
most $10000-A_r-A_s$. Even entries with absolute value at most one work
if the central sign is saturated. This is the reason the same argument
can be used with block means.

Pair orthogonality gives $\mathbb E S^2=4637040$. A failed extension of
a four-site run must have a first departure, hence
$\mathbb P(E_{ij})\ge R-2p(i+j-2)_+$. The two integer sums checked by
the kernel are

$$
\sum c_{ij}=100000000,\qquad
\sum c_{ij}(i+j-2)_+=1028676360 .
$$

It follows that

$$
p\ge\frac{138611}{79650727}>\frac{2167}{1246272}.
$$

The weights were selected by numerically varying symmetric vectors and
rounding them. No optimality claim is needed. The integers alone certify
the result. The proofs are in [Weights](../QuarticBelowHalf/Weights.lean),
[Arms](../QuarticBelowHalf/Arms.lean) and [Exit](../QuarticBelowHalf/Exit.lean).
The other eight specified words still have the larger bound $1/96$.

## Counting words without ordering the probabilities

For $s=(s_0,\ldots,s_4)$ put $z=\prod_i s_i$ and introduce the coordinates
$(u,e,x,l,r)=(s_0,s_0s_4,zs_0,zs_1,zs_3)$. This is a bijection of
the 32 words. In the notation of Lemma 6.1,

$$
32\,\mathbb P(s)=1+(1+e)ax+b(l+r)+delr.
$$

Here Lean represents a plus sign by `true`. This differs from the external
six-word file format, in which the integer bit one denotes minus. For $e=1$
and fixed $x$, the four pair numerators are $v+2b+d,v-d,v-d,v-2b+d$
with $v=1+2ax$. A finite row count now suffices. For example, if
$4|a|\ge T$ the larger row has four entries at least $T$ by positivity
in the smaller row. The smaller row has at least one such entry when
$T\le 1-2|a|$ by its mean. When $4|a|<T\le 2/9$, use $|d|\le 2/3$
to see that each row has at least three. This proves the 26-word result
with $T=1-2B$ and probabilities measured at $T/32$.

For §8, average the repeated entry twice and one of the two others once.
This gives four six-word family means

$$
\frac{3(1+2ax)-d+2br}{96}.
$$

Four lower bounds on these means yield six pairs in the equal-endpoint
rows, hence 28 words overall. In the article's notation $x=-\sigma$
and $r=-\tau$. The two negative-family comparisons involve two **different**
steps, with no equality of quartic correlations across steps. Integrating a
pointwise column inequality and combining the six external dual estimates
gives the following thresholds.

| Bound on the preceding negative bias | Smaller exact branch | Simple reciprocal |
|---|---:|---:|
| $1/2$ | $62284607/169662810105655$ | $1/2723993$ |
| $196567331/402653184$ | $13377315644977/11119021923084206080$ | $1/831185$ |

These rational branches already occur in the published proof. Only the
rounded reciprocals and the direct count have changed. The displayed
bounds concern each law separately. They do not designate a set of 28
words independent of the law.

## Longer runs for the exceptional six-word tests

Group 416 sites into 26 consecutive batches of 16. The batch means lie in
$[-1,1]$, have diagonal second moment $1/16$, and are pairwise orthogonal.
Declare an agreement only when the central mean equals a sign. A run
through all 16 sites of each batch in the test guarantees this condition.
The same square has expectation $4637040/16=289815$. Now $R$ denotes
the length-five run mass and $p$ **already counts both exits**. The kernel
checks

$$
\sum c_{ij}\bigl(16(i+j+2)-5\bigr)=22358821760 .
$$

This proves the inequality used for the [exceptional masks](six-letters.md).
The length-five and length-four conventions for $p$ differ by design.
See [Blocks](../QuarticBelowHalf/Blocks.lean) and
[LongExit](../QuarticBelowHalf/LongExit.lean).
