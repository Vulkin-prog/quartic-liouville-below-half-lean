# Replacing the cycle-length loss for six letters

This note concerns Theorem 7.1 of [Brice Pouly’s paper](https://doi.org/10.5281/zenodo.24443184).
It uses the same fixed-step arithmetic moment inputs and the main quartic bound $|a|\le B$,
where $B=196567331/402653184$. The new candidate lower bound for the forty-fourth
largest **individual** six-letter probability is

$$
t=\frac{27068776223}{4126983340425216}>\frac1{152463}.
$$

This is more than 1555 times the published $8707/2064851523584$. The earlier
minimum in which $u$ remains a parameter is a different assertion. Here the
bound on $a$ is used from the outset.

**Evidence.** Lean proves the finite implications, including the weighted run
estimate and the conversion from a table of tests to 44 words. The finite table
itself is checked by a separate exact program. The analytic input in Theorem 1.1
and the construction of the limiting laws are outside this result. The revised
constant should therefore be cited with those qualifications. There is no claim of
an independently refereed improvement.

## A test on a stationary graph

A bit equal to one encodes a minus sign in the archived files. Collapse each word
with its global negative. There are 32 edges and 16 vertices. Edge $w$ in the range
$0\le w<32$ starts at $\lfloor w/2\rfloor$ and ends at $\min(w,31-w)$. Let $P_w$
be the sum of the two individual probabilities. They agree by sign symmetry.
Stationarity gives, for any vertex potential $h$,

$$
\sum_w P_w(h_{\rm src(w)}-h_{\rm dst(w)})=0.
$$

If fewer than 44 words have mass at least $t$, at most 21 pairs have mass at least
$2t$. These pairs are closed under reversal. Add reversal orbits until there
are 20 or 21 pairs. Each orbit adds at most two pairs. The resulting set $M$
is one of 110880 masks. Every edge outside $M$ has $P_w<2t$, including when
several words tie at the threshold.

For each mask we choose an edge test $W$ and a lower bound $L$ on its mean.
We compute the nonnegative charges

$$
d_w=\max(0,W_w+h_{\rm src(w)}-h_{\rm dst(w)}).
$$

On every edge of $M$ the charge must vanish. If their total over all edges
is positive, stationarity gives

$$
L\le \sum_w P_w W_w\le \sum_w P_w d_w < 2t\sum_w d_w .
$$

Our table gives the reverse weak inequality $2t\sum_w d_w\le L$.
This contradicts the assumption on the 44th probability. The Lean proofs are
`fill_mask`, `potential_cancel`, `forced_edge` and `forty_four`.
The proof never needs an estimate by the maximum length of a directed cycle.

In the search, set $h_v$ to the maximum weight of a walk inside $M$ ending at $v$,
starting anywhere with budget zero. All tested weights are zero on recurrent
edges of $M$, so deleting cycles does not change the weight. Fifteen steps
suffice. The checker verifies each resulting inequality directly.

## How to get the edge tests

For 84960 masks the recurrent edges omit one of the specified vertices or
meet fewer than 13 vertex pairs. By the five-letter law the missing vertices
carry at least $2(1-2B)/32$ of the probability. Both signs are counted. The
test is the indicator of the complement of the recurrent edges. The remaining
25920 masks use one of the following tests.

### Costs for individual readings

Let $f$ be a score on a long word with mean at least $L_0$. Let $w_i$ be the
antipodal pair of the six-letter reading at position or progression $i$.
Starting from the archived height $h_0$, check all words against

$$
f-h_0\le \sum_i b_{i,w_i}.
$$

Here $b_{i,w}\ge0$ vanishes for allowed readings. For a common price one may
take the maximum of $(f-h_0)_+/k$ over words with $k>0$ failures and check
$f\le h_0$ when $k=0$. A better choice takes that maximum separately for
each reading and each edge among the failures. The same positive excess is
then covered even when many readings fail on the same word. This is
`split_excess`. The exported tests store the prices as integers with one
common denominator per face.

On 8973 stationary faces the price of an edge is summed over positions, so
$W_w=\sum_i b_{i,w}$ and $L=L_0-h_0$. The cylinder part of the mean uses
the stronger five-letter estimates. The end quartic uses $B$. Stationarity
cancels the prefix and suffix differences. The pair terms average to zero.

For the other 272 scores condition on the original class $r\bmod q$,
$q=\operatorname{lcm}(1,\ldots,\lfloor(N-1)/5\rfloor)$. A reading
$i=(d,j)$ is selected when $d\mid r+j$ and $0\le j<N-5d$. Write $\rho_{w,c}$
for the **joint** unconditional mass of edge $w$ and cofactor class $c\bmod q$.
On dividing the origin plus $j$ by $d$, the six signs change by a common
factor. Under the fixed-class division law their conditional probability
for pair $w$ is

$$
\frac qd\sum_{c\,:\,dc\equiv r+j\pmod q}\rho_{w,c}.
$$

Indeed the new origin runs through one class modulo $q/d$, with harmonic
weights multiplied by $1/d$. The affine change moves the window endpoints
by a bounded amount of harmonic mass for each fixed $d,j$. All classes
can be retained in a common subsequence. There is no independence assumption
on the clock. As $\sum_c\rho_{w,c}=P_w$, a valid choice is

$$
W_w=\max_{c\bmod q}\sum_{i=(d,j)}\frac qd
 {\bf1}_{dc\equiv r+j\bmod q}\,b_{i,w}.
$$

The maximum is taken **after** adding the readings. The conditional score
has mean zero by the two-point input. Empty accepted sets use the zero
score and $h_0=-1$. The Lean lemmas `charge_readings` and `integrate_score`
give this reasoning for any nonnegative joint masses and any finite class
space. Sixteen faces use position- and edge-dependent prices in the final
table. All the remaining nonexceptional scores use a common price per failure.

## The two exceptional masks

Let $D_5$ be the eight five-letter words with two successive positive quartics.
Their total mass is $u=(1+2a)/4$. In each exceptional mask the allowed
continuations from $D_5$ form one cycle, either constant or alternating.
In the alternating case multiply the signs by $(-1)^j$. This preserves
pair orthogonality and both quartic products. Stationarity for the run tests
is preserved because a shift only adds an overall sign.

Let $R$ be the mass of the length-five run pair of the designated type and
$p$ the combined mass of its two immediate exits. The mass of the other
six prefixes is $u-R$. Distinguish the cost of starting away from the cycle
from the cost of exiting it. The [weighted square argument](five-letters.md)
applied to **26 successive averages of 16 sites each** proves

$$
10^8 R\le 289815 +22358821760\,p .
$$

Consequently a test of weight $10^8$ on the edges with a noncycle prefix in
$D_5$, of weight $22358821760$ on the unique exit pair and zero elsewhere has
mean at least $10^8(1-2B)/4-289815$. The exceptional masks themselves have
$2\sum d_w=2(6\cdot 10^8+22358821760)=45917643520$. This gives the displayed
minimum. In particular the weights on the two classes of edges are quite
different. The Lean result `exceptional_test` proves the numeric implication.

## Reproduction and safeguards

Use an extracted copy of the exact [Zenodo source release](source.json).
Set `D` to its `certificates/dichotomie_40_44` directory. All commands below
run from the repository root with assertions enabled.

```sh
python3 -B scripts/audit.py "$D"
python3 -B scripts/sharpen.py "$D" --check
python3 -B scripts/six.py "$D" --check
```

* `audit.py` is the stand-alone standard-library checker. It reads two
  SHA-256-pinned JSONL files and [the additional prices and mask choices](tests.json.gz).
  It rebuilds the stationary basis, bounds the division scores by a suffix
  search, enumerates every reversal-invariant mask and checks the potential
  inequalities using simultaneous relaxations. It does not import any code
  from the other two programs or the source release.
* `sharpen.py` regenerates the data with NumPy and C++17, with undefined
  behaviour checks. Its branch search fixes the first site, adding sites
  to the right. Every newly fixed pair that misses its best sign reduces
  the remaining upper bound by twice the coefficient magnitude. Reading
  costs can only increase. All scalar ranges and dot-product bounds are
  checked. Only masks with a small first estimate are tried with finer
  prices. The exact table is compared after decompression. See
  [the result](sharpen.json).
* `six.py` gives the simpler first calculation with the archived score bounds
  and a stationary potential. Its threshold is $8707/44362044452$. The
  [intermediate report](six.json) records the worst mask before the price
  refinement. Both generator programs use the hash-pinned upstream verifier.
  The original certificates and paper are unchanged.

Each program checks inequalities with integer or rational arithmetic.
The distinction between external finite computation and Lean verification
is recorded in [the coverage log](findings.md).
