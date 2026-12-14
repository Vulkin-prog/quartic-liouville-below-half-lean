module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Quartic correlations, sign words and transfer to ordinary prefixes

The independent statement file uses Mathlib only.
-/

open Finset Filter
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
@[expose] public section
variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}
variable {a b d t s0 s1 s2 s3 s4 : ℝ} {X L T : Ω → ℝ}
variable {I C : Type} [Fintype I] [Fintype C]
variable {P W : Fin 32 → ℝ} {rev : Fin 32 → Fin 32}
variable {ρ : Fin 32 → C → ℝ} {A : I → C → ℝ}
variable {read : I → Ω → Fin 32} {B : I → Fin 32 → ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : ℕ → V} {u n k : ℕ} {D : ℝ} {l : Filter ℕ}

/-- Half of a symmetric vector, read from the centre out. -/
def wt (i : ℕ) : ℕ :=
  [589,581,565,541,509,470,425,374,317,256,192,125,56][i]?.getD 0

/-- Prefix addition, for explicit kernel evaluation. -/
def tot (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i a => a + w i) n

/-- Best pointwise contribution of two prescribed arms pointing away from the centre. -/
def potential (i j : ℕ) : ℕ := 4 * (tot wt i + tot wt j - 5000)^2

/-- Nonnegative mixed differences for the two nested families of prefix events. -/
def cell (i j : ℕ) : ℕ :=
  potential (i+1) (j+1) + potential i j - (potential (i+1) j + potential i (j+1))

/-- Number of extensions from a length-four constant block. -/
def cost (i j : ℕ) := i+j-2

/-- The two signs are represented by their actual real values. -/
def signs (x : ℕ → ℝ) : Prop := ∀ n, x n = 1 ∨ x n = -1

/-- Linear statistic on one half of the 26 sites. -/
def arm (x : ℕ → ℝ) : ℝ := ∑ i ∈ range 13, (wt i:ℝ) * x i

/-- The left and right arms are indexed from the two middle sites outwards.
This is the indicator that all i+j+2 sites in the interval agree. -/
def joined (x y : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if (∀ k ≤ i, x k = x 0) ∧ (∀ k ≤ j, y k = x 0) then 1 else 0

/-- The linear combination of interval tests paid for by a square. -/
def runScore (x y : ℕ → ℝ) :=
  ∑ i ∈ range 13, ∑ j ∈ range 13, (cell i j:ℝ) * joined x y i j

/-- A finite law, sufficient for every block calculation here. -/
def law {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1

/-- Expectation with the weights of the finite law. -/
def av {Ω : Type} [Fintype Ω] (μ f : Ω → ℝ) : ℝ := ∑ ω, μ ω * f ω

/-- Indicator of a constant interval starting at n with L sites. -/
def stay (x : ℕ → ℝ) (n L : ℕ) : ℝ :=
  if ∀ k < L, x (n+k) = x n then 1 else 0

/-- Only the 22 used four-blocks and 22 possible exits need a common law. -/
def runData {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → ℕ → ℝ) (R p : ℝ) : Prop :=
  (∀ n ≤ 21, av μ (fun ω => stay (Y ω) n 4) = R) ∧
  ∀ n ≤ 21, av μ (fun ω => stay (Y ω) n 4 - stay (Y ω) n 5) = 2*p

/-- Left arm, from position 12 down to position 0. -/
def leftArm (x : ℕ → ℝ) (i : ℕ) := x (12-i)

/-- Right arm, from position 13 up to position 25. -/
def rightArm (x : ℕ → ℝ) (i : ℕ) := x (13+i)

/-- Pair orthogonality on the 26 sites, including the unit diagonal. -/
def orthogonal26 {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → ℕ → ℝ) :=
  ∀ i < 26, ∀ j < 26, av μ (fun ω => Y ω i * Y ω j) = if i = j then 1 else 0

/-- A cylinder of five specified successive signs. -/
def cyl (x : ℕ → ℝ) (n : ℕ) (s0 s1 s2 s3 s4 : ℝ) : ℝ :=
  if x n = s0 ∧ x (n+1) = s1 ∧ x (n+2) = s2 ∧ x (n+3) = s3 ∧ x (n+4) = s4 then 1 else 0

/-- Probability of the indicated cylinder at the initial position. -/
def mass {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → ℕ → ℝ) (s0 s1 s2 s3 s4 : ℝ) :=
  av μ (fun ω => cyl (Y ω) 0 s0 s1 s2 s3 s4)

/-- Stationarity of the five-site marginal inside a block of length 26. -/
def sameFive {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → ℕ → ℝ) : Prop :=
  ∀ n ≤ 21, ∀ f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
    av μ (fun ω => f (Y ω n) (Y ω (n+1)) (Y ω (n+2)) (Y ω (n+3)) (Y ω (n+4))) =
    av μ (fun ω => f (Y ω 0) (Y ω 1) (Y ω 2) (Y ω 3) (Y ω 4))

/-- Invariance under changing all signs. Only the five-site marginal is used. -/
def symmetricFive {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → ℕ → ℝ) : Prop :=
  ∀ s0 s1 s2 s3 s4 : ℝ, mass μ Y s0 s1 s2 s3 s4 = mass μ Y (-s0) (-s1) (-s2) (-s3) (-s4)

/-- The five quartic moments. Reflection is imposed only on the two outer
nonconsecutive moments. -/
def quartics {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → ℕ → ℝ) (a b d : ℝ) : Prop :=
  av μ (fun ω => Y ω 1*Y ω 2*Y ω 3*Y ω 4) = a ∧
  av μ (fun ω => Y ω 0*Y ω 2*Y ω 3*Y ω 4) = b ∧
  av μ (fun ω => Y ω 0*Y ω 1*Y ω 3*Y ω 4) = d ∧
  av μ (fun ω => Y ω 0*Y ω 1*Y ω 2*Y ω 4) = b ∧
  av μ (fun ω => Y ω 0*Y ω 1*Y ω 2*Y ω 3) = a

/-- Surviving Walsh characters after symmetrization. Here each s is a prescribed sign. -/
def numerator (a b d s0 s1 s2 s3 s4 : ℝ) :=
  1 + (s1*s2*s3*s4) * a +
    (s0*s2*s3*s4) * b +
    (s0*s1*s3*s4) * d +
    (s0*s1*s2*s4) * b +
    (s0*s1*s2*s3) * a

/-- Multiplication by the alternating character when u = −1. -/
def modulate (u : ℝ) (x : ℕ → ℝ) (n : ℕ) := u^n*x n

/-- The gap pattern of Lemma 6.1. -/
def gap (x : ℕ → ℝ) (i : ℕ) := x i*x (i+1)*x (i+3)*x (i+4)

/-- Five ordered signs, with true coding +1. -/
abbrev Five := Bool × Bool × Bool × Bool × Bool

/-- Sign attached to a bit. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- Probability of the actual word, in order from the first site to the last. -/
def prob5 {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → ℕ → ℝ) (w : Five) :=
  mass μ Y (spin w.1) (spin w.2.1) (spin w.2.2.1) (spin w.2.2.2.1) (spin w.2.2.2.2)

/-- The input coordinates are the initial sign, the endpoint product,
and the products of all letters except letter 0, 1, and 3, respectively.
The output is the ordered word. Boolean equality is sign multiplication. -/
def decode (w : Five) : Five :=
  let (u,e,x,l,r) := w
  (u,((u == x) == l),((((u == x) == e) == l) == r),((u == x) == r),(u == e))

/-- The probability numerator in the new coordinates. -/
def level (a b d : ℝ) (e x l r : Bool) : ℝ :=
  1 + (1+spin e)*a*spin x + b*(spin l+spin r) + d*spin e*spin l*spin r

/-- Positivity of the eight equal-endpoint numerators. -/
def feasible (a b d : ℝ) := ∀ x l r : Bool, 0 ≤ level a b d true x l r

/-- The new lower bound on both kinds of run exit. -/
def exitFloor : ℝ := 138611/79650727

/-- Published upper bound on the quartic correlation. -/
def cutoff : ℝ := 196567331/402653184

/-- Count a numerator at or above the threshold, including equality. -/
def hit (t v : ℝ) : ℕ := if t ≤ v then 1 else 0

/-- Four opposite pairs with equal endpoints and a fixed product off the first site. -/
def row (v b d t : ℝ) :=
  hit t (v+2*b+d) + hit t (v-d) + hit t (v-d) + hit t (v-2*b+d)

/-- Eight equal-endpoint pairs, counted at a common numerator threshold. -/
def equalPairs (a b d t : ℝ) := row (1+2*a) b d t + row (1-2*a) b d t

/-- Mean probability of a six-word family. Here x is the shared off-endpoint
product and r is the sign in the non-repeated numerator. -/
def family (a b d : ℝ) (x r : Bool) :=
  (3*(1+2*a*spin x) - d + 2*b*spin r)/96

/-- The six individual words in this family are indexed by the initial sign
and one of the three indicated choices of the other products. -/
def familyMass {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → ℕ → ℝ) (x r : Bool) :=
  ∑ u : Bool, (prob5 μ Y (decode (u,true,x,true,false)) +
    prob5 μ Y (decode (u,true,x,false,true)) +
    prob5 μ Y (decode (u,true,x,r,r)))

/-- Aggregate inputs of the six dual certificates in §8.
The two f values are the earlier negative-family masses divided by six.
The first two inequalities encode division by five. -/
def stepInputs (prev a b d f g : ℝ) : Prop :=
  f ≤ 5 * family a b d true false ∧
  g ≤ 5 * family a b d true true ∧
  876965201/12000000000 - 1534424290237/600000000 * f ≤ a-prev ∧
  1102289587/12000000000 - 21879529009333/6000000000 * g ≤ a-prev ∧
  864219901/2000000000 - 1081358738797/800000000 * family a b d true false ≤ -a ∧
  1313720921/3000000000 - 7137984547037/2400000000 * family a b d true true ≤ -a ∧
  27982891/4000000000 - 686068371347/3000000000 * family a b d false false ≤ 0 ∧
  32040557/12000000000 - 2814334371461/12000000000 * family a b d false true ≤ 0

/-- Each element represents a pair {w,63−w} of six-letter words. -/
abbrev Edge := Fin 32

/-- Antipodal pairs of five-letter vertices. -/
abbrev Node := Fin 16

/-- The vertex before an edge. -/
def src6 (e : Edge) : Node := Fin.ofNat 16 (e.val/2)

/-- The vertex after an edge. -/
def dst6 (e : Edge) : Node := Fin.ofNat 16 (min e.val (31-e.val))

/-- The circulation condition, written against arbitrary vertex potentials. -/
def balanced6 (P : Edge → ℝ) : Prop :=
  ∀ h : Node → ℝ, ∑ e, P e * (h (src6 e) - h (dst6 e)) = 0

/-- Total cost of a nonnegative test after cancelling a potential. -/
def debit (W : Edge → ℝ) (h : Node → ℝ) (e : Edge) : ℝ :=
  max 0 (W e + (h (src6 e) - h (dst6 e)))

/-- A mask of 40 or 42 words, closed under a specified reflection. -/
def mask6 (rev : Edge → Edge) (M : Finset Edge) : Prop :=
  20 ≤ #M ∧ #M ≤ 21 ∧ ∀ e ∈ M, rev e ∈ M

/-- A test and its potential for each mask. The lower bound on the test and
the finite cover are explicit hypotheses of the conditional six-letter theorem. -/
def tests6 (rev : Edge → Edge) (P : Edge → ℝ) (t : ℝ) : Prop :=
  ∀ M, mask6 rev M → ∃ (W : Edge → ℝ) (h : Node → ℝ),
    (∀ e ∈ M, debit W h e = 0) ∧ (0 < ∑ e, debit W h e) ∧
    2*t*(∑ e, debit W h e) ≤ ∑ e, P e * W e

/-- Each of the 26 entries is the mean of a disjoint interval of 16 sites. -/
def batch (x : ℕ → ℝ) (i : ℕ) := (1:ℝ)/16 * ∑ k ∈ range 16, x (16*i+k)

/-- Pair orthogonality up to the largest site consulted. -/
def orthogonal416 {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → ℕ → ℝ) :=
  ∀ i < 416, ∀ j < 416, av μ (fun ω => Y ω i * Y ω j) = if i = j then 1 else 0

/-- Count a central agreement only if the central block average is saturated. -/
def saturated (x : ℕ → ℝ) (i j : ℕ) :=
  if batch x 12 = 1 ∨ batch x 12 = -1 then
    joined (leftArm (batch x)) (rightArm (batch x)) i j else (0:ℝ)

/-- The weighted score adapted to the two exceptional masks. -/
def blockScore (x : ℕ → ℝ) :=
  ∑ i ∈ range 13, ∑ j ∈ range 13, (cell i j:ℝ) * saturated x i j

/-- The probability of a length-five run and its first departure, for all used sites. -/
def fiveRunData {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → ℕ → ℝ) (R p : ℝ) : Prop :=
  (∀ n ≤ 410, av μ (fun ω => stay (Y ω) n 5) = R) ∧
  ∀ n ≤ 410, av μ (fun ω => stay (Y ω) n 5 - stay (Y ω) n 6) = p

/-- Extensions beyond the first five sites for the (i,j) test. -/
def batchCost (i j : ℕ) := 16*(i+j+2)-5

/-- Improved target for the 44th largest mass. -/
def target6 : ℝ := 27068776223/4126983340425216

/-- Joint edge and cofactor-class masses ρ. Entry A i c is q/d on the
classes that supply reading i, and zero on other classes. -/
def supply {Ω I C : Type} [Fintype Ω] [Fintype C] (P : Edge → ℝ) (ρ : Edge → C → ℝ) (A : I → C → ℝ)
    (read : I → Ω → Edge) (μ : Ω → ℝ) : Prop :=
  (∀ e c, 0 ≤ ρ e c) ∧ (∀ e, ∑ c, ρ e c = P e) ∧
  ∀ i e, av μ (fun ω => if read i ω = e then 1 else 0) = ∑ c, ρ e c * A i c

/-- The quartic in the dyadic relation. -/
def quarticQ (t : ℤ) := t*(t+1)*(3*t+1)*(3*t+2)

/-- Two or more negative coordinates, after orienting the three inputs. -/
def bad (x y z : ℝ) : ℝ := if x+y+z < 0 then 1 else 0

/-- Variables in the order +++, −++, +−+, ++−, −−+, −+−, +−−, −−−.
m is the oriented mean of the root. The final two equalities record
the product moment and the sum of the child means. -/
def tripleLaw (a b c d e f g h m : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧ 0 ≤ h ∧
  a+b+c+d+e+f+g+h = 1 ∧ a-b+c+d-e-f+g-h = m ∧
  a-b-c-d+e+f+g-h = 0 ∧ 2*(a+b-g-h) = 2*m

/-- Cylinder of four chosen signs. -/
def cyl4 (x : ℕ → ℝ) (s0 s1 s2 s3 : ℝ) :=
  if x 0 = s0 ∧ x 1 = s1 ∧ x 2 = s2 ∧ x 3 = s3 then (1:ℝ) else 0

/-- All 14 nonempty proper moments of a sign quadruple vanish. -/
def proper4 {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (Y : Ω → ℕ → ℝ) : Prop :=
  av μ (fun ω => Y ω 0) = 0 ∧
  av μ (fun ω => Y ω 1) = 0 ∧
  av μ (fun ω => Y ω 0*Y ω 1) = 0 ∧
  av μ (fun ω => Y ω 2) = 0 ∧
  av μ (fun ω => Y ω 0*Y ω 2) = 0 ∧
  av μ (fun ω => Y ω 1*Y ω 2) = 0 ∧
  av μ (fun ω => Y ω 0*Y ω 1*Y ω 2) = 0 ∧
  av μ (fun ω => Y ω 3) = 0 ∧
  av μ (fun ω => Y ω 0*Y ω 3) = 0 ∧
  av μ (fun ω => Y ω 1*Y ω 3) = 0 ∧
  av μ (fun ω => Y ω 0*Y ω 1*Y ω 3) = 0 ∧
  av μ (fun ω => Y ω 2*Y ω 3) = 0 ∧
  av μ (fun ω => Y ω 0*Y ω 2*Y ω 3) = 0 ∧
  av μ (fun ω => Y ω 1*Y ω 2*Y ω 3) = 0

/-- Zero-based indexing. Index i carries the paper's term a(i+1). -/
def prefixV {V : Type} [NormedAddCommGroup V] (f : ℕ → V) (n : ℕ) :=
  ∑ i ∈ range n, f i

/-- Prefix average. Only positive endpoints are used. -/
def ordinary {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℕ → V) (n : ℕ) :=
  (n:ℝ)⁻¹ • prefixV f n

/-- Harmonic weight at zero-based index i. -/
def hw (i : ℕ) := ((i:ℝ)+1)⁻¹

/-- Unnormalised harmonic sum over the paper's window (u,n]. -/
def weightedV {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → V) (u n : ℕ) := ∑ i ∈ Ico u n, hw i • f i

/-- The window's harmonic mass. -/
def volumeH (u n : ℕ) := ∑ i ∈ Ico u n, hw i

/-- Total error of subtracting a fixed mean. -/
def remainderV {V : Type} [NormedAddCommGroup V] (f : ℕ → V) (a : V) (n : ℕ) :=
  prefixV (fun i => f i - a) n

/-- The window assumption in tail form. d is a fixed integer ratio chosen
after ε, independent of both endpoints. -/
def windowsV {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → V) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 2 ≤ d ∧
    ∀ u n : ℕ, 0 < u → d*u ≤ n → ‖weightedV f u n‖ ≤ (b+ε)*volumeH u n

/-- Only one accuracy per mesh is needed. The endpoint n may follow any
filter l tending to infinity. -/
def meshV {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → V) (l : Filter ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ j ≤ k, ∀ᶠ (n : ℕ) in l,
    (k:ℝ)*‖remainderV f (ordinary f n) (n*j/k)‖ ≤ n

/-- Isotopy on the fractions j/k of the endpoint, retaining the actual
denominator n*j/k before integer rounding in the numerator. -/
def ratioV {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → V) (l : Filter ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ j : ℕ, 0 < j → j ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in l,
    ‖((n:ℝ)*j/k)⁻¹ • prefixV f (n*j/k) - ordinary f n‖ ≤ ε

/-- Sequential ε-form of the harmonic limsup hypothesis, restricted to
integer endpoints and expressed through the normalised vector averages. -/
def logWindows {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → V) (b : ℝ) : Prop :=
  ∀ u v : ℕ → ℕ, (∀ i, 0 < u i ∧ u i < v i) →
    Tendsto (fun i => Real.log ((v i:ℝ) / u i)) atTop atTop →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ‖(volumeH (u i) (v i))⁻¹ • weightedV f (u i) (v i)‖ ≤ b+ε

/-- Four equally spaced signs in a sequence indexed from zero. -/
def fourAP (x : ℕ → ℝ) (t n : ℕ) := x n * x (n+t) * x (n+2*t) * x (n+3*t)

/-- The three affine copies used in §2 and Appendix D. -/
theorem Results.dyadic_product (n : ℤ) :
    quarticQ n * quarticQ (2*n) * quarticQ (2*n+1) =
      16*(n*(n+1)*(2*n+1)*(3*n+1)*(3*n+2))^2*(6*n+1)*(6*n+5) := by sorry

/-- Pointwise dyadic slack. -/
theorem Results.majority {x y z : ℝ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    x+y+z = 2+x*y*z - 4*bad x y z := by sorry

/-- The exact identity holds for any choice of orientation of the three signs,
even with a nonzero product moment and unequal child means. -/
theorem Results.majority_mean (hμ : law μ) (hx : ∀ ω, X ω = 1 ∨ X ω = -1)
    (hl : ∀ ω, L ω = 1 ∨ L ω = -1) (ht : ∀ ω, T ω = 1 ∨ T ω = -1) :
    av μ X + av μ L + av μ T =
      2 + av μ (fun ω => X ω*L ω*T ω) - 4*av μ (fun ω => bad (X ω) (L ω) (T ω)) := by sorry

/-- The finite-law part of Corollary 2.2. The single inequality on
the sum of means is weaker than three individual bounds. -/
theorem Results.class_defect (hμ : law μ) (hx : ∀ ω, X ω = 1 ∨ X ω = -1)
    (hl : ∀ ω, L ω = 1 ∨ L ω = -1) (ht : ∀ ω, T ω = 1 ∨ T ω = -1)
    (hp : av μ (fun ω => X ω*L ω*T ω) = 0)
    (hm : av μ X + av μ L + av μ T ≤ 3*cutoff) :
    71868125/536870912 ≤ av μ (fun ω => bad (X ω) (L ω) (T ω)) := by sorry

/-- Both orientations of Proposition 2.1, by applying the theorem to the
oriented mass table. The two child means remain free individually. -/
theorem Results.endpoints (a b c d e f g h m : ℝ) (hl : tripleLaw a b c d e f g h m) :
    e+f+g+h = (2-3*m)/4 ∧ |m| ≤ 2/3 ∧
    (m = 2/3 ↔ a = 1/2 ∧ b = 1/6 ∧
      (∃ θ, 0 ≤ θ ∧ θ ≤ 1/3 ∧ c = θ ∧ d = 1/3-θ) ∧
      e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0) := by sorry

/-- Every parameter in the indicated closed interval gives a law at the endpoint. -/
theorem Results.all_endpoints (θ : ℝ) (h : 0 ≤ θ) (h' : θ ≤ 1/3) :
    tripleLaw (1/2) (1/6) θ (1/3-θ) 0 0 0 0 (2/3) := by sorry

/-- The probability of either sign of a bounded sign-valued observable. -/
theorem Results.sign_floor (hμ : law μ) (X : Ω → ℝ) (hx : ∀ ω, X ω = 1 ∨ X ω = -1)
    (hc : |av μ X| ≤ cutoff) (h0 : s0 = 1 ∨ s0 = -1) :
    (1-cutoff)/2 ≤ av μ (fun ω => if X ω = s0 then 1 else 0) := by sorry

/-- Walsh inversion for every choice and ordering of the four signs. -/
theorem Results.four_mass (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (hp : proper4 μ Y)
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) :
    16*av μ (fun ω => cyl4 (Y ω) s0 s1 s2 s3) =
      1 + (s0*s1*s2*s3) * av μ (fun ω => Y ω 0*Y ω 1*Y ω 2*Y ω 3) := by sorry

/-- Conditional finite form of Corollary 1.2 for any quadruple with the
proper moments, including the canonical ordered four affine forms. -/
theorem Results.four_floor (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (hp : proper4 μ Y)
    (hc : |av μ (fun ω => Y ω 0*Y ω 1*Y ω 2*Y ω 3)| ≤ cutoff)
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) :
    (1-cutoff)/16 ≤ av μ (fun ω => cyl4 (Y ω) s0 s1 s2 s3) := by sorry

/-- Lemma 6.1 on any finite sign law with the specified even moments and sign symmetry. -/
theorem Results.five_walsh (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d)
    (h0 : s0 = 1 ∨ s0 = -1)
    (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1)
    (h4 : s4 = 1 ∨ s4 = -1) :
    32 * mass μ Y s0 s1 s2 s3 s4 = numerator a b d s0 s1 s2 s3 s4 := by sorry

/-- The two-thirds bound in Lemma 6.1 follows on seven sites, without a limiting run argument. -/
theorem Results.gap_bound (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (h : sameFive μ Y) (hq : quartics μ Y a b d) : |d| ≤ 2/3 := by sorry

/-- The bit coordinates bijectively parametrise the 32 individual words. -/
theorem Results.decode_bijective : Function.Bijective decode := by sorry

/-- Every probability in the new coordinates. -/
theorem Results.level_eval (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (u e x l r : Bool) :
    32*prob5 μ Y (decode (u,e,x,l,r)) = level a b d e x l r := by sorry

/-- The finite law gives the positivity constraints on the levels. -/
theorem Results.pos_levels (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) :
    feasible a b d := by sorry

/-- Positivity alone gives the earlier one-half bound. -/
theorem Results.half (h : feasible a b d) : |a| ≤ 1/2 := by sorry

/-- The exact mass of the mixed differences. -/
theorem Results.cell_mass :
    ∑ i ∈ range 13, ∑ j ∈ range 13, (cell i j:ℝ) = 100000000 := by sorry

/-- The exact cost in four-site run exits. -/
theorem Results.cell_budget :
    ∑ i ∈ range 13, ∑ j ∈ range 13, (cell i j:ℝ)*cost i j = 1028676360 := by sorry

/-- Interior entries may be arbitrary values in the unit interval in absolute
value. The left central value is required to be saturated. -/
theorem Results.interval_square {x y : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hz : x 0 = 1 ∨ x 0 = -1) :
    runScore x y ≤ (arm x + arm y)^2 := by sorry

/-- Every 26-site sign word satisfies the weighted interval certificate.
The two inputs describe the left and right halves in outward order. -/
theorem Results.word_square {x y : ℕ → ℝ} (hx : signs x) (hy : signs y) :
    runScore x y ≤ (arm x + arm y)^2 := by sorry

/-- Finite version of the weighted run inequality. Only one 26-site marginal is needed. -/
theorem Results.finite_exit (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hr : runData μ Y R p) : 100000000*R ≤ 4637040 + 2057352720*p := by sorry

/-- Improved bound for the eight run-exit words of Proposition 6.2.
Here R is the two-sign four-run mass and 2p the two-sign exit mass. -/
theorem Results.exit_gain (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hr : runData μ Y R p) (h : 1/12-2*p/3 ≤ R) :
    138611/79650727 ≤ p := by sorry

/-- The new threshold strictly improves the published one. -/
theorem Results.improvement : 2167/1246272 < exitFloor ∧ exitFloor < 1/96 := by sorry

/-- Both kinds of run exit are covered by the same certificate. -/
theorem Results.run_exit (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    {u : ℝ} (hu : u = 1 ∨ u = -1) :
    32*exitFloor ≤ 1 - d - 2*b*u := by sorry

/-- Strengthening of the finite-law part of Proposition 6.2. The eight words
whose inner letters differ still have probability at least 1/96. -/
theorem Results.specified (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (w : Five) (hw : w.1 ≠ w.2.2.2.2) :
    (if w.2.1 ≠ w.2.2.2.1 then 1/96 else exitFloor) ≤ prob5 μ Y w := by sorry

/-- The count of individual words at the new common floor. -/
theorem Results.sixteen (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y) :
    16 ≤ #{w : Five | exitFloor ≤ prob5 μ Y w} := by sorry

/-- Exact cardinality at every threshold up to the new exit floor. -/
theorem Results.exact_count (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (ht : t ≤ 32*exitFloor) :
    #{w : Five | t/32 ≤ prob5 μ Y w} = 2*(equalPairs a b d t + 8) := by sorry

/-- Parametric form of the twenty-six-word bound in any law with the indicated moments. -/
theorem Results.twenty_six (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (ht : t ≤ 1-2*|a|) (hu : t ≤ 32*exitFloor) :
    26 ≤ #{w : Five | t/32 ≤ prob5 μ Y w} := by sorry

/-- Theorem 6.3, the exact threshold and the cardinality at that threshold
under the quartic bound and the finite harmonic-law inputs. -/
theorem Results.published_five (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (hc : |a| ≤ cutoff) :
    26 ≤ #{w : Five | 4759261/6442450944 ≤ prob5 μ Y w} := by sorry

/-- The family mass is computed exactly before any small-word argument. -/
theorem Results.family_mass (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (x r : Bool) :
    familyMass μ Y x r = 6 * family a b d x r := by sorry

/-- Four lower bounds on mean family probabilities yield an actual count of words.
This avoids selecting a small family by contradiction. -/
theorem Results.twenty_eight (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (ht : t ≤ exitFloor) (hf : ∀ x r, t ≤ family a b d x r) :
    28 ≤ #{w : Five | t ≤ prob5 μ Y w} := by sorry

/-- Verification of an averaged dual inequality. The column tests are finite
pointwise premises, allowing arbitrary integer scales and reflected columns. -/
theorem Results.integrate_dual (hμ : law μ) (z y k c : Ω → ℝ) (δ S H K W : ℝ)
    (hS : 0 < S)
    (hz : ∀ ω, δ - 6*S*H*k ω ≤ z ω)
    (hcol : ∀ ω, z ω = 6*S*c ω - 6*y ω)
    (hy : av μ y = W) (hk : av μ k = K) :
    (W+δ/6)/S-H*K ≤ av μ c := by sorry

/-- The algebra of the comparison and bias certificates, retaining the two
branches as affine functions of the earlier correlation. -/
theorem Results.step_bound {prev f g : ℝ} (hc : stepInputs prev a b d f g)
    (ht : t ≤ 1/90000)
    (hf : t * (169662810105655/12000000000) ≤ 6062284607/12000000000 + prev)
    (hg : t * (254485212828515/12000000000) ≤ 2119057757/4000000000 + prev) :
    ∀ x r, t ≤ family a b d x r := by sorry

/-- The higher threshold in Theorem 8.1 before decimal rounding, under the
six arithmetic dual inequalities and the cross-step comparison. -/
theorem Results.step_first {prev f g : ℝ} (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (hc : stepInputs prev a b d f g) (hp : -prev ≤ 1/2) :
    28 ≤ #{w : Five | 62284607/169662810105655 ≤ prob5 μ Y w} := by sorry

/-- The sharper threshold of Corollary 8.2, keeping the smaller rational
branch exactly. -/
theorem Results.step_second {prev f g : ℝ} (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (hc : stepInputs prev a b d f g) (hp : -prev ≤ cutoff) :
    28 ≤ #{w : Five | 13377315644977/11119021923084206080 ≤ prob5 μ Y w} := by sorry

/-- Explicit smaller reciprocal denominators for both branches. -/
theorem Results.round_step :
    (1:ℝ)/2723993 < 62284607/169662810105655 ∧
    (1:ℝ)/831185 < 13377315644977/11119021923084206080 := by sorry

/-- The two vertex numbers in the six-letter quotient agree with the
unreduced formulas on all 32 edges. -/
theorem Results.six_numbers :
    ∀ e : Edge, (src6 e).val = e.val/2 ∧ (dst6 e).val = min e.val (31-e.val) := by sorry

/-- Any invariant set of at most 21 pairs fits in an invariant 20- or 21-pair mask.
The involution can have fixed points. -/
theorem Results.fill_mask {M : Finset Edge} (hi : Function.Involutive rev) (hs : #M ≤ 21)
    (hr : ∀ e ∈ M, rev e ∈ M) : ∃ T, M ⊆ T ∧ mask6 rev T := by sorry

/-- Stationarity cancels the potential. Negative residuals can be discarded. -/
theorem Results.potential_cancel (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P)
    (W : Edge → ℝ) (h : Node → ℝ) :
    (∑ e, P e * W e) ≤ ∑ e, P e * debit W h e := by sorry

/-- A positive test of total cost c forces at least one pair off the mask to
carry at least twice the target mass as soon as its mean is at least 2tc. -/
theorem Results.forced_edge {M : Finset Edge} (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P)
    (hc : tests6 rev P t) (hm : mask6 rev M) : ∃ e, e ∉ M ∧ 2*t ≤ P e := by sorry

/-- Finite six-letter theorem. Both signs of each pair are counted, so ties at
the threshold count in full. Only the test table and the law data are inputs. -/
theorem Results.forty_four (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P) (hi : Function.Involutive rev)
    (hr : ∀ e, P (rev e) = P e) (hc : tests6 rev P t) :
    44 ≤ #{w : Bool × Edge | t ≤ P w.2 / 2} := by sorry

/-- Aggregate on each cofactor class before taking the worst cost. Different
positions and different forbidden edges can be charged different amounts. -/
theorem Results.charge_readings (hd : supply P ρ A read μ)
    (hB : ∀ e c, (∑ i, A i c * B i e) ≤ W e) :
    av μ (fun ω => ∑ i, B i (read i ω)) ≤ ∑ e, P e * W e := by sorry

/-- Tested score inequalities cover both stationary blocks and exact
division. The pointwise premise is on every word, including failed readings. -/
theorem Results.integrate_score (hμ : law μ) (hd : supply P ρ A read μ)
    (hB : ∀ e c, (∑ i, A i c * B i e) ≤ W e)
    (score : Ω → ℝ) (L h : ℝ) (hl : L ≤ av μ score)
    (hs : ∀ ω, score ω - h ≤ ∑ i, B i (read i ω)) :
    L-h ≤ ∑ e, P e * W e := by sorry

/-- Equal splitting of a positive excess over all its failed readings.
This is the local rule used in the refined tests. -/
theorem Results.split_excess (F : Finset I) (b : I → ℝ) (v : ℝ) (hn : ∀ i, 0 ≤ b i)
    (h0 : F = ∅ → v ≤ 0) (hh : ∀ i ∈ F, v ≤ (#F:ℝ) * b i) :
    v ≤ ∑ i, b i := by sorry

/-- A 416-site law bound. p counts both signs of a length-five exit. -/
theorem Results.long_exit (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal416 μ Y)
    (hr : fiveRunData μ Y R p) :
    100000000 * R ≤ 289815 + 22358821760 * p := by sorry

/-- Exceptional masks. Among the eight words with two positive quartics,
R accounts for the run pair. The other six words have total mass u−R. -/
theorem Results.exceptional_test (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal416 μ Y)
    (hr : fiveRunData μ Y R p) (u : ℝ) (hu : (1-2*cutoff)/4 ≤ u) :
    45917643520 * target6 ≤ 100000000*(u-R) + 22358821760*p := by sorry

/-- The arithmetic comparison against both iterations and the published number. -/
theorem Results.gain6 : (1:ℝ)/152463 < target6 ∧
    1555 * ((8707:ℝ)/2064851523584) < target6 ∧
    46 * ((8707:ℝ)/2064851523584) < (8707:ℝ)/44362044452 ∧
    (8707:ℝ)/44362044452 < target6 := by sorry

/-- The explicit six-letter target, conditional on the separate table of
tests at this threshold. -/
theorem Results.sharpened_six (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P)
    {rev : Edge → Edge} (hi : Function.Involutive rev) (hr : ∀ e, P (rev e) = P e)
    (hc : tests6 rev P target6) :
    44 ≤ #{w : Bool × Edge | (1:ℝ)/152463 ≤ P w.2 / 2} := by sorry

/-- Abel estimate with the boundary term at u+1. The input need only hold
on the scales inside the window. -/
theorem Results.vector_abel (hu : u < n) (h : ∀ i, u ≤ i → i ≤ n → ‖prefixV f i‖ ≤ D) :
    ‖weightedV f u n‖ ≤ 2*hw u*D := by sorry

/-- Every integer endpoint lies within 2n/k of a rounded mesh point. -/
theorem Results.mesh_point (hk : 0 < k) (hn : k ≤ n) {i : ℕ} (hi : i ≤ n) :
    ∃ j ≤ k, n*j/k ≤ i ∧ i*k ≤ n*j/k*k + 2*n := by sorry

/-- A finite family of prefix comparisons controls every intermediate scale.
The constants are independent of the dimension of the normed space. -/
theorem Results.uniform_mesh (hf : ∀ i, ‖f i‖ ≤ 1) (hk : 0 < k) (hn : k ≤ n)
    (hj : ∀ j ≤ k, (k:ℝ)*‖remainderV f (ordinary f n) (n*j/k)‖ ≤ n)
    (i : ℕ) (hi : i ≤ n) : ‖remainderV f (ordinary f n) i‖ ≤ 5*n/(k:ℝ) := by sorry

/-- The real denominator before rounding contributes at most one unit of
error. No assumption is made at endpoints outside l. -/
theorem Results.ratio_mesh (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop) (hr : ratioV f l) :
    meshV f l := by sorry

/-- Finite error estimate before any window or mesh is sent to infinity. -/
theorem Results.mesh_transfer (hf : ∀ i, ‖f i‖ ≤ 1) (hk : 0 < k) (hn : k ≤ n)
    (hu : u < n)
    (hj : ∀ j ≤ k, (k:ℝ)*‖remainderV f (ordinary f n) (n*j/k)‖ ≤ n) :
    volumeH u n * ‖ordinary f n‖ ≤
      ‖weightedV f u n‖ + 2*hw u*(5*n/(k:ℝ)) := by sorry

/-- The transfer in Lemma 10.1 needs only one precision per mesh. -/
theorem Results.from_mesh (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop)
    (hr : meshV f l) (hw' : windowsV f b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ‖ordinary f n‖ ≤ b+ε := by sorry

/-- Lemma 10.1 in a real normed vector space. Positive fractions at most
one suffice. There is no density or regularity restriction on the chosen filter. -/
theorem Results.isotopy_transfer (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop)
    (hr : ratioV f l) (hw' : windowsV f b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ‖ordinary f n‖ ≤ b+ε := by sorry

/-- Extract a fixed ratio from the sequential hypothesis. -/
theorem Results.window_tail (hw' : logWindows f b) : windowsV f b := by sorry

/-- Sequential form of Lemma 10.1 for any real normed vector space, in
particular complex scalars. A filter may restrict the endpoints outside E. -/
theorem Results.ordinary_bound (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop)
    (hr : ratioV f l) (hw' : logWindows f b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ‖ordinary f n‖ ≤ b+ε := by sorry

/-- Adjacent quartics overlap in exactly the three factors that square away. -/
theorem Results.cancel_four {x : ℕ → ℝ} (hs : signs x) (t n : ℕ) :
    fourAP x t n * fourAP x t (n+t) = x n * x (n+4*t) := by sorry

/-- Prefix estimate with the overlapping binary sum taken on m sites.
The endpoint price is only t beyond the length m+t of the prefix. -/
theorem Results.ap_interval {x : ℕ → ℝ} (hs : signs x) (m t : ℕ) :
    2*|∑ n ∈ range (m+t), fourAP x t n| ≤
      (m:ℝ) + 2*t + ∑ n ∈ range m, x n*x (n+4*t) := by sorry

/-- Proposition 10.6 after parametrising a fixed residue class by x and
writing h=qt. An upper estimate on the binary sum suffices. -/
theorem Results.ap_ordinary {x : ℕ → ℝ} (hs : signs x) (t : ℕ)
    (hp : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
      (∑ n ∈ range m, x n*x (n+4*t)) ≤ δ*m)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |∑ j ∈ range n, fourAP x t j| ≤ (1/2+ε)*n := by sorry

end
end QuarticBelowHalf
end
