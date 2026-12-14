module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Quartic correlations, sign words and transfer to ordinary prefixes

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
-/

open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
@[expose] public section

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

end
end QuarticBelowHalf
end
