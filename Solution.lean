module

public import QuarticBelowHalf

/-! # Proofs of the advertised statements -/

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

/-- The three affine copies used in §2 and Appendix D. -/
theorem Results.dyadic_product (n : ℤ) :
    quarticQ n * quarticQ (2*n) * quarticQ (2*n+1) =
      16*(n*(n+1)*(2*n+1)*(3*n+1)*(3*n+2))^2*(6*n+1)*(6*n+5) :=
  QuarticBelowHalf.dyadic_product n

/-- Pointwise dyadic slack. -/
theorem Results.majority {x y z : ℝ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    x+y+z = 2+x*y*z - 4*bad x y z :=
  QuarticBelowHalf.majority hx hy hz

/-- The exact identity holds for any choice of orientation of the three signs,
even with a nonzero product moment and unequal child means. -/
theorem Results.majority_mean (hμ : law μ) (hx : ∀ ω, X ω = 1 ∨ X ω = -1)
    (hl : ∀ ω, L ω = 1 ∨ L ω = -1) (ht : ∀ ω, T ω = 1 ∨ T ω = -1) :
    av μ X + av μ L + av μ T =
      2 + av μ (fun ω => X ω*L ω*T ω) - 4*av μ (fun ω => bad (X ω) (L ω) (T ω)) :=
  QuarticBelowHalf.majority_mean hμ hx hl ht

/-- The finite-law part of Corollary 2.2. The single inequality on
the sum of means is weaker than three individual bounds. -/
theorem Results.class_defect (hμ : law μ) (hx : ∀ ω, X ω = 1 ∨ X ω = -1)
    (hl : ∀ ω, L ω = 1 ∨ L ω = -1) (ht : ∀ ω, T ω = 1 ∨ T ω = -1)
    (hp : av μ (fun ω => X ω*L ω*T ω) = 0)
    (hm : av μ X + av μ L + av μ T ≤ 3*cutoff) :
    71868125/536870912 ≤ av μ (fun ω => bad (X ω) (L ω) (T ω)) :=
  QuarticBelowHalf.class_defect hμ hx hl ht hp hm

/-- Both orientations of Proposition 2.1, by applying the theorem to the
oriented mass table. The two child means remain free individually. -/
theorem Results.endpoints (a b c d e f g h m : ℝ) (hl : tripleLaw a b c d e f g h m) :
    e+f+g+h = (2-3*m)/4 ∧ |m| ≤ 2/3 ∧
    (m = 2/3 ↔ a = 1/2 ∧ b = 1/6 ∧
      (∃ θ, 0 ≤ θ ∧ θ ≤ 1/3 ∧ c = θ ∧ d = 1/3-θ) ∧
      e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0) :=
  QuarticBelowHalf.endpoints a b c d e f g h m hl

/-- Every parameter in the indicated closed interval gives a law at the endpoint. -/
theorem Results.all_endpoints (θ : ℝ) (h : 0 ≤ θ) (h' : θ ≤ 1/3) :
    tripleLaw (1/2) (1/6) θ (1/3-θ) 0 0 0 0 (2/3) :=
  QuarticBelowHalf.all_endpoints θ h h'

/-- The probability of either sign of a bounded sign-valued observable. -/
theorem Results.sign_floor (hμ : law μ) (X : Ω → ℝ) (hx : ∀ ω, X ω = 1 ∨ X ω = -1)
    (hc : |av μ X| ≤ cutoff) (h0 : s0 = 1 ∨ s0 = -1) :
    (1-cutoff)/2 ≤ av μ (fun ω => if X ω = s0 then 1 else 0) :=
  QuarticBelowHalf.sign_floor hμ X hx hc h0

/-- Walsh inversion for every choice and ordering of the four signs. -/
theorem Results.four_mass (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (hp : proper4 μ Y)
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) :
    16*av μ (fun ω => cyl4 (Y ω) s0 s1 s2 s3) =
      1 + (s0*s1*s2*s3) * av μ (fun ω => Y ω 0*Y ω 1*Y ω 2*Y ω 3) :=
  QuarticBelowHalf.four_mass hμ hs hp h0 h1 h2 h3

/-- Conditional finite form of Corollary 1.2 for any quadruple with the
proper moments, including the canonical ordered four affine forms. -/
theorem Results.four_floor (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (hp : proper4 μ Y)
    (hc : |av μ (fun ω => Y ω 0*Y ω 1*Y ω 2*Y ω 3)| ≤ cutoff)
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) :
    (1-cutoff)/16 ≤ av μ (fun ω => cyl4 (Y ω) s0 s1 s2 s3) :=
  QuarticBelowHalf.four_floor hμ hs hp hc h0 h1 h2 h3

/-- Lemma 6.1 on any finite sign law with the specified even moments and sign symmetry. -/
theorem Results.five_walsh (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d)
    (h0 : s0 = 1 ∨ s0 = -1)
    (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1)
    (h4 : s4 = 1 ∨ s4 = -1) :
    32 * mass μ Y s0 s1 s2 s3 s4 = numerator a b d s0 s1 s2 s3 s4 :=
  QuarticBelowHalf.five_walsh hμ hs ho hy hq h0 h1 h2 h3 h4

/-- The two-thirds bound in Lemma 6.1 follows on seven sites, without a limiting run argument. -/
theorem Results.gap_bound (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (h : sameFive μ Y) (hq : quartics μ Y a b d) : |d| ≤ 2/3 :=
  QuarticBelowHalf.gap_bound hμ hs ho h hq

/-- The bit coordinates bijectively parametrise the 32 individual words. -/
theorem Results.decode_bijective : Function.Bijective decode :=
  QuarticBelowHalf.decode_bijective

/-- Every probability in the new coordinates. -/
theorem Results.level_eval (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (u e x l r : Bool) :
    32*prob5 μ Y (decode (u,e,x,l,r)) = level a b d e x l r :=
  QuarticBelowHalf.level_eval hμ hs ho hy hq u e x l r

/-- The finite law gives the positivity constraints on the levels. -/
theorem Results.pos_levels (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) :
    feasible a b d :=
  QuarticBelowHalf.pos_levels hμ hs ho hy hq

/-- Positivity alone gives the earlier one-half bound. -/
theorem Results.half (h : feasible a b d) : |a| ≤ 1/2 :=
  QuarticBelowHalf.half h

/-- The exact mass of the mixed differences. -/
theorem Results.cell_mass :
    ∑ i ∈ range 13, ∑ j ∈ range 13, (cell i j:ℝ) = 100000000 :=
  QuarticBelowHalf.cell_mass

/-- The exact cost in four-site run exits. -/
theorem Results.cell_budget :
    ∑ i ∈ range 13, ∑ j ∈ range 13, (cell i j:ℝ)*cost i j = 1028676360 :=
  QuarticBelowHalf.cell_budget

/-- Interior entries may be arbitrary values in the unit interval in absolute
value. The left central value is required to be saturated. -/
theorem Results.interval_square {x y : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hz : x 0 = 1 ∨ x 0 = -1) :
    runScore x y ≤ (arm x + arm y)^2 :=
  QuarticBelowHalf.interval_square hx hy hz

/-- Every 26-site sign word satisfies the weighted interval certificate.
The two inputs describe the left and right halves in outward order. -/
theorem Results.word_square {x y : ℕ → ℝ} (hx : signs x) (hy : signs y) :
    runScore x y ≤ (arm x + arm y)^2 :=
  QuarticBelowHalf.word_square hx hy

/-- Finite version of the weighted run inequality. Only one 26-site marginal is needed. -/
theorem Results.finite_exit (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hr : runData μ Y R p) : 100000000*R ≤ 4637040 + 2057352720*p :=
  QuarticBelowHalf.finite_exit hμ hs ho hr

/-- Improved bound for the eight run-exit words of Proposition 6.2.
Here R is the two-sign four-run mass and 2p the two-sign exit mass. -/
theorem Results.exit_gain (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hr : runData μ Y R p) (h : 1/12-2*p/3 ≤ R) :
    138611/79650727 ≤ p :=
  QuarticBelowHalf.exit_gain hμ hs ho hr h

/-- The new threshold strictly improves the published one. -/
theorem Results.improvement : 2167/1246272 < exitFloor ∧ exitFloor < 1/96 :=
  QuarticBelowHalf.improvement

/-- Both kinds of run exit are covered by the same certificate. -/
theorem Results.run_exit (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    {u : ℝ} (hu : u = 1 ∨ u = -1) :
    32*exitFloor ≤ 1 - d - 2*b*u :=
  QuarticBelowHalf.run_exit hμ hs ho hy hq h hu

/-- Strengthening of the finite-law part of Proposition 6.2. The eight words
whose inner letters differ still have probability at least 1/96. -/
theorem Results.specified (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (w : Five) (hw : w.1 ≠ w.2.2.2.2) :
    (if w.2.1 ≠ w.2.2.2.1 then 1/96 else exitFloor) ≤ prob5 μ Y w :=
  QuarticBelowHalf.specified hμ hs ho hy hq h w hw

/-- The count of individual words at the new common floor. -/
theorem Results.sixteen (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y) :
    16 ≤ #{w : Five | exitFloor ≤ prob5 μ Y w} :=
  QuarticBelowHalf.sixteen hμ hs ho hy hq h

/-- Exact cardinality at every threshold up to the new exit floor. -/
theorem Results.exact_count (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (ht : t ≤ 32*exitFloor) :
    #{w : Five | t/32 ≤ prob5 μ Y w} = 2*(equalPairs a b d t + 8) :=
  QuarticBelowHalf.exact_count hμ hs ho hy hq h ht

/-- Parametric form of the twenty-six-word bound in any law with the indicated moments. -/
theorem Results.twenty_six (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (ht : t ≤ 1-2*|a|) (hu : t ≤ 32*exitFloor) :
    26 ≤ #{w : Five | t/32 ≤ prob5 μ Y w} :=
  QuarticBelowHalf.twenty_six hμ hs ho hy hq h ht hu

/-- Theorem 6.3, the exact threshold and the cardinality at that threshold
under the quartic bound and the finite harmonic-law inputs. -/
theorem Results.published_five (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (hc : |a| ≤ cutoff) :
    26 ≤ #{w : Five | 4759261/6442450944 ≤ prob5 μ Y w} :=
  QuarticBelowHalf.published_five hμ hs ho hy hq h hc

/-- The family mass is computed exactly before any small-word argument. -/
theorem Results.family_mass (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (x r : Bool) :
    familyMass μ Y x r = 6 * family a b d x r :=
  QuarticBelowHalf.family_mass hμ hs ho hy hq x r

/-- Four lower bounds on mean family probabilities yield an actual count of words.
This avoids selecting a small family by contradiction. -/
theorem Results.twenty_eight (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (ht : t ≤ exitFloor) (hf : ∀ x r, t ≤ family a b d x r) :
    28 ≤ #{w : Five | t ≤ prob5 μ Y w} :=
  QuarticBelowHalf.twenty_eight hμ hs ho hy hq h ht hf

/-- Verification of an averaged dual inequality. The column tests are finite
pointwise premises, allowing arbitrary integer scales and reflected columns. -/
theorem Results.integrate_dual (hμ : law μ) (z y k c : Ω → ℝ) (δ S H K W : ℝ)
    (hS : 0 < S)
    (hz : ∀ ω, δ - 6*S*H*k ω ≤ z ω)
    (hcol : ∀ ω, z ω = 6*S*c ω - 6*y ω)
    (hy : av μ y = W) (hk : av μ k = K) :
    (W+δ/6)/S-H*K ≤ av μ c :=
  QuarticBelowHalf.integrate_dual hμ z y k c δ S H K W hS hz hcol hy hk

/-- The algebra of the comparison and bias certificates, retaining the two
branches as affine functions of the earlier correlation. -/
theorem Results.step_bound {prev f g : ℝ} (hc : stepInputs prev a b d f g)
    (ht : t ≤ 1/90000)
    (hf : t * (169662810105655/12000000000) ≤ 6062284607/12000000000 + prev)
    (hg : t * (254485212828515/12000000000) ≤ 2119057757/4000000000 + prev) :
    ∀ x r, t ≤ family a b d x r :=
  QuarticBelowHalf.step_bound hc ht hf hg

/-- The higher threshold in Theorem 8.1 before decimal rounding, under the
six arithmetic dual inequalities and the cross-step comparison. -/
theorem Results.step_first {prev f g : ℝ} (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (hc : stepInputs prev a b d f g) (hp : -prev ≤ 1/2) :
    28 ≤ #{w : Five | 62284607/169662810105655 ≤ prob5 μ Y w} :=
  QuarticBelowHalf.step_first hμ hs ho hy hq h hc hp

/-- The sharper threshold of Corollary 8.2, keeping the smaller rational
branch exactly. -/
theorem Results.step_second {prev f g : ℝ} (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (hc : stepInputs prev a b d f g) (hp : -prev ≤ cutoff) :
    28 ≤ #{w : Five | 13377315644977/11119021923084206080 ≤ prob5 μ Y w} :=
  QuarticBelowHalf.step_second hμ hs ho hy hq h hc hp

/-- Explicit smaller reciprocal denominators for both branches. -/
theorem Results.round_step :
    (1:ℝ)/2723993 < 62284607/169662810105655 ∧
    (1:ℝ)/831185 < 13377315644977/11119021923084206080 :=
  QuarticBelowHalf.round_step

/-- The two vertex numbers in the six-letter quotient agree with the
unreduced formulas on all 32 edges. -/
theorem Results.six_numbers :
    ∀ e : Edge, (src6 e).val = e.val/2 ∧ (dst6 e).val = min e.val (31-e.val) :=
  QuarticBelowHalf.six_numbers

/-- Any invariant set of at most 21 pairs fits in an invariant 20- or 21-pair mask.
The involution can have fixed points. -/
theorem Results.fill_mask {M : Finset Edge} (hi : Function.Involutive rev) (hs : #M ≤ 21)
    (hr : ∀ e ∈ M, rev e ∈ M) : ∃ T, M ⊆ T ∧ mask6 rev T :=
  QuarticBelowHalf.fill_mask hi hs hr

/-- Stationarity cancels the potential. Negative residuals can be discarded. -/
theorem Results.potential_cancel (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P)
    (W : Edge → ℝ) (h : Node → ℝ) :
    (∑ e, P e * W e) ≤ ∑ e, P e * debit W h e :=
  QuarticBelowHalf.potential_cancel hp hb W h

/-- A positive test of total cost c forces at least one pair off the mask to
carry at least twice the target mass as soon as its mean is at least 2tc. -/
theorem Results.forced_edge {M : Finset Edge} (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P)
    (hc : tests6 rev P t) (hm : mask6 rev M) : ∃ e, e ∉ M ∧ 2*t ≤ P e :=
  QuarticBelowHalf.forced_edge hp hb hc hm

/-- Finite six-letter theorem. Both signs of each pair are counted, so ties at
the threshold count in full. Only the test table and the law data are inputs. -/
theorem Results.forty_four (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P) (hi : Function.Involutive rev)
    (hr : ∀ e, P (rev e) = P e) (hc : tests6 rev P t) :
    44 ≤ #{w : Bool × Edge | t ≤ P w.2 / 2} :=
  QuarticBelowHalf.forty_four hp hb hi hr hc

/-- Aggregate on each cofactor class before taking the worst cost. Different
positions and different forbidden edges can be charged different amounts. -/
theorem Results.charge_readings (hd : supply P ρ A read μ)
    (hB : ∀ e c, (∑ i, A i c * B i e) ≤ W e) :
    av μ (fun ω => ∑ i, B i (read i ω)) ≤ ∑ e, P e * W e :=
  QuarticBelowHalf.charge_readings hd hB

/-- Tested score inequalities cover both stationary blocks and exact
division. The pointwise premise is on every word, including failed readings. -/
theorem Results.integrate_score (hμ : law μ) (hd : supply P ρ A read μ)
    (hB : ∀ e c, (∑ i, A i c * B i e) ≤ W e)
    (score : Ω → ℝ) (L h : ℝ) (hl : L ≤ av μ score)
    (hs : ∀ ω, score ω - h ≤ ∑ i, B i (read i ω)) :
    L-h ≤ ∑ e, P e * W e :=
  QuarticBelowHalf.integrate_score hμ hd hB score L h hl hs

/-- Equal splitting of a positive excess over all its failed readings.
This is the local rule used in the refined tests. -/
theorem Results.split_excess (F : Finset I) (b : I → ℝ) (v : ℝ) (hn : ∀ i, 0 ≤ b i)
    (h0 : F = ∅ → v ≤ 0) (hh : ∀ i ∈ F, v ≤ (#F:ℝ) * b i) :
    v ≤ ∑ i, b i :=
  QuarticBelowHalf.split_excess F b v hn h0 hh

/-- A 416-site law bound. p counts both signs of a length-five exit. -/
theorem Results.long_exit (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal416 μ Y)
    (hr : fiveRunData μ Y R p) :
    100000000 * R ≤ 289815 + 22358821760 * p :=
  QuarticBelowHalf.long_exit hμ hs ho hr

/-- Exceptional masks. Among the eight words with two positive quartics,
R accounts for the run pair. The other six words have total mass u−R. -/
theorem Results.exceptional_test (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal416 μ Y)
    (hr : fiveRunData μ Y R p) (u : ℝ) (hu : (1-2*cutoff)/4 ≤ u) :
    45917643520 * target6 ≤ 100000000*(u-R) + 22358821760*p :=
  QuarticBelowHalf.exceptional_test hμ hs ho hr u hu

/-- The arithmetic comparison against both iterations and the published number. -/
theorem Results.gain6 : (1:ℝ)/152463 < target6 ∧
    1555 * ((8707:ℝ)/2064851523584) < target6 ∧
    46 * ((8707:ℝ)/2064851523584) < (8707:ℝ)/44362044452 ∧
    (8707:ℝ)/44362044452 < target6 :=
  QuarticBelowHalf.gain6

/-- The explicit six-letter target, conditional on the separate table of
tests at this threshold. -/
theorem Results.sharpened_six (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P)
    {rev : Edge → Edge} (hi : Function.Involutive rev) (hr : ∀ e, P (rev e) = P e)
    (hc : tests6 rev P target6) :
    44 ≤ #{w : Bool × Edge | (1:ℝ)/152463 ≤ P w.2 / 2} :=
  QuarticBelowHalf.sharpened_six hp hb hi hr hc

/-- Abel estimate with the boundary term at u+1. The input need only hold
on the scales inside the window. -/
theorem Results.vector_abel (hu : u < n) (h : ∀ i, u ≤ i → i ≤ n → ‖prefixV f i‖ ≤ D) :
    ‖weightedV f u n‖ ≤ 2*hw u*D :=
  QuarticBelowHalf.vector_abel hu h

/-- Every integer endpoint lies within 2n/k of a rounded mesh point. -/
theorem Results.mesh_point (hk : 0 < k) (hn : k ≤ n) {i : ℕ} (hi : i ≤ n) :
    ∃ j ≤ k, n*j/k ≤ i ∧ i*k ≤ n*j/k*k + 2*n :=
  QuarticBelowHalf.mesh_point hk hn hi

/-- A finite family of prefix comparisons controls every intermediate scale.
The constants are independent of the dimension of the normed space. -/
theorem Results.uniform_mesh (hf : ∀ i, ‖f i‖ ≤ 1) (hk : 0 < k) (hn : k ≤ n)
    (hj : ∀ j ≤ k, (k:ℝ)*‖remainderV f (ordinary f n) (n*j/k)‖ ≤ n)
    (i : ℕ) (hi : i ≤ n) : ‖remainderV f (ordinary f n) i‖ ≤ 5*n/(k:ℝ) :=
  QuarticBelowHalf.uniform_mesh hf hk hn hj i hi

/-- The real denominator before rounding contributes at most one unit of
error. No assumption is made at endpoints outside l. -/
theorem Results.ratio_mesh (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop) (hr : ratioV f l) :
    meshV f l :=
  QuarticBelowHalf.ratio_mesh hf hl hr

/-- Finite error estimate before any window or mesh is sent to infinity. -/
theorem Results.mesh_transfer (hf : ∀ i, ‖f i‖ ≤ 1) (hk : 0 < k) (hn : k ≤ n)
    (hu : u < n)
    (hj : ∀ j ≤ k, (k:ℝ)*‖remainderV f (ordinary f n) (n*j/k)‖ ≤ n) :
    volumeH u n * ‖ordinary f n‖ ≤
      ‖weightedV f u n‖ + 2*hw u*(5*n/(k:ℝ)) :=
  QuarticBelowHalf.mesh_transfer hf hk hn hu hj

/-- The transfer in Lemma 10.1 needs only one precision per mesh. -/
theorem Results.from_mesh (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop)
    (hr : meshV f l) (hw' : windowsV f b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ‖ordinary f n‖ ≤ b+ε :=
  QuarticBelowHalf.from_mesh hf hl hr hw' ε hε

/-- Lemma 10.1 in a real normed vector space. Positive fractions at most
one suffice. There is no density or regularity restriction on the chosen filter. -/
theorem Results.isotopy_transfer (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop)
    (hr : ratioV f l) (hw' : windowsV f b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ‖ordinary f n‖ ≤ b+ε :=
  QuarticBelowHalf.isotopy_transfer hf hl hr hw' ε hε

/-- Extract a fixed ratio from the sequential hypothesis. -/
theorem Results.window_tail (hw' : logWindows f b) : windowsV f b :=
  QuarticBelowHalf.window_tail hw'

/-- Sequential form of Lemma 10.1 for any real normed vector space, in
particular complex scalars. A filter may restrict the endpoints outside E. -/
theorem Results.ordinary_bound (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop)
    (hr : ratioV f l) (hw' : logWindows f b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ‖ordinary f n‖ ≤ b+ε :=
  QuarticBelowHalf.ordinary_bound hf hl hr hw' ε hε

/-- Adjacent quartics overlap in exactly the three factors that square away. -/
theorem Results.cancel_four {x : ℕ → ℝ} (hs : signs x) (t n : ℕ) :
    fourAP x t n * fourAP x t (n+t) = x n * x (n+4*t) :=
  QuarticBelowHalf.cancel_four hs t n

/-- Prefix estimate with the overlapping binary sum taken on m sites.
The endpoint price is only t beyond the length m+t of the prefix. -/
theorem Results.ap_interval {x : ℕ → ℝ} (hs : signs x) (m t : ℕ) :
    2*|∑ n ∈ range (m+t), fourAP x t n| ≤
      (m:ℝ) + 2*t + ∑ n ∈ range m, x n*x (n+4*t) :=
  QuarticBelowHalf.ap_interval hs m t

/-- Proposition 10.6 after parametrising a fixed residue class by x and
writing h=qt. An upper estimate on the binary sum suffices. -/
theorem Results.ap_ordinary {x : ℕ → ℝ} (hs : signs x) (t : ℕ)
    (hp : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
      (∑ n ∈ range m, x n*x (n+4*t)) ≤ δ*m)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |∑ j ∈ range n, fourAP x t j| ≤ (1/2+ε)*n :=
  QuarticBelowHalf.ap_ordinary hs t hp ε hε

end
end QuarticBelowHalf
end
