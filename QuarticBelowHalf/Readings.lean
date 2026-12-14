module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.LongExit

/-! # A common residue space for all failed readings -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

variable {I C : Type} [Fintype I] [Fintype C]

variable {P W : Edge → ℝ} {ρ : Edge → C → ℝ} {A : I → C → ℝ}
    {read : I → Ω → Edge} {B : I → Edge → ℝ}

omit [Fintype I] in
/-- Integrating one reading by joint masses does not require independence
of the word from the residue class. -/
theorem one_reading (hd : supply P ρ A read μ) (B : I → Edge → ℝ) (i : I) :
    av μ (fun ω => B i (read i ω)) =
      ∑ e, ∑ c, ρ e c * (A i c * B i e) := by
  have he (ω : Ω) : B i (read i ω) = ∑ e, B i e * (if read i ω = e then 1 else 0) := by
    simp
  rw [funext he,av_sum μ _ (fun e ω => B i e * (if read i ω = e then 1 else 0))]
  refine sum_congr rfl fun e _ => ?_
  rw [av_mul,hd.2.2 i e,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Aggregate on each cofactor class before taking the worst cost. Different
positions and different forbidden edges can be charged different amounts. -/
theorem charge_readings (hd : supply P ρ A read μ)
    (hB : ∀ e c, (∑ i, A i c * B i e) ≤ W e) :
    av μ (fun ω => ∑ i, B i (read i ω)) ≤ ∑ e, P e * W e := by
  rw [av_sum μ _ (fun i ω => B i (read i ω))]
  simp_rw [one_reading hd B]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  rw [sum_comm,← hd.2.1 e,Finset.sum_mul]
  refine sum_le_sum fun c _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hB e c) (hd.1 e c)

/-- Tested score inequalities cover both stationary blocks and exact
division. The pointwise premise is on every word, including failed readings. -/
theorem integrate_score (hμ : law μ) (hd : supply P ρ A read μ)
    (hB : ∀ e c, (∑ i, A i c * B i e) ≤ W e)
    (score : Ω → ℝ) (L h : ℝ) (hl : L ≤ av μ score)
    (hs : ∀ ω, score ω - h ≤ ∑ i, B i (read i ω)) :
    L-h ≤ ∑ e, P e * W e := by
  have h₁ := av_mono hμ (f:=fun ω => score ω - h) (g:=fun ω => ∑ i, B i (read i ω)) hs
  rw [av_sub,av_const hμ] at h₁
  exact ((by linarith : L-h ≤ av μ score-h).trans h₁).trans
    (charge_readings hd hB)

/-- Equal splitting of a positive excess over all its failed readings.
This is the local rule used in the refined tests. -/
theorem split_excess (F : Finset I) (b : I → ℝ) (v : ℝ) (hn : ∀ i, 0 ≤ b i)
    (h0 : F = ∅ → v ≤ 0) (hh : ∀ i ∈ F, v ≤ (#F:ℝ) * b i) :
    v ≤ ∑ i, b i := by
  rcases F.eq_empty_or_nonempty with hf|hf
  · exact (h0 hf).trans (sum_nonneg fun i _ => hn i)
  have hc : (0:ℝ) < #F := by exact_mod_cast card_pos.mpr hf
  have h := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  exact (le_of_mul_le_mul_left h hc).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hn i)

/-- The explicit six-letter target, conditional on the separate table of
tests at this threshold. -/
theorem sharpened_six (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P)
    {rev : Edge → Edge} (hi : Function.Involutive rev) (hr : ∀ e, P (rev e) = P e)
    (hc : tests6 rev P target6) :
    44 ≤ #{w : Bool × Edge | (1:ℝ)/152463 ≤ P w.2 / 2} := by
  refine le_trans (forty_four hp hb hi hr hc) (card_le_card ?_)
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _,gain6.1.le.trans (mem_filter.mp hw).2⟩

end
end QuarticBelowHalf
end
