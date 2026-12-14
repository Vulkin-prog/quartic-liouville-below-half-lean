module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.RunLaw

/-! # A stronger lower bound for run exits -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

theorem arm_pair (ho : orthogonal26 μ Y) (f g : ℕ → ℕ)
    (hf : ∀ i < 13, f i < 26) (hg : ∀ i < 13, g i < 26) :
    av μ (fun ω => arm (fun i => Y ω (f i)) * arm (fun i => Y ω (g i))) =
      ∑ i ∈ range 13, ∑ j ∈ range 13, if f i = g j then (wt i:ℝ)*wt j else 0 := by
  simp only [arm,Finset.sum_mul]
  simp only [mul_sum]
  rw [av_sum μ _ (fun i ω => ∑ j ∈ range 13, wt i * Y ω (f i) * (wt j * Y ω (g j)))]
  refine sum_congr rfl fun i hi => ?_
  rw [av_sum μ _ (fun j ω => wt i * Y ω (f i) * (wt j * Y ω (g j)))]
  refine sum_congr rfl fun j hj => ?_
  have h := ho _ (hf i (mem_range.mp hi)) _ (hg j (mem_range.mp hj))
  have he : (fun ω => wt i * Y ω (f i) * (wt j * Y ω (g j))) =
      fun ω => ((wt i:ℝ)*wt j) * (Y ω (f i)*Y ω (g j)) := by funext; ring
  rw [he,av_mul,h]
  split <;> simp

theorem arm_diag (ho : orthogonal26 μ Y) (f : ℕ → ℕ) (hf : ∀ i < 13, f i < 26)
    (hi : ∀ i < 13, ∀ j < 13, f i = f j ↔ i = j) :
    av μ (fun ω => arm (fun i => Y ω (f i))^2) = 2318520 := by
  simp only [sq,arm_pair ho f f hf hf]
  have hw : (∑ i ∈ range 13, (wt i:ℝ)^2) = 2318520 := by
    have hh := weight_cost
    rw [tot_eq] at hh
    exact_mod_cast (show ∑ i ∈ range 13, (wt i)^2 = 2318520 by omega)
  rw [← hw]
  refine sum_congr rfl fun i h => ?_
  rw [sum_eq_single_of_mem i h]
  · simp [sq]
  · intro j hj hj'
    rw [ite_eq_right ((hi i (mem_range.mp h) j (mem_range.mp hj)).not.mpr hj'.symm)]

theorem square_mean (ho : orthogonal26 μ Y) :
    av μ (fun ω => (arm (leftArm (Y ω)) + arm (rightArm (Y ω)))^2) = 4637040 := by
  have hl := arm_diag ho (fun i => 12-i) (by intros;omega) (by intros;omega)
  have hr := arm_diag ho (fun i => 13+i) (by intros;omega) (by intros;omega)
  have he : av μ (fun ω => arm (leftArm (Y ω)) * arm (rightArm (Y ω))) = 0 := by
    unfold leftArm rightArm
    rw [arm_pair ho (fun i => 12-i) (fun i => 13+i) (by intros;omega) (by intros;omega)]
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right (by omega)
  simp_rw [add_sq,mul_assoc (2:ℝ)]
  rw [av_add,av_add,av_mul,he]
  change av μ (fun ω => arm (fun i => Y ω (12-i))^2) + _ +
    av μ (fun ω => arm (fun i => Y ω (13+i))^2) = _
  rw [hl,hr]
  norm_num

theorem joined_mass (hμ : law μ) (hr : runData μ Y R p) {i j : ℕ}
    (hi : i < 13) (hj : j < 13) :
    R - 2*p*(cost i j:ℝ) ≤
      av μ (fun ω => joined (leftArm (Y ω)) (rightArm (Y ω)) i j) := by
  rw [show cost i j = i+j+2-4 by unfold cost;omega]
  exact (stay_lower hμ hr (12-i) (i+j+2) (by omega) (by omega)).trans
    (av_mono hμ (fun ω => stay_joined _ hi))

theorem score_mean (hμ : law μ) (hr : runData μ Y R p) :
    100000000*R - 2*p*1028676360 ≤
      av μ (fun ω => runScore (leftArm (Y ω)) (rightArm (Y ω))) := by
  have he : 100000000*R - 2*p*1028676360 =
      ∑ i ∈ range 13, ∑ j ∈ range 13, (cell i j:ℝ) * (R - 2*p*cost i j) := by
    rw [← cell_mass,← cell_budget]
    simp only [Finset.sum_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he,show (fun ω => runScore (leftArm (Y ω)) (rightArm (Y ω))) =
    fun ω => ∑ i ∈ range 13, ∑ j ∈ range 13,
      cell i j * joined (leftArm (Y ω)) (rightArm (Y ω)) i j by rfl]
  rw [av_sum μ _ (fun i ω => ∑ j ∈ range 13, cell i j *
    joined (leftArm (Y ω)) (rightArm (Y ω)) i j)]
  refine sum_le_sum fun i hi => ?_
  rw [av_sum μ _ (fun j ω => cell i j * joined (leftArm (Y ω)) (rightArm (Y ω)) i j)]
  refine sum_le_sum fun j hj => ?_
  rw [av_mul]
  exact mul_le_mul_of_nonneg_left (joined_mass hμ hr (mem_range.mp hi) (mem_range.mp hj))
    (Nat.cast_nonneg _)

/-- Finite version of the weighted run inequality. Only one 26-site marginal is needed. -/
theorem finite_exit (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hr : runData μ Y R p) : 100000000*R ≤ 4637040 + 2057352720*p := by
  have hu := av_mono hμ (fun ω => word_square
    (x:=leftArm (Y ω)) (y:=rightArm (Y ω)) (fun _ => hs ω _) (fun _ => hs ω _))
  rw [square_mean ho] at hu
  linarith [score_mean hμ hr]

/-- Improved bound for the eight run-exit words of Proposition 6.2.
Here R is the two-sign four-run mass and 2p the two-sign exit mass. -/
theorem exit_gain (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hr : runData μ Y R p) (h : 1/12-2*p/3 ≤ R) :
    138611/79650727 ≤ p := by
  linarith [finite_exit hμ hs ho hr]

end
end QuarticBelowHalf
end
