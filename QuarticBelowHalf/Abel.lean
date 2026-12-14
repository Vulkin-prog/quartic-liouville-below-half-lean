module

public import QuarticBelowHalf.AverageData
public import QuarticBelowHalf.Four

/-! # A uniform bound for harmonic transfer in normed vector spaces -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : ℕ → V} {u n k : ℕ} {D : ℝ}

theorem hw_pos (i) : 0 < hw i := by unfold hw; positivity

theorem hw_anti : Antitone hw := by
  intro i j h
  unfold hw
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

/-- Abel estimate with the boundary term at u+1. The input need only hold
on the scales inside the window. -/
theorem vector_abel (hu : u < n) (h : ∀ i, u ≤ i → i ≤ n → ‖prefixV f i‖ ≤ D) :
    ‖weightedV f u n‖ ≤ 2*hw u*D := by
  have h₁ (i j) (hi : u ≤ j) (hj : j ≤ n) :
      ‖hw i • prefixV f j‖ ≤ hw i * D := by
    rw [norm_smul,Real.norm_of_nonneg (hw_pos i).le]
    exact mul_le_mul_of_nonneg_left (h _ hi hj) (hw_pos _).le
  have hd : ‖∑ i ∈ Ico u (n-1), (hw (i+1)-hw i) • prefixV f (i+1)‖ ≤
      (hw u-hw (n-1))*D := by
    apply (norm_sum_le _ _).trans
    have hh := sum_Ico_sub hw (show u ≤ n-1 by omega)
    rw [show hw u-hw (n-1) = ∑ i ∈ Ico u (n-1), (hw i-hw (i+1)) by
      rw [← neg_sub,← hh,← sum_neg_distrib];simp only [neg_sub],Finset.sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_Ico.mp hi
    have hne := sub_nonpos.mpr (hw_anti (Nat.le_succ i))
    rw [norm_smul,Real.norm_of_nonpos hne,neg_sub]
    exact mul_le_mul_of_nonneg_left (h _ (by omega) (by omega)) (sub_nonneg.mpr (hw_anti (by omega)))
  rw [weightedV,sum_Ico_by_parts hw f hu]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add (h₁ (n-1) n hu.le le_rfl)
    (h₁ u u le_rfl hu.le))) hd).trans
  exact le_of_eq (by ring)

/-- Lower bound independent of the window scale. -/
theorem volume_lower (hn : 0 < n) (h : 2*u ≤ n) : 1/2 ≤ volumeH u n := by
  have hh (i : ℕ) (hi : i ∈ Ico u n) : (n:ℝ)⁻¹ ≤ hw i :=
    inv_anti₀ (by positivity : 0 < (i:ℝ)+1) (by exact_mod_cast (mem_Ico.mp hi).2)
  apply le_trans _ (sum_le_sum hh)
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (by omega),← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith [show 2*(u:ℝ) ≤ n by exact_mod_cast h]

end
end QuarticBelowHalf
end
