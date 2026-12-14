module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Abel

/-! # Integer mesh control for all prefix errors -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : ℕ → V} {u n k : ℕ} {D : ℝ}

theorem ordinary_unit (hf : ∀ i, ‖f i‖ ≤ 1) (hn : 0 < n) :
    ‖ordinary f n‖ ≤ 1 := by
  have hh : ‖prefixV f n‖ ≤ ∑ _i ∈ range n, (1:ℝ) :=
    (norm_sum_le _ _).trans (sum_le_sum fun i _ => hf i)
  simp at hh
  rw [ordinary,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

theorem remainder_eq (f : ℕ → V) (a : V) (n : ℕ) :
    remainderV f a n = prefixV f n - (n:ℝ) • a := by
  simp [remainderV,prefixV,sum_sub_distrib,Nat.cast_smul_eq_nsmul]

omit [NormedSpace ℝ V] in
theorem remainder_step (hf : ∀ i, ‖f i‖ ≤ 1) {a : V} (ha : ‖a‖ ≤ 1)
    {m i : ℕ} (hm : m ≤ i) :
    ‖remainderV f a i‖ ≤ ‖remainderV f a m‖ + 2*((i:ℝ)-m) := by
  have he : remainderV f a i = remainderV f a m + ∑ j ∈ Ico m i, (f j - a) :=
    (sum_range_add_sum_Ico (fun j => f j - a) hm).symm
  rw [he]
  apply (norm_add_le _ _).trans
  refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
  apply (sum_le_sum (g:=fun _ => (2:ℝ)) fun j _ => (norm_sub_le _ _).trans (by linarith [hf j])).trans
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hm,mul_comm]

/-- Every integer endpoint lies within 2n/k of a rounded mesh point. -/
theorem mesh_point (hk : 0 < k) (hn : k ≤ n) {i : ℕ} (hi : i ≤ n) :
    ∃ j ≤ k, n*j/k ≤ i ∧ i*k ≤ n*j/k*k + 2*n := by
  have h0 := hk.trans_le hn
  let j := i*k/n
  have hj : j*n ≤ i*k := Nat.div_mul_le_self _ _
  have hx : i*k < j*n+n := Nat.lt_div_mul_add h0
  have hm := Nat.div_mul_le_self (n*j) k
  have hu : n*j < n*j/k*k+k := Nat.lt_div_mul_add hk
  have hl := Nat.mul_le_mul_right k hi
  rw [mul_comm j n] at hj hx
  refine ⟨j,le_of_mul_le_mul_left (hj.trans hl) h0,le_of_mul_le_mul_right (hm.trans hj) hk,?_⟩
  omega

/-- A finite family of prefix comparisons controls every intermediate scale.
The constants are independent of the dimension of the normed space. -/
theorem uniform_mesh (hf : ∀ i, ‖f i‖ ≤ 1) (hk : 0 < k) (hn : k ≤ n)
    (hj : ∀ j ≤ k, (k:ℝ)*‖remainderV f (ordinary f n) (n*j/k)‖ ≤ n)
    (i : ℕ) (hi : i ≤ n) : ‖remainderV f (ordinary f n) i‖ ≤ 5*n/(k:ℝ) := by
  obtain ⟨j,hl,hm,hu⟩ := mesh_point hk hn hi
  have hs := remainder_step hf (ordinary_unit hf (hk.trans_le hn)) hm
  have hk' : (0:ℝ)<k := by positivity
  have hr : (i:ℝ)*k ≤ (↑(n*j/k:ℕ):ℝ)*k + 2*n := by exact_mod_cast hu
  rw [le_div_iff₀ hk']
  linarith [mul_le_mul_of_nonneg_right hs hk'.le,hj j hl]

end
end QuarticBelowHalf
end
