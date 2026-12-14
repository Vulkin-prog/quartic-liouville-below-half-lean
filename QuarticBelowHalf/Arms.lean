module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Weights

/-! # A two-sided run certificate on a single finite word -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {x y : ℕ → ℝ} {a b : ℕ} {u : ℝ}

theorem extent (x : ℕ → ℝ) (u : ℝ) :
    ∃ a : ℕ, a ≤ 13 ∧ (∀ i < a, x i = u) ∧
      ∀ i < 13, (∀ k ≤ i, x k = u) ↔ i < a := by
  let s := (range 14).filter fun a => ∀ i < a, x i = u
  have hn : s.Nonempty := ⟨0,by simp [s]⟩
  let a := s.max' hn
  have hm := mem_filter.mp (max'_mem s hn)
  refine ⟨a,Nat.le_of_lt_succ (mem_range.mp hm.1),hm.2,?_⟩
  intro i hi
  constructor
  · intro h
    exact show i+1 ≤ s.max' hn from le_max' s _ (mem_filter.mpr
      ⟨mem_range.mpr (by omega),fun k hk => h k (by omega)⟩)
  · intro h k hk
    exact hm.2 k (lt_of_le_of_lt hk h)

theorem padded_sum {m n : ℕ} (h : m ≤ n) (w : ℕ → ℝ) :
    (∑ i ∈ range n, if i < m then w i else 0) = ∑ i ∈ range m, w i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem arm_lower (hx : ∀ i, |x i| ≤ 1) (hu : u = 1 ∨ u = -1) (ha : a ≤ 13)
    (he : ∀ i < a, x i = u) :
    2*(tot wt a:ℝ) - 5000 ≤ u*arm x := by
  have ht : ∑ i ∈ range 13, (wt i:ℝ) = 5000 := by
    have hh := weight_mass
    rw [tot_eq] at hh
    exact_mod_cast hh
  have hh : (tot wt a:ℝ) = ∑ i ∈ range 13, if i < a then (wt i:ℝ) else 0 := by
    rw [padded_sum ha,tot_eq,Nat.cast_sum]
  rw [hh,← ht,arm,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i < a
  · rw [ite_eq_left h,he i h]
    rcases hu with rfl|rfl <;> linarith
  · rw [ite_eq_right h]
    obtain ⟨h1,h2⟩ := abs_le.mp (hx i)
    have h3 := Nat.cast_nonneg (α:=ℝ) (wt i)
    rcases hu with rfl|rfl <;> nlinarith [mul_le_mul_of_nonneg_left h1 h3,
      mul_le_mul_of_nonneg_left h2 h3]

theorem arms_lower (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) (hu : x 0 = 1 ∨ x 0 = -1) (ha : a ≤ 13) (hb : b ≤ 13)
    (he : ∀ i < a, x i = x 0) (hf : ∀ i < b, y i = x 0) :
    (potential a b:ℝ) ≤ (arm x + arm y)^2 := by
  unfold potential
  rcases le_or_gt 5000 (tot wt a + tot wt b) with h|h
  · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h,Nat.cast_add]
    norm_num
    have hl := arm_lower hx hu ha he
    have hr := arm_lower hy hu hb hf
    have hz : (5000:ℝ) ≤ (tot wt a:ℝ) + tot wt b := by exact_mod_cast h
    have hp := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*((tot wt a:ℝ) + tot wt b - 5000) by linarith)
      (show 2*((tot wt a:ℝ) + tot wt b - 5000) ≤ x 0*(arm x + arm y) by linarith) 2
    rcases hu with hs|hs <;> rw [hs] at hp <;> nlinarith
  · rw [Nat.sub_eq_zero_of_le h.le]
    simpa using sq_nonneg (arm x + arm y)

/-- Interior entries may be arbitrary values in the unit interval in absolute
value. The left central value is required to be saturated. -/
theorem interval_square (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hz : x 0 = 1 ∨ x 0 = -1) :
    runScore x y ≤ (arm x + arm y)^2 := by
  obtain ⟨a,ha,he,hu⟩ := extent x (x 0)
  obtain ⟨b,hb,hf,hv⟩ := extent y (x 0)
  refine le_trans (le_of_eq ?_) (arms_lower hx hy hz ha hb he hf)
  rw [runScore,← cell_sum ha hb,← padded_sum ha]
  refine sum_congr rfl fun i hi => ?_
  rw [← padded_sum hb]
  by_cases h : i < a
  · rw [ite_eq_left h]
    refine sum_congr rfl fun j hj => ?_
    simp [joined,hu i (mem_range.mp hi),hv j (mem_range.mp hj),h]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun j _ => by simp [joined,hu i (mem_range.mp hi),h]

theorem abs_signs (hx : signs x) (i : ℕ) : |x i| ≤ 1 := by
  rcases hx i with h|h <;> simp [h]

/-- Every 26-site sign word satisfies the weighted interval certificate.
The two inputs describe the left and right halves in outward order. -/
theorem word_square (hx : signs x) (hy : signs y) :
    runScore x y ≤ (arm x + arm y)^2 := by
  exact interval_square (abs_signs hx) (abs_signs hy) (hx 0)

end
end QuarticBelowHalf
end
