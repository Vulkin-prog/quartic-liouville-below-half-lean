module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Flow

/-! # Weights on 416 signs for the two exceptional masks -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

theorem batch_unit {x : ℕ → ℝ} (hx : signs x) (i : ℕ) : |batch x i| ≤ 1 := by
  have hh : (∑ k ∈ range 16, |x (16*i+k)|) ≤ ∑ _k ∈ range 16, (1:ℝ) :=
    sum_le_sum fun _ _ => abs_signs hx _
  norm_num at hh
  rw [batch,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  linarith [(abs_sum_le_sum_abs (fun k => x (16*i+k)) (range 16)).trans hh]

theorem batch_pairs (ho : orthogonal416 μ Y) :
    orthogonal26 μ (fun ω i => 4*batch (Y ω) i) := by
  intro i hi j hj
  have he (ω) : 4*batch (Y ω) i * (4*batch (Y ω) j) =
      (1/16:ℝ) * ∑ k ∈ range 16, ∑ l ∈ range 16, Y ω (16*i+k)*Y ω (16*j+l) := by
    unfold batch
    simp_rw [← mul_sum,← Finset.sum_mul]
    ring
  simp_rw [he]
  rw [av_mul,av_sum μ _ (fun k ω => ∑ l ∈ range 16, Y ω (16*i+k)*Y ω (16*j+l))]
  have hh (k) (hk : k ∈ range 16) :
      av μ (fun ω => ∑ l ∈ range 16, Y ω (16*i+k)*Y ω (16*j+l)) =
        if i = j then 1 else 0 := by
    rw [av_sum μ _ (fun l ω => Y ω (16*i+k)*Y ω (16*j+l))]
    have h₁ := mem_range.mp hk
    rw [sum_eq_single_of_mem k hk]
    · rw [ho _ (by omega) _ (by omega)]
      simp
    · intro l hl hn
      have := mem_range.mp hl
      rw [ho _ (by omega) _ (by omega),ite_eq_right (by omega)]
  rw [sum_congr rfl hh]
  norm_num

theorem batch_mean (ho : orthogonal416 μ Y) :
    av μ (fun ω => (arm (leftArm (batch (Y ω))) + arm (rightArm (batch (Y ω))))^2) = 289815 := by
  have hh := square_mean (batch_pairs ho)
  have he (ω) : (arm (leftArm (fun i => 4*batch (Y ω) i)) +
      arm (rightArm (fun i => 4*batch (Y ω) i)))^2 =
      16*(arm (leftArm (batch (Y ω))) + arm (rightArm (batch (Y ω))))^2 := by
    have hh (x : ℕ → ℝ) : arm (fun i => 4*x i) = 4*arm x := by
      rw [arm,arm,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    unfold leftArm rightArm
    rw [hh (fun i => batch (Y ω) (12-i)),hh (fun i => batch (Y ω) (13+i))]
    ring
  simp_rw [he] at hh
  rw [av_mul] at hh
  linarith

theorem batch_score {x : ℕ → ℝ} (hx : signs x) :
    blockScore x ≤ (arm (leftArm (batch x)) + arm (rightArm (batch x)))^2 := by
  by_cases hh : batch x 12 = 1 ∨ batch x 12 = -1
  · have hs : blockScore x = runScore (leftArm (batch x)) (rightArm (batch x)) := by
      simp only [blockScore,runScore,saturated,hh,ite_true]
    rw [hs]
    exact interval_square (fun _ => batch_unit hx _) (fun _ => batch_unit hx _) hh
  · simpa [blockScore,saturated,hh] using
      sq_nonneg (arm (leftArm (batch x))+arm (rightArm (batch x)))

theorem stay_batch {x : ℕ → ℝ} (hx : signs x) {i j : ℕ} (hi : i < 13) :
    stay x (16*(12-i)) (16*(i+j+2)) ≤ saturated x i j := by
  unfold stay
  split
  · next h =>
    have he (a) (ha : 12-i ≤ a) (hb : a ≤ 13+j) : batch x a = x (16*(12-i)) := by
      have hh (k) (hk : k ∈ range 16) : x (16*a+k)= x (16*(12-i)) := by
        have := mem_range.mp hk
        rw [← h (16*(a-(12-i))+k) (by omega)]
        congr 1
        omega
      rw [batch,sum_congr rfl hh]
      norm_num
      ring
    have hz : batch x 12 = 1 ∨ batch x 12 = -1 := by
      rw [he 12 (by omega) (by omega)]
      exact hx _
    rw [saturated,ite_eq_left hz,joined,ite_eq_left]
    constructor
    · intro k hk
      unfold leftArm
      rw [he _ (by omega) (by omega),he _ (by omega) (by omega)]
    · intro k hk
      unfold rightArm leftArm
      rw [he _ (by omega) (by omega),he _ (by omega) (by omega)]
  · unfold saturated joined
    split_ifs <;> norm_num

end
end QuarticBelowHalf
end
