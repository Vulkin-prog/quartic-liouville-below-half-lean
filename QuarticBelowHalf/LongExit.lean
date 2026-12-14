module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Blocks

/-! # A weighted charge on exceptional exits -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

theorem batch_budget :
    ∑ i ∈ range 13, ∑ j ∈ range 13, (cell i j:ℝ)*batchCost i j = 22358821760 := by
  have hh : tot (fun i => tot (fun j => cell i j * batchCost i j) 13) 13 =
      22358821760 := by decide +kernel
  simp only [tot_eq] at hh
  exact_mod_cast hh

theorem stay_next (x : ℕ → ℝ) (n k : ℕ) :
    stay x n (5+k) - (stay x (n+k) 5 - stay x (n+k) 6) ≤ stay x n (5+k+1) := by
  have he := stay_anti x (n+k) (show 5 ≤ 6 by decide)
  by_cases h : ∀ i < 5+k, x (n+i) = x n
  · have hb (j) (hj : j < 5) : x (n+k+j) = x (n+k) := by
      rw [add_assoc,h (k+j) (by omega),h k (by omega)]
    unfold stay
    rw [ite_eq_left h,ite_eq_left hb]
    split
    · next hg =>
      have hh (i) (hi : i < 5+k+1) : x (n+i) = x n := by
        by_cases he' : i < 5+k
        · exact h i he'
        · rw [show n+i = n+k+5 by omega,hg 5 (by decide),h k (by omega)]
      rw [ite_eq_left hh]
      norm_num
    · split <;> norm_num
  · rw [stay,ite_eq_right h]
    exact (sub_nonpos.mpr (sub_nonneg.mpr he)).trans (by unfold stay;split <;> norm_num)

theorem five_lower (hμ : law μ) (hd : fiveRunData μ Y R p) (n L : ℕ)
    (hn : n ≤ 410) (hl : n+L ≤ 416) :
    R - p*(↑(L-5:ℕ):ℝ) ≤ av μ (fun ω => stay (Y ω) n L) := by
  suffices hh : ∀ k : ℕ, n + k ≤ 411 →
      R - p*k ≤ av μ (fun ω => stay (Y ω) n (5+k)) by
    exact (hh (L-5) (by omega)).trans (av_mono hμ (fun ω => stay_anti _ _ (by omega)))
  intro k
  induction k with
  | zero =>
    intro _
    simp [hd.1 n hn]
  | succ k ih =>
    intro hk
    have hu := av_mono hμ (fun ω => stay_next (Y ω) n k)
    rw [av_sub,hd.2 (n+k) (by omega)] at hu
    rw [Nat.cast_succ,← add_assoc]
    linarith [ih (by omega)]

theorem saturated_mass (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (hr : fiveRunData μ Y R p) {i j : ℕ}
    (hi : i < 13) (hj : j < 13) :
    R - p*(batchCost i j:ℝ) ≤
      av μ (fun ω => saturated (Y ω) i j) := by
  rw [show batchCost i j = 16*(i+j+2)-5 by rfl]
  exact (five_lower hμ hr (16*(12-i)) (16*(i+j+2)) (by omega) (by omega)).trans
    (av_mono hμ (fun ω => stay_batch (hs ω) hi))

theorem saturated_mean (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (hr : fiveRunData μ Y R p) :
    100000000*R - p*22358821760 ≤
      av μ (fun ω => blockScore (Y ω)) := by
  have he : 100000000*R - p*22358821760 =
      ∑ i ∈ range 13, ∑ j ∈ range 13, (cell i j:ℝ) * (R - p*batchCost i j) := by
    rw [← cell_mass,← batch_budget]
    simp only [Finset.sum_mul,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he,show (fun ω => blockScore (Y ω)) =
    fun ω => ∑ i ∈ range 13, ∑ j ∈ range 13,
      cell i j * saturated (Y ω) i j by rfl]
  rw [av_sum μ _ (fun i ω => ∑ j ∈ range 13, cell i j *
    saturated (Y ω) i j)]
  refine sum_le_sum fun i hi => ?_
  rw [av_sum μ _ (fun j ω => cell i j * saturated (Y ω) i j)]
  refine sum_le_sum fun j hj => ?_
  rw [av_mul]
  exact mul_le_mul_of_nonneg_left (saturated_mass hμ hs hr (mem_range.mp hi) (mem_range.mp hj))
    (Nat.cast_nonneg _)


/-- A 416-site law bound. p counts both signs of a length-five exit. -/
theorem long_exit (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal416 μ Y)
    (hr : fiveRunData μ Y R p) :
    100000000 * R ≤ 289815 + 22358821760 * p := by
  have hh := av_mono hμ (fun ω => batch_score (hs ω))
  rw [batch_mean ho] at hh
  linarith [saturated_mean hμ hs hr]

/-- Exceptional masks. Among the eight words with two positive quartics,
R accounts for the run pair. The other six words have total mass u−R. -/
theorem exceptional_test (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal416 μ Y)
    (hr : fiveRunData μ Y R p) (u : ℝ) (hu : (1-2*cutoff)/4 ≤ u) :
    45917643520 * target6 ≤ 100000000*(u-R) + 22358821760*p := by
  unfold cutoff at hu
  unfold target6
  linarith [long_exit hμ hs ho hr]

/-- The arithmetic comparison against both iterations and the published number. -/
theorem gain6 : (1:ℝ)/152463 < target6 ∧
    1555 * ((8707:ℝ)/2064851523584) < target6 ∧
    46 * ((8707:ℝ)/2064851523584) < (8707:ℝ)/44362044452 ∧
    (8707:ℝ)/44362044452 < target6 := by norm_num [target6]

end
end QuarticBelowHalf
end
