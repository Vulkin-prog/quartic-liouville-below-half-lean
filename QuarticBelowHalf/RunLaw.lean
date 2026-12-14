module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Arms

/-! # Run propagation on finite probability laws -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

theorem av_mono (hμ : law μ) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    av μ f ≤ av μ g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hμ.1 ω)

theorem av_add (μ f g : Ω → ℝ) :
    av μ (fun ω => f ω + g ω) = av μ f + av μ g := by
  simp only [av,mul_add,sum_add_distrib]

theorem av_sub (μ f g : Ω → ℝ) :
    av μ (fun ω => f ω - g ω) = av μ f - av μ g := by
  simp only [av,mul_sub,sum_sub_distrib]

theorem av_mul (μ : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    av μ (fun ω => c * f ω) = c * av μ f := by
  simp only [av,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem av_const (hμ : law μ) (c : ℝ) : av μ (fun _ => c) = c := by
  rw [av,← sum_mul,hμ.2,one_mul]

theorem av_sum {ι : Type} (μ : Ω → ℝ) (s : Finset ι) (f : ι → Ω → ℝ) :
    av μ (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, av μ (f i) := by
  simp only [av,mul_sum]
  exact sum_comm

theorem stay_anti (x : ℕ → ℝ) (n : ℕ) {L M : ℕ} (h : L ≤ M) :
    stay x n M ≤ stay x n L := by
  unfold stay
  split
  · next hm =>
    rw [ite_eq_left (show ∀ k < L, x (n+k) = x n from fun k hk => hm k (hk.trans_le h))]
  · split <;> norm_num

theorem stay_step (x : ℕ → ℝ) (n k : ℕ) :
    stay x n (4+k) - (stay x (n+k) 4 - stay x (n+k) 5) ≤ stay x n (4+k+1) := by
  have he := stay_anti x (n+k) (show 4 ≤ 5 by decide)
  by_cases h : ∀ i < 4+k, x (n+i) = x n
  · have hb (j) (hj : j < 4) : x (n+k+j) = x (n+k) := by
      rw [add_assoc,h (k+j) (by omega),h k (by omega)]
    unfold stay
    rw [ite_eq_left h,ite_eq_left hb]
    split
    · next hg =>
      have hh (i) (hi : i < 4+k+1) : x (n+i) = x n := by
        by_cases he' : i < 4+k
        · exact h i he'
        · rw [show n+i = n+k+4 by omega,hg 4 (by decide),h k (by omega)]
      rw [ite_eq_left hh]
      norm_num
    · split <;> norm_num
  · rw [stay,ite_eq_right h]
    exact (sub_nonpos.mpr (sub_nonneg.mpr he)).trans (by unfold stay;split <;> norm_num)

theorem stay_lower (hμ : law μ) (hd : runData μ Y R p) (n L : ℕ)
    (hn : n ≤ 21) (hl : n+L ≤ 26) :
    R - 2*p*(↑(L-4:ℕ):ℝ) ≤ av μ (fun ω => stay (Y ω) n L) := by
  suffices hh : ∀ k : ℕ, n + k ≤ 22 →
      R - 2*p*k ≤ av μ (fun ω => stay (Y ω) n (4+k)) by
    exact (hh (L-4) (by omega)).trans (av_mono hμ (fun ω => stay_anti _ _ (by omega)))
  intro k
  induction k with
  | zero =>
    intro _
    simp [hd.1 n hn]
  | succ k ih =>
    intro hk
    have hu := av_mono hμ (fun ω => stay_step (Y ω) n k)
    rw [av_sub,hd.2 (n+k) (by omega)] at hu
    rw [Nat.cast_succ,← add_assoc]
    linarith [ih (by omega)]

theorem stay_joined (x : ℕ → ℝ) {i j : ℕ} (hi : i < 13) :
    stay x (12-i) (i+j+2) ≤ joined (leftArm x) (rightArm x) i j := by
  unfold stay joined
  split
  · next h =>
    have he : x 12 = x (12-i) := by simpa [Nat.sub_add_cancel (by omega : i ≤ 12)] using h i (by omega)
    rw [ite_eq_left]
    constructor
    · intro k hk
      unfold leftArm
      rw [Nat.sub_zero,he,← h (i-k) (by omega)]
      congr 1
      omega
    · intro k hk
      unfold rightArm leftArm
      rw [Nat.sub_zero,he,← h (i+1+k) (by omega)]
      congr 1
      omega
  · split <;> norm_num

end
end QuarticBelowHalf
end
