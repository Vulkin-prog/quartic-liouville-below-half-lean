module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Modulate

/-! # Three translates of the quartic with the middle site omitted -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

theorem gap_sign {x : ℕ → ℝ} (h : signs x) (i : ℕ) : gap x i = 1 ∨ gap x i = -1 := by
  apply sq_eq_one_iff.mp
  simp only [gap,mul_pow,fun j => sq_sign (h j),mul_one]

theorem gap_triple {x : ℕ → ℝ} (h : signs x) :
    gap x 0 * gap x 1 * gap x 2 = x 0 * x 6 := by
  calc
    _ = x 0 * x 6 * (x 1)^2 * (x 2)^2 * (x 3)^2 * (x 4)^2 * (x 5)^2 := by
      unfold gap
      norm_num
      ring
    _ = _ := by simp only [fun j => sq_sign (h j),mul_one]

theorem gap_range {x : ℕ → ℝ} (h : signs x) :
    |gap x 0 + gap x 1 + gap x 2 - x 0*x 6| ≤ 2 := by
  rw [← gap_triple h]
  rcases gap_sign h 0 with h0|h0 <;> rcases gap_sign h 1 with h1|h1 <;>
    rcases gap_sign h 2 with h2|h2 <;> norm_num [h0,h1,h2]

variable {a b d : ℝ}

/-- The two-thirds bound in Lemma 6.1 follows on seven sites, without a limiting run argument. -/
theorem gap_bound (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (h : sameFive μ Y) (hq : quartics μ Y a b d) : |d| ≤ 2/3 := by
  have hd (n : ℕ) (hn : n ≤ 21) : av μ (fun ω => gap (Y ω) n) = d :=
    (h n hn (fun i j _ l r => i*j*l*r)).trans hq.2.2.1
  let f := fun ω => gap (Y ω) 0 + gap (Y ω) 1 + gap (Y ω) 2 - Y ω 0 * Y ω 6
  have he : av μ f = d+d+d := by
    unfold f
    rw [av_sub,av_add,av_add,hd 0 (by decide),hd 1 (by decide),hd 2 (by decide),
      ho 0 (by decide) 6 (by decide)]
    norm_num
  have hl : av μ (fun _ => -2) ≤ av μ f :=
    av_mono hμ (fun ω => (abs_le.mp (gap_range (hs ω))).1)
  have hr : av μ f ≤ av μ (fun _ => 2) :=
    av_mono hμ (fun ω => (abs_le.mp (gap_range (hs ω))).2)
  rw [he,av_const hμ] at hl hr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mass_pos (hμ : law μ) (Y : Ω → ℕ → ℝ) (s0 s1 s2 s3 s4 : ℝ) :
    0 ≤ mass μ Y s0 s1 s2 s3 s4 :=
  sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (by simp only [cyl];split <;> norm_num)

end
end QuarticBelowHalf
end
