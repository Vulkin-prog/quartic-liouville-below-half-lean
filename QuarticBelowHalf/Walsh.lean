module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Exit

/-! # The five-sign law with the arithmetic inputs isolated -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

variable {a b d s0 s1 s2 s3 s4 : ℝ}

theorem point_factor {x s : ℝ} (hx : x = 1 ∨ x = -1) (hs : s = 1 ∨ s = -1) :
    1 + s*x = 2 * (if x = s then (1:ℝ) else 0) := by
  rcases hx with rfl|rfl <;> rcases hs with rfl|rfl <;> norm_num

theorem cylinder_product {x : ℕ → ℝ} (hx : signs x)
    (h0 : s0 = 1 ∨ s0 = -1)
    (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1)
    (h4 : s4 = 1 ∨ s4 = -1) :
    32 * cyl x 0 s0 s1 s2 s3 s4 = (1+s0*x 0)*(1+s1*x 1)*(1+s2*x 2)*(1+s3*x 3)*(1+s4*x 4) := by
  rw [point_factor (hx 0) h0,
    point_factor (hx 1) h1,
    point_factor (hx 2) h2,
    point_factor (hx 3) h3,
    point_factor (hx 4) h4]
  simp [cyl,mul_ite,ite_mul,ite_and]
  split_ifs <;> norm_num

theorem flip_sign {x : ℝ} (h : x = 1 ∨ x = -1) : -x = 1 ∨ -x = -1 := by
  rcases h with rfl|rfl <;> norm_num

set_option maxHeartbeats 800000 in
omit [Fintype Ω] in
theorem paired_cylinder (Y : Ω → ℕ → ℝ) (hs : ∀ ω, signs (Y ω))
    (h0 : s0 = 1 ∨ s0 = -1)
    (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1)
    (h4 : s4 = 1 ∨ s4 = -1) (ω : Ω) :
    16 * (cyl (Y ω) 0 s0 s1 s2 s3 s4 + cyl (Y ω) 0 (-s0) (-s1) (-s2) (-s3) (-s4)) =
      1 + (s0*s1) * (Y ω 0*Y ω 1) +
      (s0*s2) * (Y ω 0*Y ω 2) +
      (s0*s3) * (Y ω 0*Y ω 3) +
      (s0*s4) * (Y ω 0*Y ω 4) +
      (s1*s2) * (Y ω 1*Y ω 2) +
      (s1*s3) * (Y ω 1*Y ω 3) +
      (s1*s4) * (Y ω 1*Y ω 4) +
      (s2*s3) * (Y ω 2*Y ω 3) +
      (s2*s4) * (Y ω 2*Y ω 4) +
      (s3*s4) * (Y ω 3*Y ω 4) +
      (s1*s2*s3*s4) * (Y ω 1*Y ω 2*Y ω 3*Y ω 4) +
      (s0*s2*s3*s4) * (Y ω 0*Y ω 2*Y ω 3*Y ω 4) +
      (s0*s1*s3*s4) * (Y ω 0*Y ω 1*Y ω 3*Y ω 4) +
      (s0*s1*s2*s4) * (Y ω 0*Y ω 1*Y ω 2*Y ω 4) +
      (s0*s1*s2*s3) * (Y ω 0*Y ω 1*Y ω 2*Y ω 3) := by
  have hp := cylinder_product (hs ω) h0 h1 h2 h3 h4
  have hm := cylinder_product (hs ω) (flip_sign h0) (flip_sign h1) (flip_sign h2) (flip_sign h3) (flip_sign h4)
  linarith only [hp,hm]

set_option maxHeartbeats 900000 in
/-- Lemma 6.1 on any finite sign law with the specified even moments and sign symmetry. -/
theorem five_walsh (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d)
    (h0 : s0 = 1 ∨ s0 = -1)
    (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1)
    (h4 : s4 = 1 ∨ s4 = -1) :
    32 * mass μ Y s0 s1 s2 s3 s4 = numerator a b d s0 s1 s2 s3 s4 := by
  obtain ⟨qa,qb,qd,qb',qa'⟩ := hq
  have he := congrArg (av μ) (funext (paired_cylinder Y hs h0 h1 h2 h3 h4))
  rw [av_mul,av_add] at he
  change 16 * (mass μ Y s0 s1 s2 s3 s4 + mass μ Y (-s0) (-s1) (-s2) (-s3) (-s4)) = _ at he
  rw [← hy] at he
  simp only [av_add,av_mul,av_const hμ,qa,qb,qd,qb',qa',
    (show av μ (fun ω => Y ω 0 * Y ω 1) = 0 by
      simpa using ho 0 (by decide) 1 (by decide)),
    (show av μ (fun ω => Y ω 0 * Y ω 2) = 0 by
      simpa using ho 0 (by decide) 2 (by decide)),
    (show av μ (fun ω => Y ω 0 * Y ω 3) = 0 by
      simpa using ho 0 (by decide) 3 (by decide)),
    (show av μ (fun ω => Y ω 0 * Y ω 4) = 0 by
      simpa using ho 0 (by decide) 4 (by decide)),
    (show av μ (fun ω => Y ω 1 * Y ω 2) = 0 by
      simpa using ho 1 (by decide) 2 (by decide)),
    (show av μ (fun ω => Y ω 1 * Y ω 3) = 0 by
      simpa using ho 1 (by decide) 3 (by decide)),
    (show av μ (fun ω => Y ω 1 * Y ω 4) = 0 by
      simpa using ho 1 (by decide) 4 (by decide)),
    (show av μ (fun ω => Y ω 2 * Y ω 3) = 0 by
      simpa using ho 2 (by decide) 3 (by decide)),
    (show av μ (fun ω => Y ω 2 * Y ω 4) = 0 by
      simpa using ho 2 (by decide) 4 (by decide)),
    (show av μ (fun ω => Y ω 3 * Y ω 4) = 0 by
      simpa using ho 3 (by decide) 4 (by decide)),mul_zero,add_zero] at he
  unfold numerator
  linarith only [he]

end
end QuarticBelowHalf
end
