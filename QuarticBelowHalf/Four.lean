module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Dyadic

/-! # Consequences of a bound on the fourth moment of a sign quadruple -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

variable {s0 s1 s2 s3 : ℝ}

set_option maxHeartbeats 600000 in
theorem four_expand {x : ℕ → ℝ} (hx : signs x)
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) :
    16*cyl4 x s0 s1 s2 s3 =
      1 + (s0) * (x 0) +
      (s1) * (x 1) +
      (s0*s1) * (x 0*x 1) +
      (s2) * (x 2) +
      (s0*s2) * (x 0*x 2) +
      (s1*s2) * (x 1*x 2) +
      (s0*s1*s2) * (x 0*x 1*x 2) +
      (s3) * (x 3) +
      (s0*s3) * (x 0*x 3) +
      (s1*s3) * (x 1*x 3) +
      (s0*s1*s3) * (x 0*x 1*x 3) +
      (s2*s3) * (x 2*x 3) +
      (s0*s2*s3) * (x 0*x 2*x 3) +
      (s1*s2*s3) * (x 1*x 2*x 3) +
      (s0*s1*s2*s3) * (x 0*x 1*x 2*x 3) := by
  have he : 16*cyl4 x s0 s1 s2 s3 =
      (1+s0*x 0)*(1+s1*x 1)*(1+s2*x 2)*(1+s3*x 3) := by
    rw [point_factor (hx 0) h0,point_factor (hx 1) h1,
      point_factor (hx 2) h2,point_factor (hx 3) h3]
    simp [cyl4,mul_ite,ite_mul,ite_and]
    split_ifs <;> norm_num
  rw [he]
  ring

/-- Walsh inversion for every choice and ordering of the four signs. -/
theorem four_mass (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (hp : proper4 μ Y)
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) :
    16*av μ (fun ω => cyl4 (Y ω) s0 s1 s2 s3) =
      1 + (s0*s1*s2*s3) * av μ (fun ω => Y ω 0*Y ω 1*Y ω 2*Y ω 3) := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13⟩ := hp
  have hh := congrArg (av μ) (funext fun ω => four_expand (hs ω) h0 h1 h2 h3)
  simpa only [av_mul,av_add,av_const hμ,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,mul_zero,add_zero] using hh

/-- Conditional finite form of Corollary 1.2 for any quadruple with the
proper moments, including the canonical ordered four affine forms. -/
theorem four_floor (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (hp : proper4 μ Y)
    (hc : |av μ (fun ω => Y ω 0*Y ω 1*Y ω 2*Y ω 3)| ≤ cutoff)
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1)
    (h2 : s2 = 1 ∨ s2 = -1) (h3 : s3 = 1 ∨ s3 = -1) :
    (1-cutoff)/16 ≤ av μ (fun ω => cyl4 (Y ω) s0 s1 s2 s3) := by
  have hh := four_mass hμ hs hp h0 h1 h2 h3
  have he : (s0*s1*s2*s3)^2 = 1 := by
    simp only [mul_pow,sq_sign h0,sq_sign h1,sq_sign h2,sq_sign h3,one_mul]
  obtain ⟨hu,hv⟩ := abs_le.mp hc
  rcases sq_eq_one_iff.mp he with he|he <;> rw [he] at hh <;> linarith

/-- The probability of either sign of a bounded sign-valued observable. -/
theorem sign_floor (hμ : law μ) (X : Ω → ℝ) (hx : ∀ ω, X ω = 1 ∨ X ω = -1)
    (hc : |av μ X| ≤ cutoff) (h0 : s0 = 1 ∨ s0 = -1) :
    (1-cutoff)/2 ≤ av μ (fun ω => if X ω = s0 then 1 else 0) := by
  have hh := congrArg (av μ) (funext fun ω => point_factor (hx ω) h0)
  rw [av_add,av_const hμ,av_mul,av_mul] at hh
  obtain ⟨hu,hv⟩ := abs_le.mp hc
  rcases h0 with rfl|rfl <;> linarith

end
end QuarticBelowHalf
end
