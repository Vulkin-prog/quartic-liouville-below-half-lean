module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Families

/-! # An arithmetic progression of step five times the starting step -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

variable {a b d prev f g t : ℝ}

/-- The algebra of the comparison and bias certificates, retaining the two
branches as affine functions of the earlier correlation. -/
theorem step_bound (hc : stepInputs prev a b d f g)
    (ht : t ≤ 1/90000)
    (hf : t * (169662810105655/12000000000) ≤ 6062284607/12000000000 + prev)
    (hg : t * (254485212828515/12000000000) ≤ 2119057757/4000000000 + prev) :
    ∀ x r, t ≤ family a b d x r := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hc
  intro x r
  cases x <;> cases r <;> linarith

/-- The higher threshold in Theorem 8.1 before decimal rounding, under the
six arithmetic dual inequalities and the cross-step comparison. -/
theorem step_first (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (hc : stepInputs prev a b d f g) (hp : -prev ≤ 1/2) :
    28 ≤ #{w : Five | 62284607/169662810105655 ≤ prob5 μ Y w} := by
  apply twenty_eight hμ hs ho hy hq h (by norm_num [exitFloor])
  exact step_bound hc (by norm_num) (by linarith) (by linarith)

/-- The sharper threshold of Corollary 8.2, keeping the smaller rational
branch exactly. -/
theorem step_second (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (hc : stepInputs prev a b d f g) (hp : -prev ≤ cutoff) :
    28 ≤ #{w : Five | 13377315644977/11119021923084206080 ≤ prob5 μ Y w} := by
  apply twenty_eight hμ hs ho hy hq h (by norm_num [exitFloor])
  unfold cutoff at hp
  exact step_bound hc (by norm_num) (by linarith) (by linarith)

/-- Explicit smaller reciprocal denominators for both branches. -/
theorem round_step :
    (1:ℝ)/2723993 < 62284607/169662810105655 ∧
    (1:ℝ)/831185 < 13377315644977/11119021923084206080 := by norm_num

/-- Verification of an averaged dual inequality. The column tests are finite
pointwise premises, allowing arbitrary integer scales and reflected columns. -/
theorem integrate_dual (hμ : law μ) (z y k c : Ω → ℝ) (δ S H K W : ℝ)
    (hS : 0 < S)
    (hz : ∀ ω, δ - 6*S*H*k ω ≤ z ω)
    (hcol : ∀ ω, z ω = 6*S*c ω - 6*y ω)
    (hy : av μ y = W) (hk : av μ k = K) :
    (W+δ/6)/S-H*K ≤ av μ c := by
  have ha := av_mono hμ (f:=fun ω => δ - 6*S*H*k ω) (g:=z) hz
  rw [funext hcol,av_sub,av_const hμ,av_mul,hk,av_sub,av_mul,av_mul,hy] at ha
  rw [sub_le_iff_le_add,div_le_iff₀ hS]
  linarith

end
end QuarticBelowHalf
end
