module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Readings

/-! # Dyadic majority identities and all oriented endpoint laws -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

/-- The three affine copies used in §2 and Appendix D. -/
theorem dyadic_product (n : ℤ) :
    quarticQ n * quarticQ (2*n) * quarticQ (2*n+1) =
      16*(n*(n+1)*(2*n+1)*(3*n+1)*(3*n+2))^2*(6*n+1)*(6*n+5) := by
  unfold quarticQ
  ring

/-- Pointwise dyadic slack. -/
theorem majority {x y z : ℝ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    x+y+z = 2+x*y*z - 4*bad x y z := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> norm_num [bad]

variable {X L T : Ω → ℝ}

/-- The exact identity holds for any choice of orientation of the three signs,
even with a nonzero product moment and unequal child means. -/
theorem majority_mean (hμ : law μ) (hx : ∀ ω, X ω = 1 ∨ X ω = -1)
    (hl : ∀ ω, L ω = 1 ∨ L ω = -1) (ht : ∀ ω, T ω = 1 ∨ T ω = -1) :
    av μ X + av μ L + av μ T =
      2 + av μ (fun ω => X ω*L ω*T ω) - 4*av μ (fun ω => bad (X ω) (L ω) (T ω)) := by
  have he := funext (fun ω => majority (hx ω) (hl ω) (ht ω))
  rw [← av_add,← av_add,he,av_sub,av_add,av_const hμ,av_mul]

/-- The finite-law part of Corollary 2.2. The single inequality on
the sum of means is weaker than three individual bounds. -/
theorem class_defect (hμ : law μ) (hx : ∀ ω, X ω = 1 ∨ X ω = -1)
    (hl : ∀ ω, L ω = 1 ∨ L ω = -1) (ht : ∀ ω, T ω = 1 ∨ T ω = -1)
    (hp : av μ (fun ω => X ω*L ω*T ω) = 0)
    (hm : av μ X + av μ L + av μ T ≤ 3*cutoff) :
    71868125/536870912 ≤ av μ (fun ω => bad (X ω) (L ω) (T ω)) := by
  unfold cutoff at hm
  linarith [majority_mean hμ hx hl ht]

/-- Both orientations of Proposition 2.1, by applying the theorem to the
oriented mass table. The two child means remain free individually. -/
theorem endpoints (a b c d e f g h m : ℝ) (hl : tripleLaw a b c d e f g h m) :
    e+f+g+h = (2-3*m)/4 ∧ |m| ≤ 2/3 ∧
    (m = 2/3 ↔ a = 1/2 ∧ b = 1/6 ∧
      (∃ θ, 0 ≤ θ ∧ θ ≤ 1/3 ∧ c = θ ∧ d = 1/3-θ) ∧
      e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hn,hr,hp,hs⟩ := hl
  refine ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,?_,?_⟩
  · intro hm
    exact ⟨by linarith,by linarith,⟨c,hc,by linarith,rfl,by linarith⟩,by linarith,by linarith,
      by linarith,by linarith⟩
  · rintro ⟨_,_,_,_,_,_,_⟩
    linarith

/-- Every parameter in the indicated closed interval gives a law at the endpoint. -/
theorem all_endpoints (θ : ℝ) (h : 0 ≤ θ) (h' : θ ≤ 1/3) :
    tripleLaw (1/2) (1/6) θ (1/3-θ) 0 0 0 0 (2/3) := by
  unfold tripleLaw
  refine ⟨?_,?_,h,?_,le_rfl,le_rfl,le_rfl,le_rfl,?_,?_,?_,?_⟩ <;> linarith

end
end QuarticBelowHalf
end
