module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.GapMoment

/-! # Coordinates for the sixteen pairs of opposite five-letter words -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

theorem spin_value (b : Bool) : spin b = 1 ∨ spin b = -1 := by cases b <;> simp [spin]

theorem decode_bijective : Function.Bijective decode := by
  have hh : ∀ u v : Five, decode u = decode v → u = v := by decide +kernel
  have hi : Function.Injective decode := fun _ _ h => hh _ _ h
  exact ⟨hi,Finite.injective_iff_surjective.mp hi⟩

theorem decode_end (u e x l r : Bool) :
    ((decode (u,e,x,l,r)).1 ≠ (decode (u,e,x,l,r)).2.2.2.2 ↔ e = false) ∧
    ((decode (u,e,x,l,r)).2.1 ≠ (decode (u,e,x,l,r)).2.2.2.1 ↔ l ≠ r) := by
  revert u e x l r
  decide +kernel

variable {a b d : ℝ}

set_option maxHeartbeats 1500000 in
theorem level_eval (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (u e x l r : Bool) :
    32*prob5 μ Y (decode (u,e,x,l,r)) = level a b d e x l r := by
  let w := decode (u,e,x,l,r)
  refine (five_walsh hμ hs ho hy hq (spin_value w.1) (spin_value w.2.1)
    (spin_value w.2.2.1) (spin_value w.2.2.2.1) (spin_value w.2.2.2.2)).trans ?_
  cases u <;> cases e <;> cases x <;> cases l <;> cases r <;>
    norm_num [w,decode,spin,numerator,level] <;> ring

theorem pos_levels (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) :
    feasible a b d := by
  intro x l r
  rw [← level_eval hμ hs ho hy hq true]
  exact mul_nonneg (by norm_num) (mass_pos hμ _ _ _ _ _ _)

/-- Positivity alone gives the earlier one-half bound. -/
theorem half (h : feasible a b d) : |a| ≤ 1/2 := by
  have hv (x : Bool) := And.intro (h x true true)
    (And.intro (h x false false) (h x true false))
  have hl := hv true
  have hr := hv false
  norm_num [level,spin] at hl hr
  rw [abs_le]
  constructor <;> linarith

theorem exit_constraint (h : feasible a b d) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    -6*a-2 ≤ 1-d-2*b*u := by
  have h1 := h true true true
  have h2 := h true false false
  have h3 := h true true false
  norm_num [level,spin] at h1 h2 h3
  rcases hu with rfl|rfl <;> linarith

end
end QuarticBelowHalf
end
