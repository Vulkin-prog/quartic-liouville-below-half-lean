module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Coordinates

/-! # The sixteen specified words with unequal endpoints -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

variable {a b d : ℝ}

theorem improvement : 2167/1246272 < exitFloor ∧ exitFloor < 1/96 := by
  norm_num [exitFloor]

theorem run_exit (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    {u : ℝ} (hu : u = 1 ∨ u = -1) :
    32*exitFloor ≤ 1 - d - 2*b*u := by
  have hp : (1:ℝ) = 1 ∨ (1:ℝ) = -1 := Or.inl rfl
  have hn := flip_sign hp
  have he : 32 * mass μ Y 1 u 1 u (-1) = 1-d-2*b*u := by
    rw [five_walsh hμ hs ho hy hq hp hu hp hu hn]
    rcases hu with rfl|rfl <;> unfold numerator <;> ring
  have hf : 32 * mass μ Y 1 u 1 u 1 = 1+2*a+d+2*b*u := by
    rw [five_walsh hμ hs ho hy hq hp hu hp hu hp]
    rcases hu with rfl|rfl <;> unfold numerator <;> ring
  have ht := exit_constraint (pos_levels hμ hs ho hy hq) hu
  have hl := exit_gain hμ (fun ω => mod_signs hu (hs ω)) (mod_orth hu ho)
    (mod_data h hy hs hu) (by linarith)
  unfold exitFloor
  linarith

theorem lower_level (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (x l r : Bool) :
    32*(if l ≠ r then 1/96 else exitFloor) ≤ level a b d false x l r := by
  have hd := (abs_le.mp (gap_bound hμ hs ho h hq)).1
  have h1 := run_exit hμ hs ho hy hq h (u:=1) (.inl rfl)
  have h2 := run_exit hμ hs ho hy hq h (u:=-1) (.inr rfl)
  cases l <;> cases r <;> norm_num [level,spin] <;> linarith

/-- Strengthening of the finite-law part of Proposition 6.2. The eight words
whose inner letters differ still have probability at least 1/96. -/
theorem specified (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (w : Five) (hw : w.1 ≠ w.2.2.2.2) :
    (if w.2.1 ≠ w.2.2.2.1 then 1/96 else exitFloor) ≤ prob5 μ Y w := by
  obtain ⟨⟨u,e,x,l,r⟩,rfl⟩ := decode_bijective.2 w
  have hd := decode_end u e x l r
  have := hd.1.mp hw
  subst e
  simp only [hd.2]
  have hw' := level_eval hμ hs ho hy hq u false x l r
  linarith [lower_level hμ hs ho hy hq h x l r]

theorem sixteen (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y) :
    16 ≤ #{w : Five | exitFloor ≤ prob5 μ Y w} := by
  have hn : #{w : Five | w.1 ≠ w.2.2.2.2} = 16 := by decide +kernel
  rw [← hn]
  apply card_le_card
  intro w hw
  have hh := specified hμ hs ho hy hq h w (mem_filter.mp hw).2
  exact mem_filter.mpr ⟨mem_univ _,le_trans (by split;exact improvement.2.le;exact le_rfl) hh⟩

end
end QuarticBelowHalf
end
