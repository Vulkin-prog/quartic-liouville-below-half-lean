module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Transfer

/-! # From all divergent logarithmic windows to ordinary averages -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : ℕ → V} {u n k : ℕ} {D : ℝ}

variable {l : Filter ℕ} {b : ℝ}

/-- Extract a fixed ratio from the sequential hypothesis. -/
theorem window_tail (hw' : logWindows f b) : windowsV f b := by
  intro ε hε
  by_contra! h
  have hh (i : ℕ) : ∃ u v : ℕ, 0 < u ∧ (i+2)*u ≤ v ∧
      (b+ε)*volumeH u v < ‖weightedV f u v‖ := by
    obtain ⟨u,n,h₁,h₂,h₃⟩ := h (i+2) (by omega)
    exact ⟨u,n,h₁,h₂,h₃⟩
  choose u v hu hv hb using hh
  have h2 (i) : 2*u i ≤ v i := (Nat.mul_le_mul_right _ (show 2 ≤ i+2 by omega)).trans (hv i)
  have he (i) : 0 < u i ∧ u i < v i := ⟨hu i,by have := h2 i;have := hu i;omega⟩
  have hr : Tendsto (fun i => (v i:ℝ)/u i) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro i
    have := hu i
    rw [le_div_iff₀ (by positivity : 0 < (u i:ℝ))]
    exact_mod_cast (Nat.mul_le_mul_right _ (by omega : i ≤ i+2)).trans (hv i)
  obtain ⟨i,hi⟩ := (hw' u v he (Real.tendsto_log_atTop.comp hr) ε hε).exists
  have hpos : 0 < volumeH (u i) (v i) :=
    lt_of_lt_of_le (by norm_num) (volume_lower ((hu i).trans (he i).2) (h2 i))
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hpos] at hi
  exact (not_lt_of_ge (hi.trans_eq (mul_comm _ _))) (hb i)

/-- Sequential form of Lemma 10.1 for any real normed vector space, in
particular complex scalars. A filter may restrict the endpoints outside E. -/
theorem ordinary_bound (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop)
    (hr : ratioV f l) (hw' : logWindows f b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ‖ordinary f n‖ ≤ b+ε :=
  isotopy_transfer hf hl hr (window_tail hw') ε hε

end
end QuarticBelowHalf
end
