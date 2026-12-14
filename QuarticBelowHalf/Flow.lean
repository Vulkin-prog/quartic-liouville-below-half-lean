module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Step

/-! # A stationary vertex potential instead of a bound on cycle length -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {P W : Edge → ℝ} {M : Finset Edge} {rev : Edge → Edge} {t : ℝ}

/-- The two vertex numbers in the six-letter quotient agree with the
unreduced formulas on all 32 edges. -/
theorem six_numbers :
    ∀ e : Edge, (src6 e).val = e.val/2 ∧ (dst6 e).val = min e.val (31-e.val) := by
  decide +kernel

/-- Any invariant set of at most 21 pairs fits in an invariant 20- or 21-pair mask.
The involution can have fixed points. -/
theorem fill_mask {M : Finset Edge} (hi : Function.Involutive rev) (hs : #M ≤ 21)
    (hr : ∀ e ∈ M, rev e ∈ M) : ∃ T, M ⊆ T ∧ mask6 rev T := by
  by_cases hc : 20 ≤ #M
  · exact ⟨M,Subset.rfl,hc,hs,hr⟩
  have hn : #M < #(univ : Finset Edge) := by simp [Edge];omega
  obtain ⟨e,_,he⟩ := exists_mem_notMem_of_card_lt_card hn
  let S := insert (rev e) (insert e M)
  have hu : #S ≤ #M+2 := (card_insert_le _ _).trans (by rw [card_insert_of_notMem he])
  have hl : #M+1 ≤ #S := by
    rw [← card_insert_of_notMem he]
    exact card_le_card (subset_insert _ _)
  have ht : ∀ j ∈ S, rev j ∈ S := by
    intro j hj
    simp only [S,mem_insert] at hj ⊢
    rcases hj with rfl|rfl|hm
    · exact .inr (.inl (hi e))
    · exact .inl rfl
    · exact .inr (.inr (hr _ hm))
  obtain ⟨T,hs',hm⟩ := fill_mask (M:=S) hi (by omega) ht
  exact ⟨T,Subset.trans (fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx)) hs',hm⟩
termination_by 21 - #M
decreasing_by unfold S at hl; omega

/-- Stationarity cancels the potential. Negative residuals can be discarded. -/
theorem potential_cancel (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P)
    (W : Edge → ℝ) (h : Node → ℝ) :
    (∑ e, P e * W e) ≤ ∑ e, P e * debit W h e := by
  calc
    _ = ∑ e, P e * (W e + (h (src6 e) - h (dst6 e))) := by
      simp only [mul_add,sum_add_distrib,hb h,add_zero]
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hp e)

/-- A positive test of total cost c forces at least one pair off the mask to
carry at least twice the target mass as soon as its mean is at least 2tc. -/
theorem forced_edge (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P)
    (hc : tests6 rev P t) (hm : mask6 rev M) : ∃ e, e ∉ M ∧ 2*t ≤ P e := by
  obtain ⟨W,h,hz,hs,hw⟩ := hc M hm
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hs.ne'
  have hn (e) : 0 ≤ debit W h e := le_max_left _ _
  by_contra! h'
  have hlt : ∑ e, P e * debit W h e < ∑ e, 2*t*debit W h e := by
    apply sum_lt_sum
    · intro e _
      by_cases he : e ∈ M
      · simp [hz e he]
      · exact mul_le_mul_of_nonneg_right (h' e he).le (hn _)
    · exact ⟨i,mem_univ _,mul_lt_mul_of_pos_right (h' i (fun h => hi (hz i h)))
        (lt_of_le_of_ne (hn i) (Ne.symm hi))⟩
  rw [← mul_sum] at hlt
  exact (not_lt_of_ge (hw.trans (potential_cancel hp hb W h))) hlt

/-- Finite six-letter theorem. Both signs of each pair are counted, so ties at
the threshold count in full. Only the test table and the law data are inputs. -/
theorem forty_four (hp : ∀ e, 0 ≤ P e) (hb : balanced6 P) (hi : Function.Involutive rev)
    (hr : ∀ e, P (rev e) = P e) (hc : tests6 rev P t) :
    44 ≤ #{w : Bool × Edge | t ≤ P w.2 / 2} := by
  let E := univ.filter (fun e => 2*t ≤ P e)
  have he : 22 ≤ #E := by
    by_contra! h
    obtain ⟨T,hs,hm⟩ := fill_mask (M:=E) hi (by omega) (by
      intro e he
      simp only [E,mem_filter,mem_univ,true_and,hr] at he ⊢
      exact he)
    obtain ⟨e,hex,hn⟩ := forced_edge hp hb hc hm
    exact hex (hs (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have hs : #{w : Bool × Edge | t ≤ P w.2 / 2} = #E+#E := by
    simp only [E,card_filter,Fintype.sum_prod_type,Fintype.sum_bool,le_div_iff₀
      (by norm_num : (0:ℝ) < 2),mul_comm t]
  omega

end
end QuarticBelowHalf
end
