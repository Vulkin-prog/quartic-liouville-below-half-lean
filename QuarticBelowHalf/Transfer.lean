module

public import QuarticBelowHalf.Mesh
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Module.BigOperators

/-! # A normed-space transfer using only rounded fractions of the endpoint -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
@[expose] public section

open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f : ℕ → V} {u n k : ℕ} {D : ℝ}

variable {l : Filter ℕ} {b : ℝ}

/-- The real denominator before rounding contributes at most one unit of
error. No assumption is made at endpoints outside l. -/
theorem ratio_mesh (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop) (hr : ratioV f l) :
    meshV f l := by
  intro k hk j hj
  by_cases hz : j = 0
  · subst j
    exact Eventually.of_forall fun _ => by simp [remainderV,prefixV]
  have hj' : 0 < j := by omega
  have hk' : (0:ℝ) < k := by positivity
  have h := hr k hk j hj' hj (1/(2*k)) (by positivity)
  have he : ∀ᶠ n in l, 2*k ≤ n := (eventually_ge_atTop _).filter_mono hl
  refine (h.and he).mono ?_
  intro n hh
  obtain ⟨hu,hn⟩ := hh
  have hn' : 0 < n := by omega
  let a := (n:ℝ)*j/k
  let m := n*j/k
  let y := ordinary f n
  have ha : 0 < a := by unfold a; positivity
  have hm : (m:ℝ) ≤ a := by
    unfold a
    rw [le_div_iff₀ hk']
    exact_mod_cast Nat.div_mul_le_self (n*j) k
  have h1 : a ≤ m+1 := by
    unfold a
    rw [div_le_iff₀ hk',add_mul,one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a:=n*j) hk).le
  have h2 : a ≤ n := by
    unfold a
    rw [div_le_iff₀ hk']
    exact_mod_cast Nat.mul_le_mul_left n hj
  have heq : remainderV f y m =
      a • (a⁻¹ • prefixV f m - y) + (a-(m:ℝ)) • y := by
    rw [remainder_eq,smul_sub,smul_inv_smul₀ ha.ne',sub_smul]
    abel
  have hu' : ‖a⁻¹ • prefixV f m - y‖ ≤ 1/(2*k) := hu
  have hh : ‖remainderV f y m‖ ≤ n*(1/(2*(k:ℝ)))+1 := by
    rw [heq]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg (sub_nonneg.mpr hm)]
    apply add_le_add (mul_le_mul h2 hu' (norm_nonneg _) (by positivity))
    have hh := mul_le_mul_of_nonneg_left (ordinary_unit hf hn') (sub_nonneg.mpr hm)
    change (a-m)*‖ordinary f n‖ ≤ (1:ℝ)
    linarith
  apply (mul_le_mul_of_nonneg_left hh hk'.le).trans
  have hn'' : 2*(k:ℝ) ≤ n := by exact_mod_cast hn
  field_simp
  linarith

/-- Finite error estimate before any window or mesh is sent to infinity. -/
theorem mesh_transfer (hf : ∀ i, ‖f i‖ ≤ 1) (hk : 0 < k) (hn : k ≤ n)
    (hu : u < n)
    (hj : ∀ j ≤ k, (k:ℝ)*‖remainderV f (ordinary f n) (n*j/k)‖ ≤ n) :
    volumeH u n * ‖ordinary f n‖ ≤
      ‖weightedV f u n‖ + 2*hw u*(5*n/(k:ℝ)) := by
  have hh := vector_abel (f:=fun i => f i - ordinary f n) hu
    (fun i _ hi => uniform_mesh hf hk hn hj i hi)
  have hx : weightedV (fun i => f i - ordinary f n) u n =
      weightedV f u n - volumeH u n • ordinary f n := by
    simp [weightedV,volumeH,smul_sub,sum_sub_distrib,sum_smul]
  rw [hx] at hh
  have hpos : 0 ≤ volumeH u n := sum_nonneg fun _ _ => (hw_pos _).le
  have ht := norm_sub_le (weightedV f u n)
    (weightedV f u n - volumeH u n • ordinary f n)
  rw [sub_sub_cancel,norm_smul,Real.norm_of_nonneg hpos] at ht
  exact ht.trans (add_le_add le_rfl hh)

/-- The transfer in Lemma 10.1 needs only one precision per mesh. -/
theorem from_mesh (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop)
    (hr : meshV f l) (hw' : windowsV f b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ‖ordinary f n‖ ≤ b+ε := by
  obtain ⟨d,hd,hwin⟩ := hw' (ε/2) (by linarith)
  obtain ⟨k,hk⟩ := exists_nat_gt (40*d/ε)
  have hd0 : 0 < d := by omega
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hk'
  have he : ∀ᶠ n in l, ∀ j ∈ range (k+1),
      (k:ℝ)*‖remainderV f (ordinary f n) (n*j/k)‖ ≤ n :=
    (eventually_all_finset _).mpr fun j hj => hr k hk0 j (Nat.le_of_lt_succ (mem_range.mp hj))
  have hg : ∀ᶠ n in l, max d k ≤ n := (eventually_ge_atTop _).filter_mono hl
  refine (he.and hg).mono ?_
  rintro n ⟨he,hg⟩
  let u := n/d
  have hu : 0 < u := Nat.div_pos (by omega) hd0
  have hm : d*u ≤ n := Nat.mul_div_le n d
  have hn : n < d*(u+1) := Nat.lt_mul_div_succ n hd0
  have ht := (Nat.mul_le_mul_right u hd).trans hm
  have hmass := volume_lower (by omega : 0 < n) ht
  have hbound := mesh_transfer hf hk0 (show k ≤ n by omega) (by omega : u < n)
    (fun j hj => he j (mem_range.mpr (by omega)))
  have hu' : (n:ℝ) ≤ d*((u:ℝ)+1) := by exact_mod_cast hn.le
  have he' : 2*hw u*(5*n/(k:ℝ)) ≤ ε/4 := by
    unfold hw
    field_simp
    linarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hk).le
      (by positivity : 0 ≤ (u:ℝ)+1)]
  apply le_of_mul_le_mul_left _ (show 0 < volumeH u n by linarith)
  linarith [hwin u n hu hm,mul_le_mul_of_nonneg_left hmass hε.le]

/-- Lemma 10.1 in a real normed vector space. Positive fractions at most
one suffice. There is no density or regularity restriction on the chosen filter. -/
theorem isotopy_transfer (hf : ∀ i, ‖f i‖ ≤ 1) (hl : l ≤ atTop)
    (hr : ratioV f l) (hw' : windowsV f b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in l, ‖ordinary f n‖ ≤ b+ε :=
  from_mesh hf hl (ratio_mesh hf hl hr) hw' ε hε

end
end QuarticBelowHalf
end
