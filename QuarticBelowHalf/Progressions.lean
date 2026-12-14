module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Sequential

/-! # Finite ordinary bounds for equally spaced signs -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

open Filter

variable {x : ℕ → ℝ} {t m : ℕ}

theorem four_sign (hs : signs x) (t : ℕ) : signs (fourAP x t) := by
  intro n
  apply sq_eq_one_iff.mp
  simp only [fourAP,mul_pow,show ∀ i, x i ^2 = 1 from fun i => sq_sign (hs i),one_mul]

/-- Adjacent quartics overlap in exactly the three factors that square away. -/
theorem cancel_four (hs : signs x) (t n : ℕ) :
    fourAP x t n * fourAP x t (n+t) = x n * x (n+4*t) := by
  rw [fourAP,fourAP,show n+t+t=n+2*t by omega,show n+t+2*t=n+3*t by omega,
    show n+t+3*t=n+4*t by omega]
  trans x n * (x (n+t))^2 * (x (n+2*t))^2 * (x (n+3*t))^2 * x (n+4*t)
  · ring
  · rw [sq_sign (hs _),sq_sign (hs _),sq_sign (hs _)]
    ring

theorem range_abs (hs : signs x) (m t : ℕ) :
    |∑ n ∈ range t, x (m+n)| ≤ t := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => abs_signs hs _).trans
  simp

/-- Prefix estimate with the overlapping binary sum taken on m sites.
The endpoint price is only t beyond the length m+t of the prefix. -/
theorem ap_interval (hs : signs x) (m t : ℕ) :
    2*|∑ n ∈ range (m+t), fourAP x t n| ≤
      (m:ℝ) + 2*t + ∑ n ∈ range m, x n*x (n+4*t) := by
  let y := fourAP x t
  have hy : signs y := four_sign hs t
  have he (n) : |y n+y (t+n)| = 1+x n*x (n+4*t) := by
    rw [add_comm t n,← cancel_four hs]
    change |y n+y (n+t)| = 1+y n*y (n+t)
    rcases hy n with h|h <;> rcases hy (n+t) with g|g <;> rw [h,g] <;> norm_num
  have hm := abs_sum_le_sum_abs (fun n => y n + y (t+n)) (range m)
  simp_rw [he] at hm
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at hm
  have ha := sum_range_add y m t
  have hb := sum_range_add y t m
  rw [add_comm t m] at hb
  have hf := range_abs hy m t
  have hg := range_abs hy 0 t
  simp only [zero_add] at hg
  change 2*|∑ n ∈ range (m+t), y n| ≤ _
  rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul,abs_le,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [abs_le] at hm hg hf
  constructor <;> linarith

/-- Proposition 10.6 after parametrising a fixed residue class by x and
writing h=qt. An upper estimate on the binary sum suffices. -/
theorem ap_ordinary (hs : signs x) (t : ℕ)
    (hp : ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
      (∑ n ∈ range m, x n*x (n+4*t)) ≤ δ*m)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |∑ j ∈ range n, fourAP x t j| ≤ (1/2+ε)*n := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hp ε hε)
  obtain ⟨D,hD⟩ := exists_nat_gt ((t:ℝ)/ε)
  refine eventually_atTop.2 ⟨max (M+t) D,fun n hn => ?_⟩
  have ha := ap_interval hs (n-t) t
  have ht : t ≤ n := by omega
  rw [Nat.sub_add_cancel ht,Nat.cast_sub ht] at ha
  have hb := hM (n-t) (by omega)
  rw [Nat.cast_sub ht] at hb
  have hc : (t:ℝ)/ε ≤ n := hD.le.trans (by exact_mod_cast (show D ≤ n by omega))
  linarith [(div_le_iff₀ hε).mp hc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hε.le]

end
end QuarticBelowHalf
end
