module

public import QuarticBelowHalf.BasisData

/-! # An integer certificate for the 26-site run inequality -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

theorem tot_eq (w : ℕ → ℕ) (n : ℕ) : tot w n = ∑ i ∈ range n, w i := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

theorem weight_mass : tot wt 13 = 5000 := by decide +kernel

theorem weight_cost : 2 * tot (fun i => (wt i)^2) 13 = 4637040 := by decide +kernel

set_option maxHeartbeats 800000 in
theorem cell_cost : tot (fun i => tot (fun j => cell i j * cost i j) 13) 13 = 1028676360 := by
  decide +kernel

theorem tot_step (w : ℕ → ℕ) (n : ℕ) : tot w (n+1) = tot w n + w n := rfl

theorem tot_mono (w : ℕ → ℕ) : Monotone (tot w) :=
  monotone_nat_of_le_succ (fun i => by rw [tot_step];omega)

theorem convex_nat (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) :
    (b+c-5000)^2 + (a+d-5000)^2 ≤ (b+d-5000)^2 + (a+c-5000)^2 := by
  let u := b+d-5000
  let r := a+c-5000
  let p := b+c-5000
  let t := a+d-5000
  have h := Nat.mul_le_mul (show t-r ≤ u-p by omega) (show t+r ≤ u+p by omega)
  have he (x y : ℕ) (h : y ≤ x) : (x-y)*(x+y)+y^2=x^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    ring
  change p^2+t^2 ≤ u^2+r^2
  rw [← he t r (by omega),← he u p (by omega)]
  omega

theorem cell_exact (i j : ℕ) :
    (cell i j:ℝ) = ((potential (i+1) (j+1):ℝ) - potential i (j+1)) -
      (potential (i+1) j - (potential i j:ℝ)) := by
  have hl : potential (i+1) j + potential i (j+1) ≤ potential (i+1) (j+1) + potential i j := by
    unfold potential
    rw [← mul_add,← mul_add]
    exact Nat.mul_le_mul_left _ (convex_nat _ _ _ _ (tot_mono wt (Nat.le_succ i))
      (tot_mono wt (Nat.le_succ j)))
  rw [cell,Nat.cast_sub hl,Nat.cast_add,Nat.cast_add]
  ring

theorem edge_zero {i : ℕ} (h : i ≤ 13) : potential i 0 = 0 ∧ potential 0 i = 0 := by
  have hh := tot_mono wt h
  rw [weight_mass] at hh
  simp [potential,show tot wt 0 = 0 from rfl,Nat.sub_eq_zero_of_le hh]

theorem cell_sum {i j : ℕ} (hi : i ≤ 13) (hj : j ≤ 13) :
    ∑ a ∈ range i, ∑ b ∈ range j, (cell a b:ℝ) = potential i j := by
  simp only [cell_exact]
  have hh (a : ℕ) :
      ∑ b ∈ range j, (((potential (a+1) (b+1):ℝ) - potential a (b+1)) -
      (potential (a+1) b - (potential a b:ℝ))) =
      ((potential (a+1) j:ℝ) - potential a j) - ((potential (a+1) 0:ℝ) - potential a 0) :=
    sum_range_sub (fun k => (potential (a+1) k:ℝ) - potential a k) j
  simp_rw [hh]
  rw [sum_sub_distrib,sum_range_sub (fun k => (potential k j:ℝ)),
    sum_range_sub (fun k => (potential k 0:ℝ))]
  simp only [(edge_zero hj).2,(edge_zero hi).1,(edge_zero (Nat.zero_le 13)).1,Nat.cast_zero,sub_zero]

theorem cell_mass :
    ∑ i ∈ range 13, ∑ j ∈ range 13, (cell i j:ℝ) = 100000000 := by
  rw [cell_sum le_rfl le_rfl]
  norm_num [potential,weight_mass]

theorem cell_budget :
    ∑ i ∈ range 13, ∑ j ∈ range 13, (cell i j:ℝ)*cost i j = 1028676360 := by
  have h := cell_cost
  simp only [tot_eq] at h
  exact_mod_cast h


end
end QuarticBelowHalf
end
