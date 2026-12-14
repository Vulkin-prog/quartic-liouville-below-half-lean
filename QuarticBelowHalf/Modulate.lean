module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Walsh

/-! # Constant and alternating run exits from the same five-site law -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

variable {u : ℝ} {x : ℕ → ℝ}

theorem sq_sign (h : u = 1 ∨ u = -1) : u^2 = 1 := by
  rcases h with rfl|rfl <;> norm_num

theorem mod_signs (hu : u = 1 ∨ u = -1) (hx : signs x) : signs (modulate u x) := by
  intro i
  have he : modulate u x i ^ 2 = 1 := by
    rw [modulate,mul_pow,← pow_mul,mul_comm i, pow_mul,sq_sign hu,sq_sign (hx i),one_pow,one_mul]
  exact sq_eq_one_iff.mp he

theorem mod_orth (hu : u = 1 ∨ u = -1) (ho : orthogonal26 μ Y) :
    orthogonal26 μ (fun ω => modulate u (Y ω)) := by
  intro i hi j hj
  have he : (fun ω => modulate u (Y ω) i * modulate u (Y ω) j) =
      fun ω => (u^i*u^j)*(Y ω i * Y ω j) := by funext;unfold modulate;ring
  rw [he,av_mul,ho i hi j hj]
  split
  · next h => rw [h,← sq,← pow_mul,mul_comm j, pow_mul,sq_sign hu,one_pow,mul_one]
  · rw [mul_zero]

theorem mod_match (hu : u = 1 ∨ u = -1) (x : ℕ → ℝ) (n k : ℕ) :
    modulate u x (n+k) = modulate u x n ↔ x (n+k) = u^k * x n := by
  have hn : u ≠ 0 := by rcases hu with rfl|rfl <;> norm_num
  have hh : u^k*u^k=1 := by rw [← sq,← pow_mul,mul_comm k,pow_mul,sq_sign hu,one_pow]
  rw [modulate,modulate,pow_add,mul_assoc,mul_right_inj' (pow_ne_zero _ hn)]
  constructor
  · intro h
    rw [← h,← mul_assoc,hh,one_mul]
  · intro h
    rw [h,← mul_assoc,hh,one_mul]

theorem run_four (hu : u = 1 ∨ u = -1) (x : ℕ → ℝ) (n : ℕ) :
    (∀ i < 4, modulate u x (n+i) = modulate u x n) ↔
      x (n+1) = u * x n ∧ x (n+2) = x n ∧ x (n+3) = u * x n := by
  simp only [mod_match hu]
  have h2 := sq_sign hu
  have h3 : u^3=u := by rw [pow_succ,h2,one_mul]
  constructor
  · intro h
    exact ⟨by simpa using h 1 (by decide),by simpa [h2] using h 2 (by decide),
      by simpa [h3] using h 3 (by decide)⟩
  · rintro ⟨h,i,j⟩ k hk
    interval_cases k <;> simp [h,i,j,h2,h3]

theorem run_five (hu : u = 1 ∨ u = -1) (x : ℕ → ℝ) (n : ℕ) :
    (∀ i < 5, modulate u x (n+i) = modulate u x n) ↔
      x (n+1) = u * x n ∧ x (n+2) = x n ∧ x (n+3) = u * x n ∧ x (n+4) = x n := by
  have h4 : u^4=1 := by rw [show 4=2*2 by decide,pow_mul,sq_sign hu,one_pow]
  constructor
  · intro h
    obtain ⟨h1,h2,h3⟩ := (run_four hu x n).mp (fun i hi => h i (by omega))
    exact ⟨h1,h2,h3,by simpa [h4] using (mod_match hu x n 4).mp (h 4 (by decide))⟩
  · rintro ⟨h1,h2,h3,he⟩ i hi
    rcases lt_or_ge i 4 with hl|hl
    · exact (run_four hu x n).mpr ⟨h1,h2,h3⟩ i hl
    have hh : i = 4 := by omega
    rw [hh,mod_match hu,h4,one_mul,he]

theorem same_cyl (h : sameFive μ Y) {n : ℕ} (hn : n ≤ 21) (a b c d e : ℝ) :
    av μ (fun ω => cyl (Y ω) n a b c d e) = mass μ Y a b c d e :=
  h n hn (fun i j k l m => if i=a ∧ j=b ∧ k=c ∧ l=d ∧ m=e then 1 else 0)

theorem mod_five (hu : u = 1 ∨ u = -1) (hx : signs x) (n : ℕ) :
    stay (modulate u x) n 5 =
      cyl x n 1 u 1 u 1 + cyl x n (-1) (-u) (-1) (-u) (-1) := by
  simp only [stay,run_five hu]
  rcases hx n with h|h <;> norm_num [h,cyl]

theorem mod_four (hu : u = 1 ∨ u = -1) (hx : signs x) (n : ℕ) :
    stay (modulate u x) n 4 =
      stay (modulate u x) n 5 +
      (cyl x n 1 u 1 u (-1) + cyl x n (-1) (-u) (-1) (-u) 1) := by
  rw [mod_five hu hx]
  simp only [stay,run_four hu]
  rcases hx n with h|h <;> rcases hx (n+4) with he|he <;> norm_num [h,he,cyl]

/-- At each starting point inside the finite block the four-run mass and exit
probability reduce to two specified five-letter probabilities. -/
theorem mod_data (h : sameFive μ Y) (hy : symmetricFive μ Y) (hs : ∀ ω, signs (Y ω))
    (hu : u = 1 ∨ u = -1) :
    runData μ (fun ω => modulate u (Y ω))
      (2*mass μ Y 1 u 1 u 1 + 2*mass μ Y 1 u 1 u (-1)) (mass μ Y 1 u 1 u (-1)) := by
  have hm := hy 1 u 1 u 1
  have he := hy 1 u 1 u (-1)
  rw [neg_neg] at he
  constructor
  · intro n hn
    simp_rw [fun ω => mod_four hu (hs ω) n,fun ω => mod_five hu (hs ω) n]
    rw [av_add,av_add,av_add]
    simp only [same_cyl h hn]
    linarith
  · intro n hn
    simp_rw [fun ω => mod_four hu (hs ω) n,add_sub_cancel_left]
    rw [av_add,same_cyl h hn,same_cyl h hn]
    linarith

end
end QuarticBelowHalf
end
