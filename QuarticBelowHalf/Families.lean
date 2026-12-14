module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.TwentySix

/-! # The four exceptional families at common difference five -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

variable {a b d t v : ℝ}

/-- The family mass is computed exactly before any small-word argument. -/
theorem family_mass (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (x r : Bool) :
    familyMass μ Y x r = 6 * family a b d x r := by
  have he (u i j : Bool) : prob5 μ Y (decode (u,true,x,i,j)) = level a b d true x i j /32 :=
    (eq_div_iff (by norm_num : (32:ℝ) ≠ 0)).mpr
      (by rw [mul_comm];exact level_eval hμ hs ho hy hq u true x i j)
  rw [familyMass,Fintype.sum_bool]
  simp only [he]
  cases r <;> norm_num [level,spin,family] <;> ring

theorem two_hits (h1 : 3*t ≤ 3*v - d + 2*b) (h2 : 3*t ≤ 3*v - d - 2*b) :
    2 ≤ row v b d t := by
  unfold row hit
  split_ifs <;> first | decide | linarith

theorem six_pairs (h : feasible a b d) (hd : |d| ≤ 2/3) (hu : 32*t ≤ 2/9)
    (hf : ∀ x r, t ≤ family a b d x r) :
    6 ≤ equalPairs a b d (32*t) := by
  have hp := And.intro (hf true true) (hf true false)
  have hn := And.intro (hf false true) (hf false false)
  norm_num [family,spin] at hp hn
  have hpos := two_hits (t:=32*t) (v:=1+2*a) (d:=d) (b:=b) (by linarith) (by linarith)
  have hneg := two_hits (t:=32*t) (v:=1-2*a) (d:=d) (b:=b) (by linarith) (by linarith)
  unfold equalPairs
  by_cases h1 : 32*t ≤ 4*a
  · have hh := h false true true
    have hl := h false false false
    have hm := h false true false
    norm_num [level,spin] at hh hl hm
    rw [four_hits (v:=1+2*a) (by linarith) (by linarith) (by linarith)]
    omega
  by_cases h2 : 32*t ≤ -4*a
  · have hh := h true true true
    have hl := h true false false
    have hm := h true true false
    norm_num [level,spin] at hh hl hm
    rw [four_hits (v:=1-2*a) (by linarith) (by linarith) (by linarith)]
    omega
  have hl := three_hits (show 32*t + |d| ≤ 1+2*a by linarith) b
  have hr := three_hits (show 32*t + |d| ≤ 1-2*a by linarith) b
  omega

/-- Four lower bounds on mean family probabilities yield an actual count of words.
This avoids selecting a small family by contradiction. -/
theorem twenty_eight (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (ht : t ≤ exitFloor) (hf : ∀ x r, t ≤ family a b d x r) :
    28 ≤ #{w : Five | t ≤ prob5 μ Y w} := by
  have he := exact_count hμ hs ho hy hq h (t:=32*t) (by linarith)
  rw [show 32*t/32=t by ring] at he
  rw [he]
  have hl := six_pairs (pos_levels hμ hs ho hy hq) (gap_bound hμ hs ho h hq)
    (by unfold exitFloor at ht;linarith : 32*t ≤ 2/9) hf
  omega

end
end QuarticBelowHalf
end
