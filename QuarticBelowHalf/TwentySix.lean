module

public import QuarticBelowHalf.BasisData
public import QuarticBelowHalf.Sixteen

/-! # An actual cardinality bound for the five-letter distribution -/
open Finset
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
public section

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Y : Ω → ℕ → ℝ} {p R : ℝ}

variable {a b d t v : ℝ}

theorem one_hit (h : t ≤ v) (b d : ℝ) : 1 ≤ row v b d t := by
  unfold row hit
  split_ifs <;> first | decide | linarith

theorem three_hits (h : t + |d| ≤ v) (b : ℝ) : 3 ≤ row v b d t := by
  have hh := le_abs_self d
  have hl := neg_le_abs d
  unfold row hit
  split_ifs <;> first | decide | linarith

theorem four_hits (h : t ≤ v+2*b+d) (h' : t ≤ v-2*b+d) (h'' : t ≤ v-d) :
    row v b d t = 4 := by
  simp [row,hit,h,h',h'']

theorem five_pairs (h : feasible a b d) (hd : |d| ≤ 2/3)
    (ht : t ≤ 1 - 2*|a|) (hu : t ≤ 2/9) :
    5 ≤ equalPairs a b d t := by
  have hp := le_abs_self a
  have hn := neg_le_abs a
  unfold equalPairs
  by_cases h1 : t ≤ 4*a
  · have hh := h false true true
    have hl := h false false false
    have hm := h false true false
    norm_num [level,spin] at hh hl hm
    rw [four_hits (v:=1+2*a) (by linarith) (by linarith) (by linarith)]
    have := one_hit (show t ≤ 1-2*a by linarith) b d
    omega
  by_cases h2 : t ≤ -4*a
  · have hh := h true true true
    have hl := h true false false
    have hm := h true true false
    norm_num [level,spin] at hh hl hm
    rw [four_hits (v:=1-2*a) (by linarith) (by linarith) (by linarith)]
    have := one_hit (show t ≤ 1+2*a by linarith) b d
    omega
  have hl := three_hits (show t+|d| ≤ 1+2*a by linarith) b
  have hr := three_hits (show t+|d| ≤ 1-2*a by linarith) b
  omega

theorem equal_unfold (a b d t : ℝ) :
    (∑ x : Bool, ∑ l : Bool, ∑ r : Bool, hit t (level a b d true x l r)) =
      equalPairs a b d t := by
  simp only [Fintype.sum_bool,level,spin,equalPairs,row]
  norm_num
  ring_nf

theorem opposite_unfold (h : ∀ x l r, t ≤ level a b d false x l r) :
    (∑ x : Bool, ∑ l : Bool, ∑ r : Bool, hit t (level a b d false x l r)) = 8 := by
  simp [hit,h]

theorem exact_count (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (ht : t ≤ 32*exitFloor) :
    #{w : Five | t/32 ≤ prob5 μ Y w} = 2*(equalPairs a b d t + 8) := by
  let e := Equiv.ofBijective decode decode_bijective
  let f := fun w => if t/32 ≤ prob5 μ Y w then 1 else 0
  have he (u i x l r : Bool) : f (e (u,i,x,l,r)) = hit t (level a b d i x l r) := by
    change (if t/32 ≤ prob5 μ Y (decode (u,i,x,l,r)) then 1 else 0) = _
    rw [hit,← level_eval hμ hs ho hy hq u]
    simp only [div_le_iff₀ (by norm_num : (0:ℝ)<32),mul_comm (32:ℝ)]
  have hh (x l r : Bool) : t ≤ level a b d false x l r := by
    refine le_trans (ht.trans ?_) (lower_level hμ hs ho hy hq h x l r)
    split <;> linarith [improvement.2]
  have hc : #{w : Five | t/32 ≤ prob5 μ Y w} = ∑ w, f w := by simp [f]
  rw [hc,← e.sum_comp f]
  simp only [Fintype.sum_prod_type,he]
  rw [Fintype.sum_bool,Fintype.sum_bool,opposite_unfold hh,equal_unfold,two_mul]

/-- Parametric form of the twenty-six-word bound in any law with the indicated moments. -/
theorem twenty_six (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (ht : t ≤ 1-2*|a|) (hu : t ≤ 32*exitFloor) :
    26 ≤ #{w : Five | t/32 ≤ prob5 μ Y w} := by
  rw [exact_count hμ hs ho hy hq h hu]
  have hm := five_pairs (pos_levels hμ hs ho hy hq) (gap_bound hμ hs ho h hq)
    ht (hu.trans (by norm_num [exitFloor]))
  omega

/-- Theorem 6.3, the exact threshold and the cardinality at that threshold
under the quartic bound and the finite harmonic-law inputs. -/
theorem published_five (hμ : law μ) (hs : ∀ ω, signs (Y ω)) (ho : orthogonal26 μ Y)
    (hy : symmetricFive μ Y) (hq : quartics μ Y a b d) (h : sameFive μ Y)
    (hc : |a| ≤ cutoff) :
    26 ≤ #{w : Five | 4759261/6442450944 ≤ prob5 μ Y w} := by
  rw [show (4759261:ℝ)/6442450944 = (1-2*cutoff)/32 by norm_num [cutoff]]
  exact twenty_six hμ hs ho hy hq h (by linarith) (by norm_num [cutoff,exitFloor])

end
end QuarticBelowHalf
end
