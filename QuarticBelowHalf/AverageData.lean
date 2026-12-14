module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Quartic correlations, sign words and transfer to ordinary prefixes

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
-/

open Finset Filter
open scoped Classical
noncomputable section
namespace QuarticBelowHalf
@[expose] public section

/-- Zero-based indexing. Index i carries the paper's term a(i+1). -/
def prefixV {V : Type} [NormedAddCommGroup V] (f : ℕ → V) (n : ℕ) :=
  ∑ i ∈ range n, f i

/-- Prefix average. Only positive endpoints are used. -/
def ordinary {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℕ → V) (n : ℕ) :=
  (n:ℝ)⁻¹ • prefixV f n

/-- Harmonic weight at zero-based index i. -/
def hw (i : ℕ) := ((i:ℝ)+1)⁻¹

/-- Unnormalised harmonic sum over the paper's window (u,n]. -/
def weightedV {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → V) (u n : ℕ) := ∑ i ∈ Ico u n, hw i • f i

/-- The window's harmonic mass. -/
def volumeH (u n : ℕ) := ∑ i ∈ Ico u n, hw i

/-- Total error of subtracting a fixed mean. -/
def remainderV {V : Type} [NormedAddCommGroup V] (f : ℕ → V) (a : V) (n : ℕ) :=
  prefixV (fun i => f i - a) n

/-- The window assumption in tail form. d is a fixed integer ratio chosen
after ε, independent of both endpoints. -/
def windowsV {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → V) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 2 ≤ d ∧
    ∀ u n : ℕ, 0 < u → d*u ≤ n → ‖weightedV f u n‖ ≤ (b+ε)*volumeH u n

/-- Only one accuracy per mesh is needed. The endpoint n may follow any
filter l tending to infinity. -/
def meshV {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → V) (l : Filter ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ j ≤ k, ∀ᶠ (n : ℕ) in l,
    (k:ℝ)*‖remainderV f (ordinary f n) (n*j/k)‖ ≤ n

/-- Isotopy on the fractions j/k of the endpoint, retaining the actual
denominator n*j/k before integer rounding in the numerator. -/
def ratioV {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → V) (l : Filter ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ j : ℕ, 0 < j → j ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in l,
    ‖((n:ℝ)*j/k)⁻¹ • prefixV f (n*j/k) - ordinary f n‖ ≤ ε

/-- Sequential ε-form of the harmonic limsup hypothesis, restricted to
integer endpoints and expressed through the normalised vector averages. -/
def logWindows {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℕ → V) (b : ℝ) : Prop :=
  ∀ u v : ℕ → ℕ, (∀ i, 0 < u i ∧ u i < v i) →
    Tendsto (fun i => Real.log ((v i:ℝ) / u i)) atTop atTop →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ‖(volumeH (u i) (v i))⁻¹ • weightedV f (u i) (v i)‖ ≤ b+ε

/-- Four equally spaced signs in a sequence indexed from zero. -/
def fourAP (x : ℕ → ℝ) (t n : ℕ) := x n * x (n+t) * x (n+2*t) * x (n+3*t)

end
end QuarticBelowHalf
end
