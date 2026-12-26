module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum
/-! # Erdős problem 338: equality of ordinary and restricted orders. -/

@[expose] public section

open Filter
open scoped ENat
namespace Erdos338

def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

noncomputable def basisOrder (A : Set ℕ) : ℕ∞ := ⨅ (h : ℕ) (_ : HasOrder A h), (h : ℕ∞)
noncomputable def restrictedOrder (A : Set ℕ) : ℕ∞ := ⨅ (t : ℕ) (_ : HasRestrictedOrder A t), (t : ℕ∞)

noncomputable def midpointOffsets (A : Set ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x+1)).filter fun r => 0 < r ∧ x-r ∈ A ∧ x+r ∈ A

def PairCriterion (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = n ∧
    (∀ x, (midpointOffsets A x).card < h-1 → S.count x ≤ 1)

def ArithmeticAnswer (A : Set ℕ) : Prop :=
  ∃ h : ℕ, HasOrder A h ∧ (∀ k, HasOrder A k → h ≤ k) ∧ PairCriterion A h

/-- The explicit midpoint-pair criterion answering the equality question. -/
def erdos_338.variants.eq_order.answer : Set ℕ → Prop := ArithmeticAnswer

/-- Exact Formal Conjectures statement, with its answer placeholder filled. -/
theorem erdos_338.variants.eq_order :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) →
      (restrictedOrder A = basisOrder A ↔ erdos_338.variants.eq_order.answer A) :=
  by sorry

end Erdos338
