import FormalConjectures.ErdosProblems.«338»
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
open Filter
open scoped ENat
namespace Euclid338

def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m

def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m

noncomputable def basisOrder (A : Set ℕ) : ℕ∞ := ⨅ (h : ℕ) (_ : HasOrder A h), (h : ℕ∞)
noncomputable def restrictedOrder (A : Set ℕ) : ℕ∞ := ⨅ (t : ℕ) (_ : HasRestrictedOrder A t), (t : ℕ∞)

def Flexible (A : Set ℕ) (h x : ℕ) : Prop :=
  ∀ R : Multiset ℕ, R.card + 2 ≤ h →
    ∃ u v : ℕ, u ∈ A ∧ v ∈ A ∧ u < x ∧ x < v ∧ u + v = x + x ∧ u ∉ R ∧ v ∉ R

def Good (A : Set ℕ) (h : ℕ) (S : Multiset ℕ) : Prop :=
  ∀ x, ¬ Flexible A h x → S.count x ≤ 1

def energy (S : Multiset ℕ) : ℕ := (S.map fun x => x*x).sum

theorem energy_bound (S : Multiset ℕ) : energy S ≤ S.sum * S.sum := by
  induction S using Multiset.induction_on with
  | empty => simp [energy]
  | cons a s ih =>
      simp only [energy, Multiset.map_cons, Multiset.sum_cons] at *
      nlinarith [Nat.zero_le (a * s.sum)]

theorem repeat_decompose (S : Multiset ℕ) (x : ℕ) (hx : 1 < S.count x) :
    ∃ R : Multiset ℕ, S = x ::ₘ x ::ₘ R := by
  have hx1 : x ∈ S := Multiset.count_pos.mp (by omega)
  have hx2 : x ∈ S.erase x := Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
  exact ⟨(S.erase x).erase x, by rw [Multiset.cons_erase hx2, Multiset.cons_erase hx1]⟩

theorem repair (A : Set ℕ) (h n : ℕ) (S : Multiset ℕ)
    (hs : ∀ x ∈ S, x ∈ A) (hc : S.card ≤ h) (hn : S.sum = n) (hg : Good A h S) :
    ∃ T : Multiset ℕ, T.Nodup ∧ (∀ x ∈ T, x ∈ A) ∧ T.card ≤ h ∧ T.sum = n := by
  classical
  generalize he : n*n - energy S = e
  induction e using Nat.strong_induction_on generalizing S with
  | ind e ih =>
    by_cases hd : S.Nodup
    · exact ⟨S, hd, hs, hc, hn⟩
    have hx : ∃ x, 1 < S.count x := by
      by_contra H
      push Not at H
      exact hd (Multiset.nodup_iff_count_le_one.mpr H)
    obtain ⟨x,hx⟩ := hx
    have hf : Flexible A h x := by
      by_contra hh
      have := hg x hh
      omega
    obtain ⟨R, rfl⟩ := repeat_decompose S x hx
    have hr : R.card + 2 ≤ h := by simpa [Multiset.card_cons, Nat.add_assoc] using hc
    obtain ⟨u,v,hu,hv,hux,hxv,hsum,hur,hvr⟩ := hf R hr
    let T : Multiset ℕ := u ::ₘ v ::ₘ R
    have hTmem : ∀ y ∈ T, y ∈ A := by
      intro y hy
      simp only [T, Multiset.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact hu
      · exact hv
      · exact hs y (by simp [hy])
    have hTcard : T.card ≤ h := by simpa [T, Multiset.card_cons, Nat.add_assoc] using hc
    have hTsum : T.sum = n := by simp only [T, Multiset.sum_cons] at hn ⊢; omega
    have hTgood : Good A h T := by
      intro y hy
      have hR : R.count y ≤ 1 := by
        have hh := hg y hy
        simp only [Multiset.count_cons] at hh
        split_ifs at hh <;> omega
      have huv : u ≠ v := by omega
      by_cases hyu : y = u
      · subst y
        have hz : R.count u = 0 := Multiset.count_eq_zero_of_notMem hur
        simp [T, Multiset.count_cons_of_ne huv, hz]
      by_cases hyv : y = v
      · subst y
        have hz : R.count v = 0 := Multiset.count_eq_zero_of_notMem hvr
        simp [T, Multiset.count_cons_of_ne huv.symm, hz]
      simpa [T, Multiset.count_cons_of_ne hyu, Multiset.count_cons_of_ne hyv] using hR
    have hinc : energy (x ::ₘ x ::ₘ R) < energy T := by
      simp only [energy, T, Multiset.map_cons, Multiset.sum_cons]
      have hgap : (v:ℤ) - x = x - u := by omega
      have hpos : 0 < (x:ℤ) - u := by omega
      have hp : 0 < ((x:ℤ) - u)^2 := by positivity
      have H : (x:ℤ)*x + x*x < (u:ℤ)*u + (v:ℤ)*v := by nlinarith
      exact_mod_cast (show (x:ℤ)*x + (x*x + ((Multiset.map (fun a : ℕ => a*a) R).sum : ℕ)) < (u:ℤ)*u + (v*v + ((Multiset.map (fun a : ℕ => a*a) R).sum : ℕ)) by linarith)
    have hb := energy_bound T
    rw [hTsum] at hb
    have hl : n*n - energy T < e := by omega
    exact ih (n*n-energy T) hl T hTmem hTcard hTsum hTgood rfl

def Criterion (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = n ∧ Good A h S

theorem restricted_iff_criterion (A : Set ℕ) (h : ℕ) :
    HasRestrictedOrder A h ↔ Criterion A h := by
  classical
  constructor
  · intro H
    filter_upwards [H] with n hn
    obtain ⟨S,hm,hc,hs⟩ := hn
    refine ⟨S.val, ?_, ?_, ?_, ?_⟩
    · simpa using hm
    · simpa using hc
    · simpa using hs
    · intro x _
      exact Multiset.nodup_iff_count_le_one.mp S.nodup x
  · intro H
    filter_upwards [H] with n hn
    obtain ⟨S,hs,hc,hn,hg⟩ := hn
    obtain ⟨T,hT,hm,hcard,hsum⟩ := repair A h n S hs hc hn hg
    exact ⟨⟨T,hT⟩, hm,hcard,by simpa using hsum⟩

theorem restricted_to_ordinary (A : Set ℕ) (h : ℕ) :
    HasRestrictedOrder A h → HasOrder A h := by
  intro H
  filter_upwards [H] with n hn
  obtain ⟨S,hm,hc,hs⟩ := hn
  exact ⟨S.val,hm,hc,by simpa using hs⟩

theorem order_at_min (P : ℕ → Prop) (h : ℕ) (hp : P h) (hm : ∀ k, P k → h ≤ k) :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = h := by
  apply le_antisymm
  · exact iInf_le_of_le h (iInf_le_of_le hp le_rfl)
  · exact le_iInf fun k => le_iInf fun hk => by exact_mod_cast hm k hk

theorem equality_iff (A : Set ℕ) (h : ℕ) (hA : HasOrder A h) (hmin : ∀ k, HasOrder A k → h ≤ k) :
    restrictedOrder A = basisOrder A ↔ Criterion A h := by
  classical
  have hb : basisOrder A = h := order_at_min (HasOrder A) h hA hmin
  rw [hb, ← restricted_iff_criterion]
  constructor
  · intro he
    by_contra hn
    have hlt : ((h+1:ℕ):ℕ∞) ≤ restrictedOrder A := by
      unfold restrictedOrder
      apply le_iInf
      intro k
      apply le_iInf
      intro hk
      have hle := hmin k (restricted_to_ordinary A k hk)
      have hne : k ≠ h := by intro hh; subst k; exact hn hk
      exact_mod_cast (show h+1 ≤ k by omega)
    rw [he] at hlt
    exact (not_le_of_gt (show (h:ℕ∞) < ((h+1:ℕ):ℕ∞) by exact_mod_cast Nat.lt_succ_self h)) hlt
  · intro H
    exact order_at_min (HasRestrictedOrder A) h H fun k hk => hmin k (restricted_to_ordinary A k hk)

def Answer (A : Set ℕ) : Prop :=
  ∃ h : ℕ, HasOrder A h ∧ (∀ k, HasOrder A k → h ≤ k) ∧ Criterion A h

theorem eq_order (A : Set ℕ) (hA : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔ Answer A := by
  classical
  let h := Nat.find hA
  have hh : HasOrder A h := Nat.find_spec hA
  have hm : ∀ k, HasOrder A k → h ≤ k := fun k hk => Nat.find_min' hA hk
  constructor
  · intro he
    exact ⟨h, hh, hm, (equality_iff A h hh hm).mp he⟩
  · rintro ⟨k,hk,hmin,hc⟩
    exact (equality_iff A k hk hmin).mpr hc

#print axioms repair
#print axioms restricted_iff_criterion
#print axioms equality_iff
#print axioms eq_order

noncomputable def midpointOffsets (A : Set ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x+1)).filter fun r => 0 < r ∧ x-r ∈ A ∧ x+r ∈ A

theorem flexible_iff_many_pairs (A : Set ℕ) (h x : ℕ) (hh : 2 ≤ h) :
    Flexible A h x ↔ h - 1 ≤ (midpointOffsets A x).card := by
  classical
  have facts : ∀ r ∈ midpointOffsets A x, r ≤ x ∧ 0 < r ∧ x-r ∈ A ∧ x+r ∈ A := by
    intro r hr
    simp only [midpointOffsets, Finset.mem_filter,Finset.mem_range] at hr
    exact ⟨by omega, hr.2⟩
  constructor
  · intro hf
    by_contra H
    have hsmall : (midpointOffsets A x).card + 2 ≤ h := by omega
    let R := ((midpointOffsets A x).image fun r => x-r).val
    have hr : R.card + 2 ≤ h := by
      have hi : ((midpointOffsets A x).image fun r => x-r).card ≤ (midpointOffsets A x).card := Finset.card_image_le
      change ((midpointOffsets A x).image fun r => x-r).card + 2 ≤ h
      omega
    obtain ⟨u,v,hu,hv,hux,hxv,hsum,hur,hvr⟩ := hf R hr
    let r := x-u
    have hrx : r ∈ midpointOffsets A x := by
      simp only [midpointOffsets,Finset.mem_filter,Finset.mem_range]
      have he1 : x-r=u := by dsimp [r]; omega
      have he2 : x+r=v := by dsimp [r]; omega
      refine ⟨by dsimp [r]; omega, by dsimp [r]; omega, ?_, ?_⟩
      · rwa [he1]
      · rwa [he2]
    apply hur
    change u ∈ ((midpointOffsets A x).image fun r => x-r).val
    exact Finset.mem_val.mpr (Finset.mem_image.mpr ⟨r,hrx,by dsimp [r]; omega⟩)
  · intro hf R hc
    by_contra H
    push Not at H
    have hit : ∀ r ∈ midpointOffsets A x, x-r ∈ R ∨ x+r ∈ R := by
      intro r hr
      obtain ⟨hle,hpos,hu,hv⟩ := facts r hr
      by_contra hh
      push Not at hh
      exact hh.2 (H (x-r) (x+r) hu hv (by omega) (by omega) (by omega) hh.1)
    let f : ℕ → ℕ := fun r => if x-r ∈ R then x-r else x+r
    have hm : ∀ r ∈ midpointOffsets A x, f r ∈ R.toFinset := by
      intro r hr
      rw [Multiset.mem_toFinset]
      unfold f
      split_ifs with H
      · exact H
      · exact (hit r hr).resolve_left H
    have hinj : Set.InjOn f ↑(midpointOffsets A x) := by
      intro a ha b hb hab
      obtain ⟨ha1,ha2,_,_⟩ := facts a ha
      obtain ⟨hb1,hb2,_,_⟩ := facts b hb
      unfold f at hab
      split_ifs at hab <;> omega
    have hle : (midpointOffsets A x).card ≤ R.toFinset.card :=
      Finset.card_le_card_of_injOn f hm hinj
    have hle2 : R.toFinset.card ≤ R.card := Multiset.toFinset_card_le R
    omega

def PairCriterion (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = n ∧
    (∀ x, (midpointOffsets A x).card < h-1 → S.count x ≤ 1)

theorem pairCriterion_iff (A : Set ℕ) (h : ℕ) :
    PairCriterion A h ↔ Criterion A h := by
  classical
  by_cases hh : 2 ≤ h
  · constructor <;> intro H <;> filter_upwards [H] with n Hn <;>
      obtain ⟨S,hm,hc,hs,hg⟩ := Hn <;> refine ⟨S,hm,hc,hs,?_⟩
    · intro x hx
      apply hg x
      by_contra H
      exact hx ((flexible_iff_many_pairs A h x hh).mpr (by omega))
    · intro x hx
      exact hg x (fun hf => (not_le_of_gt hx) ((flexible_iff_many_pairs A h x hh).mp hf))
  · have hb : ∀ S : Multiset ℕ, S.card ≤ h → ∀ x, S.count x ≤ 1 := by
      intro S hs x
      have := Multiset.count_le_card x S
      omega
    constructor <;> intro H <;> filter_upwards [H] with n Hn <;>
      obtain ⟨S,hm,hc,hs,_⟩ := Hn <;> exact ⟨S,hm,hc,hs,fun x _ => hb S hc x⟩

def ArithmeticAnswer (A : Set ℕ) : Prop :=
  ∃ h : ℕ, HasOrder A h ∧ (∀ k, HasOrder A k → h ≤ k) ∧ PairCriterion A h

theorem exact_equality_answer (A : Set ℕ) (hA : ∃ h, HasOrder A h) :
    restrictedOrder A = basisOrder A ↔ ArithmeticAnswer A := by
  rw [eq_order A hA]
  constructor
  · rintro ⟨h,hh,hm,hc⟩
    exact ⟨h,hh,hm,(pairCriterion_iff A h).mpr hc⟩
  · rintro ⟨h,hh,hm,hc⟩
    exact ⟨h,hh,hm,(pairCriterion_iff A h).mp hc⟩

#print axioms flexible_iff_many_pairs
#print axioms pairCriterion_iff
#print axioms exact_equality_answer

end Euclid338

namespace Erdos338
-- New explicit condition; upstream answer is an unfilled placeholder.
def euclidEqualityAnswer : Set ℕ → Prop := Euclid338.ArithmeticAnswer

theorem euclid_hasOrder_defeq : HasOrder = Euclid338.HasOrder := rfl
theorem euclid_hasRestrictedOrder_defeq : HasRestrictedOrder = Euclid338.HasRestrictedOrder := rfl
theorem euclid_basisOrder_defeq : basisOrder = Euclid338.basisOrder := rfl
theorem euclid_restrictedOrder_defeq : restrictedOrder = Euclid338.restrictedOrder := rfl

theorem euclid_eq_order :
    ∀ A : Set ℕ, (∃ h, HasOrder A h) →
      (restrictedOrder A = basisOrder A ↔ euclidEqualityAnswer A) :=
  Euclid338.exact_equality_answer

#print axioms euclid_hasOrder_defeq
#print axioms euclid_hasRestrictedOrder_defeq
#print axioms euclid_basisOrder_defeq
#print axioms euclid_restrictedOrder_defeq
#print axioms euclid_eq_order
end Erdos338
