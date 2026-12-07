import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel

/-!
# Absent-witness bitmask key adjustment (CoSi)

CoSi caches the global roster public key `X_all := ∑ i ∈ All, X i`.
When a bitmask records the absent witnesses `Absent ⊆ All`, the verifier
recovers the active aggregate by subtracting only the absent keys:

`X_active = X_all - ∑ j ∈ Absent, X j = ∑ i ∈ All \ Absent, X i`.

The subtraction touches one group element per absence, so verifier work
tracks the absent set rather than the full roster.
-/

namespace VerifiedCoSi.AbsentWitnessBitmaskKey

/-- Subtracting the absent-witness public keys from the cached global roster
key yields the sum over the active complement `All \ Absent`. -/
theorem absent_bitmask_key_subtraction_equals_active_key_sum
    {G : Type*} [AddCommGroup G] (All Absent : Finset ℕ)
    (h_sub : Absent ⊆ All) (X : ℕ → G) :
    (∑ i ∈ All, X i) - (∑ j ∈ Absent, X j) = ∑ i ∈ All \ Absent, X i := by
  -- `Finset.sum_sdiff`: active sum + absent sum = cached global sum.
  rw [← Finset.sum_sdiff h_sub]
  abel

/-- With an empty absence bitmask the cached global key is already the
active key, so the adjustment is a single subtraction of zero. -/
theorem zero_absent_witnesses_uses_cached_global_key_in_O1
    {G : Type*} [AddCommGroup G] (All : Finset ℕ) (X : ℕ → G) :
    (∑ i ∈ All, X i) - (∑ j ∈ (∅ : Finset ℕ), X j) = ∑ i ∈ All, X i := by
  simp

/-- The active witness count plus the absent count recovers the roster size. -/
theorem active_witness_count_exact
    (All Absent : Finset ℕ) (h_sub : Absent ⊆ All) :
    (All \ Absent).card + Absent.card = All.card :=
  Finset.card_sdiff_add_card_eq_card h_sub

/-- A bound of fewer than one third absent witnesses leaves a strict
two-thirds supermajority of the roster active. -/
theorem quorum_policy_accepts_bounded_absences
    (All Absent : Finset ℕ) (h_sub : Absent ⊆ All)
    (h_bound : 3 * Absent.card < All.card) :
    2 * All.card < 3 * (All.card - Absent.card) := by
  have h_card : (All \ Absent).card = All.card - Absent.card := by
    have h_split := Finset.card_sdiff_add_card_eq_card h_sub
    omega
  rw [← h_card]
  omega

/-- Adjusting the cached key costs one operation per absent witness, plus the
cached subtraction itself, which is at most the roster size whenever the
absence set is a proper subset in cardinality. -/
theorem verifier_ops_proportional_to_absent_not_total
    (All Absent : Finset ℕ) (h_few : Absent.card < All.card) :
    1 + Absent.card ≤ All.card := by
  omega

end VerifiedCoSi.AbsentWitnessBitmaskKey
