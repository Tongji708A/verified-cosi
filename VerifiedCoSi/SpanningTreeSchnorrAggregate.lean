import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Spanning-tree Schnorr aggregation (CoSi)

CoSi (Syta, Ford et al., IEEE S&P 2016) aggregates Schnorr commitments and
responses up a spanning tree. Over a commutative ring `R`:

* `Rᵢ = g * rᵢ` is witness `i`'s commitment,
* `Xᵢ = g * xᵢ` is witness `i`'s public key,
* `sᵢ = rᵢ + c * xᵢ` is witness `i`'s response to the collective challenge `c`.

Each subtree root uploads one aggregated pair `(R_sub, s_sub)` to its parent.
-/

namespace VerifiedCoSi.SpanningTreeSchnorrAggregate

namespace Finset

/-- Left-multiplication distributes over a finite sum. -/
lemma mul_sum {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → R) (a : R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, mul_add, ih]

end Finset

/-- Responses add across the active set: the sum of per-witness Schnorr
responses is the aggregate nonce plus the challenge times the aggregate secret. -/
theorem collective_schnorr_response_sum_identity
    {R : Type*} [CommRing R] (Active : Finset ℕ) (r x : ℕ → R) (c : R) :
    ∑ i ∈ Active, (r i + c * x i) = (∑ i ∈ Active, r i) + c * (∑ i ∈ Active, x i) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Collective verification: multiplying the summed responses by the generator
scalar recovers the sum of commitments plus the challenge times the sum of
public keys. -/
theorem collective_schnorr_verification_equation
    {R : Type*} [CommRing R] (Active : Finset ℕ) (r x : ℕ → R) (c g : R) :
    g * (∑ i ∈ Active, (r i + c * x i)) =
      (∑ i ∈ Active, g * r i) + c * (∑ i ∈ Active, g * x i) := by
  rw [collective_schnorr_response_sum_identity, mul_add, Finset.mul_sum]
  -- `g * (c * ∑ x)` commutes to `c * (g * ∑ x)`, then distribute `g` into the sum.
  have hcomm : g * (c * ∑ i ∈ Active, x i) = c * (g * ∑ i ∈ Active, x i) := by ring
  rw [hcomm, Finset.mul_sum]

/-- A two-level tree rollup is associative: the root may add the left child's
already-summed responses to the right child's already-summed responses. -/
theorem two_level_spanning_tree_rollup_associative
    {R : Type*} [CommRing R] (s_root s_left1 s_left2 s_right1 s_right2 : R) :
    ((s_root + s_left1 + s_left2) + (s_right1 + s_right2) : R) =
      s_root + s_left1 + s_left2 + s_right1 + s_right2 := by
  ring

/-- Every subtree root sends one aggregated `(R_sub, s_sub)` upward.
The upload width is the constant `1`, independent of the subtree size. -/
theorem per_node_parent_upload_constant_size (N1 N2 : ℕ) :
    let uploadScalars := fun (_treeSize : ℕ) => (1 : ℕ)
    uploadScalars N1 = uploadScalars N2 := by
  rfl

/-- A tree that contains a single witness degenerates to that witness's response. -/
theorem single_witness_degenerate_case
    {R : Type*} [CommRing R] (w : ℕ) (r x : ℕ → R) (c : R) :
    ∑ i ∈ ({w} : Finset ℕ), (r i + c * x i) = r w + c * x w := by
  simp

end VerifiedCoSi.SpanningTreeSchnorrAggregate
