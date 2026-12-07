import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CoSi soundness extractor: rogue-key cancellation and bitmask mismatch

CoSi aggregates Schnorr responses over a roster public key. Two failure modes
are extracted here.

* **Rogue key.** Without a proof of possession, an attacker can register
  `X_rogue := g * x_adv - X_hon`. The roster sum collapses to a key the
  attacker alone can sign, so a 2-of-2 collective signature is forged with
  no contribution from the honest authority.
* **Bitmask mismatch.** A response computed for the participants who actually
  answered verifies only against the public key of that same set. Claiming
  an empty absence mask, or dropping a witness after the Phase-2 commitment
  has already summed its nonce, makes the check fail. Marking the missing
  witness absent restores the equation.
-/

namespace VerifiedCoSi.CoSiSoundnessExtractor

/-- Registering `X_rogue := g * x_adv - X_hon` without proof of possession
cancels the honest authority. The attacker alone, via
`s_adv := r_adv + c * x_adv`, satisfies the aggregate verification equation
for the two-key roster. -/
theorem unverified_rogue_public_key_cancels_honest_authority
    {R : Type*} [CommRing R] (g X_hon r_adv c x_adv : R) :
    let X_rogue := g * x_adv - X_hon
    let s_adv := r_adv + c * x_adv
    X_hon + X_rogue = g * x_adv ∧
      g * s_adv = (g * r_adv) + c * (X_hon + X_rogue) := by
  constructor <;> ring

/-- Witness 2 was absent from the response `s_agg = r1 + c * x1`
(`R_agg = g * r1`, `X1 = g * x1`, `X2 = g * x2`). Claiming `Absent = ∅`,
so the verifier uses `X_claimed = X1 + X2`, fails when `c ≠ 0`, `g ≠ 0`,
and `X2 ≠ 0`. -/
theorem lying_about_absent_bitmask_breaks_verification
    (g r1 c x1 x2 X2 : ℤ)
    (hc : c ≠ 0) (hg : g ≠ 0) (hX2 : X2 ≠ 0) (hX2eq : X2 = g * x2) :
    g * (r1 + c * x1) ≠ (g * r1) + c * (g * x1 + X2) := by
  intro h
  have hx2 : x2 ≠ 0 := by
    intro hx2
    exact hX2 (by rw [hX2eq, hx2, mul_zero])
  have _ : g * x2 ≠ 0 := mul_ne_zero hg hx2
  have : c * X2 = 0 := by linarith
  exact (mul_eq_zero.mp this).elim hc hX2

/-- Phase 2 committed `R_agg = R1 + R2` with `R2 ≠ 0`, but Phase 4 delivered
only `s1`, which opens the partial commitment `g * s1 = R1 + c * X1`.
The aggregate check against the committed nonce sum fails. -/
theorem mid_round_dropout_after_phase2_commit_invalidates_response
    (g s1 R1 R2 c X1 : ℤ)
    (hR2 : R2 ≠ 0) (hpartial : g * s1 = R1 + c * X1) :
    g * s1 ≠ (R1 + R2) + c * X1 := by
  omega

/-- Marking witness 2 absent subtracts `X2` from the cached roster key, and
the response of witness 1 alone verifies. -/
theorem honest_bitmask_marking_witness2_absent_verifies
    (g r1 c x1 X2 : ℤ) :
    (g * (r1 + c * x1) : ℤ) = (g * r1) + c * ((g * x1 + X2) - X2) := by
  ring

end VerifiedCoSi.CoSiSoundnessExtractor
