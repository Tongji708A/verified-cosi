# Verified CoSi Decentralized Witness Cosigning in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-cosi/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-cosi/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Keeping Authorities 'Honest or Bust' with Decentralized Witness Cosigning* by Ewa Syta, Iulia Tamias, Dylan Visher, David Isaac Wolinsky, Philipp Jovanovic, Linus Gasser, Nicolas Gailly, Ismail Khoffi, and Bryan Ford (37th IEEE Symposium on Security and Privacy — S&P 2016, pp. 526–545), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **CoSi** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Spanning-Tree Collective Schnorr Equation (`SpanningTreeSchnorrAggregate.lean`)**: Proves `∑_{i ∈ Active} (r_i + c * x_i) = (∑_{i ∈ Active} r_i) + c * (∑_{i ∈ Active} x_i)` across arbitrary active witness subsets.
- **Exception-Bitmask Key Subtraction (`AbsentWitnessBitmaskKey.lean`)**: Proves for `Absent ⊆ All` that `(∑_{i ∈ All} X_i) - (∑_{j ∈ Absent} X_j) = ∑_{i ∈ All \ Absent} X_i`, allowing verifiers to cache `X_all` and subtract only offline witnesses!
- **`500×` Witness Signature Compression (`CompactCosigSizeScaling.lean`)**: Proves `64 + N / 8 + 1 < 64 * N` for `N ≥ 2` and concrete `8,192`-witness transparency log savings (`1,088` bytes vs `524,288` bytes!).
- **Rogue-Key & Forged-Bitmask Counterexamples (`CoSiSoundnessExtractor.lean`)**: Proves how omitting proof-of-possession lets an attacker choose `X_rogue = X_victim_claim - X_honest` to sign alone under `X_honest + X_rogue`, and how omitting an absent node from `Z` breaks Schnorr verification.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| CoSi's 4-phase spanning-tree bottom-up aggregation `R_agg = ∑_{i ∈ Active} R_i` and `s_agg = ∑_{i ∈ Active} (r_i + c · x_i)` satisfying `(∑ r_i) + c · (∑ x_i)` | `mul_sum`, `collective_schnorr_response_sum_identity`, `collective_schnorr_verification_equation`, `two_level_spanning_tree_rollup_associative`, `per_node_parent_upload_constant_size`, `single_witness_degenerate_case` | [`SpanningTreeSchnorrAggregate.lean`](VerifiedCoSi/SpanningTreeSchnorrAggregate.lean) |
| CoSi's compact exception bitmask `Z` adjusting precomputed global key `X_all = ∑_{i ∈ W} X_i` via `X_active = X_all - ∑_{j ∈ Absent} X_j` in `O(|Absent|)` verifier ops! | `absent_bitmask_key_subtraction_equals_active_key_sum`, `zero_absent_witnesses_uses_cached_global_key_in_O1`, `active_witness_count_exact`, `quorum_policy_accepts_bounded_absences`, `verifier_ops_proportional_to_absent_not_total` | [`AbsentWitnessBitmaskKey.lean`](VerifiedCoSi/AbsentWitnessBitmaskKey.lean) |
| Constant ~100-byte collective signature + `N`-bit mask vs `N` individual 64-byte Ed25519 signatures (`8,192` witnesses in `< 1.1 KB` instead of `524 KB`!) | `cosi_strictly_smaller_from_two_witnesses`, `concrete_8192_witnesses_compression`, `bitmask_covers_all_N_witness_flags`, `adding_8_witnesses_adds_only_1_byte_vs_512_bytes`, `tree_depth_bounding_latency_rounds` | [`CompactCosigSizeScaling.lean`](VerifiedCoSi/CompactCosigSizeScaling.lean) |
| Plain-key rogue-key cancellation attack (`X_adv := X_target - X_honest` forges a 2-of-2 collective signature alone without PoP!) and uncounted-absent-witness verification failure | `unverified_rogue_public_key_cancels_honest_authority`, `lying_about_absent_bitmask_breaks_verification`, `mid_round_dropout_after_phase2_commit_invalidates_response`, `honest_bitmask_marking_witness2_absent_verifies` | [`CoSiSoundnessExtractor.lean`](VerifiedCoSi/CoSiSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Rogue Public-Key Cancellation Against Unchecked Additive Key Sum `X_all = ∑ X_i` ([`CoSiSoundnessExtractor.lean`](VerifiedCoSi/CoSiSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Because CoSi adds witness public keys linearly (`X_all = ∑_{i ∈ W} X_i`), a malicious registrant choosing `X_adv = g^{x_adv} - X_honest` without a Schnorr Proof-of-Possession (`PoP`) cancels `X_honest` out of `X_honest + X_adv = g^{x_adv}`!
   - **Our Solution**: We formalize both the algebraic rogue-key cancellation attack and why CoSi mandates per-witness PoP registration before inserting `X_i` into the roster.
2. **Offline Witness Dropout Mid-Round Between Phase 2 (Commit) and Phase 4 (Response) ([`AbsentWitnessBitmaskKey.lean`](VerifiedCoSi/AbsentWitnessBitmaskKey.lean))**:
   - **Open Problem During Verification**: If witness `j` contributes `R_j` in Phase 2 (`c = H(R_agg || M)`) and crashes before Phase 4, subtracting `X_j` alone cannot salvage `c` because `R_agg` already hashed `R_j`!
   - **Our Solution**: We prove exact verification requires `Active_commit = Active_response = All \ Absent` (otherwise Phase 2 restarts with updated `Absent`).

## Scope

This repository mechanizes CoSi's spanning-tree Schnorr aggregation, absent-witness bitmask key subtraction, signature compression bounds, and rogue-key / mid-round dropout counterexamples.

## Axiom Audit

[`VerifiedCoSi/Audit/Axioms.lean`](VerifiedCoSi/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedCoSi/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_cosi,
  author       = {Xu, Hao},
  title        = {{Verified CoSi}: A {Lean~4} Formalization of Spanning-Tree Schnorr Commitment-Response Aggregation, Absent-Witness Bitmask Public-Key Adjustment, Sublinear Tree Fanout Load, and Rogue-Key Cancellation Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-cosi}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Keeping Authorities 'Honest or Bust' with Decentralized Witness Cosigning* by Ewa Syta, Iulia Tamias, Dylan Visher, David Isaac Wolinsky, Philipp Jovanovic, Linus Gasser, Nicolas Gailly, Ismail Khoffi, and Bryan Ford (37th IEEE Symposium on Security and Privacy — S&P 2016, pp. 526–545). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
