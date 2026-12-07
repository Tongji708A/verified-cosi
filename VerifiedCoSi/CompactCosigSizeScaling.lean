import Mathlib.Data.Int.Basic

/-!
# Compact CoSi collective signature size

A CoSi collective signature is one 64-byte Ed25519 pair `(c, s)` plus a
bitmask of `⌈N / 8⌉` bytes that records which of the `N` witnesses
participated. Concatenating `N` individual Ed25519 signatures costs
`64 * N` bytes. The bitmask grows by one byte every eight witnesses,
while the naive concatenation grows by 512 bytes over the same step.
-/

namespace VerifiedCoSi.CompactCosigSizeScaling

/-- Byte length of a CoSi collective signature: 64-byte `(c, s)` plus
`⌈N / 8⌉` bitmask bytes. -/
def cosiBytes (N : Nat) : Nat :=
  64 + (N + 7) / 8

/-- Byte length of `N` concatenated individual Ed25519 signatures. -/
def naiveConcatBytes (N : Nat) : Nat :=
  64 * N

/-- From two witnesses onward the collective signature is strictly shorter
than the concatenated individual signatures. -/
theorem cosi_strictly_smaller_from_two_witnesses (N : Nat) (h : 2 ≤ N) :
    cosiBytes N < naiveConcatBytes N := by
  unfold cosiBytes naiveConcatBytes
  omega

/-- At 8192 witnesses the collective signature is 1088 bytes against
524288 bytes of concatenation, and remains shorter even after a 480-fold
blow-up (about 481.8× compression). -/
theorem concrete_8192_witnesses_compression :
    cosiBytes 8192 = 1088 ∧
      naiveConcatBytes 8192 = 524288 ∧
        cosiBytes 8192 * 480 < naiveConcatBytes 8192 := by
  unfold cosiBytes naiveConcatBytes
  decide

/-- The bitmask has enough bits for every witness flag: `⌈N / 8⌉` bytes
hold at least `N` bits. -/
theorem bitmask_covers_all_N_witness_flags (N : Nat) :
    N ≤ 8 * ((N + 7) / 8) := by
  omega

/-- Adding eight witnesses grows the collective signature by one bitmask
byte and the concatenated signatures by 512 bytes. -/
theorem adding_8_witnesses_adds_only_1_byte_vs_512_bytes (N : Nat) :
    cosiBytes (N + 8) - cosiBytes N = 1 ∧
      naiveConcatBytes (N + 8) - naiveConcatBytes N = 512 := by
  unfold cosiBytes naiveConcatBytes
  omega

/-- A tree of branching factor 8 covers 8192 witnesses in five hops.
Two communication rounds per hop bound the latency by ten rounds. -/
theorem tree_depth_bounding_latency_rounds :
    8192 ≤ 8 ^ 5 ∧ 2 * 5 = 10 := by
  decide

end VerifiedCoSi.CompactCosigSizeScaling
