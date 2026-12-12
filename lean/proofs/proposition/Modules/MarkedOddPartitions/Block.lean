import Mathlib.Data.Nat.Basic

namespace MarkedOddPartitions

/-- One coefficient of the three restricted partitions at an odd part size.
The third coordinate selects one part of three times the odd size. -/
abbrev Codes := ℕ × ℕ × Bool

def codeWeight (c : Codes) : ℕ :=
  c.1 + 2 * c.2.1 + if c.2.2 then 3 else 0

/-- The two coordinates count the rows above and below the marked row. -/
def encodeBlock (a b : ℕ) : Codes :=
  let k := a + 1 + b
  if a ≤ k / 2 then
    (k - 2 * a, a, false)
  else
    let p := a - (k / 2 + 1)
    (k - 3 - 2 * p, p, true)

/-- A code of weight zero records a missing block. -/
def decodeBlock (c : Codes) : Option (ℕ × ℕ) :=
  let k := codeWeight c
  let a := if c.2.2 then k / 2 + 1 + c.2.1 else c.2.1
  if k = 0 then none else some (a, k - 1 - a)

theorem encodeBlock_weight (a b : ℕ) :
    codeWeight (encodeBlock a b) = a + 1 + b := by
  unfold encodeBlock
  dsimp only
  split <;> simp [codeWeight] <;> omega

theorem decodeBlock_encodeBlock (a b : ℕ) :
    decodeBlock (encodeBlock a b) = some (a, b) := by
  unfold decodeBlock
  rw [encodeBlock_weight]
  by_cases ha : a ≤ (a + 1 + b) / 2
  · simp [encodeBlock, ha]
  · have he : (a + 1 + b) / 2 + 1 + (a - ((a + 1 + b) / 2 + 1)) = a := by omega
    simp [encodeBlock, ha, he]

theorem encodeBlock_decodeBlock {c : Codes} {a b : ℕ}
    (h : decodeBlock c = some (a, b)) : encodeBlock a b = c := by
  obtain ⟨x, y, q⟩ := c
  cases q <;> simp [decodeBlock, codeWeight] at h
  · obtain ⟨hn, rfl, rfl⟩ := h
    unfold encodeBlock
    dsimp only
    split
    · congr 2; omega
    · omega
  · obtain ⟨rfl, rfl⟩ := h
    unfold encodeBlock
    dsimp only
    split
    · omega
    · congr 2 <;> omega

theorem decodeBlock_eq_none (c : Codes) :
    decodeBlock c = none ↔ c = (0, 0, false) := by
  obtain ⟨x, y, q⟩ := c
  cases q <;> simp [decodeBlock, codeWeight, Nat.mul_eq_zero]

end MarkedOddPartitions
