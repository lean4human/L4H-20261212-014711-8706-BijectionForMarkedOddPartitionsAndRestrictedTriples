import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Factorization.Basic

namespace MarkedOddPartitions

/-- The least nonzero binary digit gives the exponent of two. -/
def twoExponent (n : ℕ) : ℕ := n.bitIndices.headD 0

def oddPart (n : ℕ) : ℕ := n / 2 ^ twoExponent n

theorem bitIndices_head_of_odd {m : ℕ} (hm : m % 2 = 1) :
    ∃ is, m.bitIndices = 0 :: is := by
  have he : m = 2 * (m / 2) + 1 := by omega
  exact ⟨(m / 2).bitIndices.map (· + 1), by
    conv_lhs => rw [he]
    rw [Nat.bitIndices_two_mul_add_one]⟩

theorem exponent_pow_mul {m : ℕ} (hm : m % 2 = 1) (i : ℕ) :
    twoExponent (2 ^ i * m) = i := by
  obtain ⟨is, his⟩ := bitIndices_head_of_odd hm
  simp [twoExponent, Nat.bitIndices_two_pow_mul, his]

theorem oddPart_pow_mul {m : ℕ} (hm : m % 2 = 1) (i : ℕ) :
    oddPart (2 ^ i * m) = m := by
  rw [oddPart, exponent_pow_mul hm, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]

theorem exists_pow_mul_odd {n : ℕ} (hn : 0 < n) :
    ∃ i m : ℕ, m % 2 = 1 ∧ 2 ^ i * m = n := by
  let m := n / 2 ^ n.factorization 2
  have hnot : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  refine ⟨n.factorization 2, m, ?_, Nat.ordProj_mul_ordCompl_eq_self n 2⟩
  omega

theorem oddPart_spec {n : ℕ} (hn : 0 < n) :
    oddPart n % 2 = 1 ∧ 2 ^ twoExponent n * oddPart n = n := by
  obtain ⟨i, m, hm, rfl⟩ := exists_pow_mul_odd hn
  rw [exponent_pow_mul hm, oddPart_pow_mul hm]
  exact ⟨hm, rfl⟩

def distinctParts (m c : ℕ) : List ℕ :=
  c.bitIndices.map (fun i => 2 ^ i * m)

theorem distinctParts_sum (m c : ℕ) : (distinctParts m c).sum = m * c := by
  rw [distinctParts, List.sum_map_mul_right, Nat.sum_map_two_pow_bitIndices, Nat.mul_comm]

theorem distinctParts_mem {m c x : ℕ} (hm : m % 2 = 1) :
    x ∈ distinctParts m c ↔ 0 < x ∧ oddPart x = m ∧ c.testBit (twoExponent x) = true := by
  simp only [distinctParts, List.mem_map, Nat.mem_bitIndices]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Nat.mul_pos (Nat.two_pow_pos i) (by omega), oddPart_pow_mul hm i,
      by rwa [exponent_pow_mul hm]⟩
  · rintro ⟨hx, hxpart, hbit⟩
    have h := (oddPart_spec hx).2
    rw [hxpart] at h
    exact ⟨twoExponent x, hbit, h⟩

theorem distinctParts_nodup {m c : ℕ} (hm : m % 2 = 1) :
    (distinctParts m c).Nodup := by
  refine Nat.bitIndices_nodup.map ?_
  intro i j hij
  have h := congrArg twoExponent hij
  simpa only [exponent_pow_mul hm] using h

end MarkedOddPartitions
