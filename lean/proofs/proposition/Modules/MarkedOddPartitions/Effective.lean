import MarkedOddPartitions.Maps
import Mathlib.Computability.Partrec

namespace MarkedOddPartitions

open Primrec

private theorem prPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem prSum : Primrec (List.sum : List ℕ → ℕ) := by
  exact list_foldr Primrec.id (const 0) (nat_add.comp₂ (fst.comp₂ .right) (snd.comp₂ .right))

private theorem prBitIndices : Primrec Nat.bitIndices := by
  have bitRel : PrimrecRel (fun i n : ℕ => n.testBit i = true) := by
    refine (Primrec.eq.comp (nat_mod.comp
      (nat_div.comp snd (prPow.comp (const 2) fst)) (const 2)) (const 1)).primrecRel.of_eq ?_
    intro i n
    simp [Nat.testBit_eq_decide_div_mod_eq]
  have pr : Primrec (fun n : ℕ => (List.range (n + 1)).filter (fun i => n.testBit i)) :=
    bitRel.listFilter.comp (list_range.comp Primrec.succ) Primrec.id
  apply pr.of_eq
  intro n
  have hsort : ((List.range (n + 1)).filter (fun i => n.testBit i)).Pairwise (· < ·) :=
    List.pairwise_lt_range.sublist List.filter_sublist
  have hp := (List.perm_ext_iff_of_nodup hsort.nodup Nat.bitIndices_nodup).mpr (fun i => by
    simp only [List.mem_filter, List.mem_range, Nat.mem_bitIndices]
    constructor
    · exact And.right
    · intro h
      have hle := Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr h)
      exact ⟨Nat.lt_succ_of_le (i.lt_two_pow_self.le.trans hle), h⟩)
  exact hp.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm)
    (hsort.imp Nat.le_of_lt) (Nat.bitIndices_sorted.pairwise.imp Nat.le_of_lt)

private theorem prOddPart : Primrec oddPart := by
  refine (nat_div.comp Primrec.id
    (prPow.comp (const 2) (option_getD.comp (list_head?.comp prBitIndices) (const 0)))).of_eq ?_
  intro n
  simp [oddPart, twoExponent]

private theorem prCode : Primrec code := by
  let above : Block → ℕ := fun b => b.2.1
  let below : Block → ℕ := fun b => b.2.2
  have ha : Primrec above := fst.comp snd
  have hb : Primrec below := snd.comp snd
  let k : Block → ℕ := fun b => above b + 1 + below b
  have hk : Primrec k := nat_add.comp (Primrec.succ.comp ha) hb
  let half : Block → ℕ := fun b => k b / 2
  have hh : Primrec half := nat_div.comp hk (const 2)
  let p : Block → ℕ := fun b => above b - (half b + 1)
  have hp : Primrec p := nat_sub.comp ha (Primrec.succ.comp hh)
  unfold code encodeBlock
  exact Primrec.ite (nat_le.comp ha hh)
    ((nat_sub.comp hk (nat_mul.comp (const 2) ha)).pair (ha.pair (const false)))
    ((nat_sub.comp (nat_sub.comp hk (const 3)) (nat_mul.comp (const 2) hp)).pair
      (hp.pair (const true)))

private theorem prDecode : Primrec decodeBlock := by
  let copies : Codes → ℕ := fun c => c.2.1
  let flag : Codes → Bool := fun c => c.2.2
  have hp : Primrec copies := fst.comp snd
  have hq : Primrec flag := snd.comp snd
  have hk : Primrec codeWeight := nat_add.comp
    (nat_add.comp fst (nat_mul.comp (const 2) hp))
    (Primrec.ite (Primrec.eq.comp hq (const true)) (const 3) (const 0))
  let a : Codes → ℕ := fun c =>
    if flag c then codeWeight c / 2 + 1 + copies c else copies c
  have ha : Primrec a := Primrec.ite (Primrec.eq.comp hq (const true))
    (nat_add.comp (Primrec.succ.comp (nat_div.comp hk (const 2))) hp) hp
  unfold decodeBlock
  exact Primrec.ite (Primrec.eq.comp hk (const 0)) (const none)
    (option_some.comp (ha.pair (nat_sub.comp (nat_sub.comp hk (const 1)) ha)))

private theorem prReplicate : Primrec₂ (@List.replicate ℕ) := by
  refine (list_map (list_range.comp fst) ((snd.comp fst).to₂)).to₂.of_eq ?_
  intro n x
  simp

private theorem prSort : Primrec (fun l : List ℕ => l.insertionSort (· ≥ ·)) := by
  have prInsert : Primrec₂ (fun x (l : List ℕ) => l.orderedInsert (· ≥ ·) x) := by
    let idx : ℕ × List ℕ → ℕ := fun p => p.2.findIdx (fun y => decide (y ≤ p.1))
    have hi : Primrec idx :=
      list_findIdx snd (nat_le.decide.comp₂ .right (fst.comp₂ .left))
    refine ((list_append.comp (list_take.comp hi snd)
      (list_cons.comp fst (list_drop.comp hi snd))).to₂).of_eq ?_
    intro x l
    rw [List.orderedInsert_eq_take_drop, List.takeWhile_eq_take_findIdx_not,
      List.dropWhile_eq_drop_findIdx_not]
    have hp : (fun y : ℕ => !decide (x < y)) = fun y => decide (y ≤ x) := by
      funext y
      by_cases h : y ≤ x
      · simp [h, Nat.not_lt.mpr h]
      · simp [h, Nat.lt_of_not_ge h]
    simp only [idx, not_le, hp]
  unfold List.insertionSort
  exact list_foldr Primrec.id (const []) (prInsert.comp₂ (fst.comp₂ .right) (snd.comp₂ .right))

theorem toTriple_computable : Computable toTriple := by
  have p₁ : Primrec firstParts := by
    unfold firstParts distinctParts
    exact list_map (prBitIndices.comp (fst.comp prCode))
      (nat_mul.comp₂ (prPow.comp₂ (Primrec₂.const 2) .right) (fst.comp₂ .left))
  have p₂ : Primrec secondParts :=
    prReplicate.comp ((fst.comp snd).comp prCode) (nat_mul.comp (const 2) fst)
  have p₃ : Primrec thirdParts :=
    Primrec.ite (Primrec.eq.comp ((snd.comp snd).comp prCode) (const true))
      (list_cons.comp (nat_mul.comp (const 3) fst) (const [])) (const [])
  exact (show Primrec toTriple from
    (prSort.comp (list_flatMap Primrec.id (p₁.comp₂ .right))).pair
      ((prSort.comp (list_flatMap Primrec.id (p₂.comp₂ .right))).pair
       (prSort.comp (list_flatMap Primrec.id (p₃.comp₂ .right))))).to_comp

private theorem prCount : Primrec₂ (fun (l : List ℕ) (x : ℕ) => l.count x) := by
  refine (list_length.comp₂ (Primrec.eq.listFilter : Primrec₂
    (fun (l : List ℕ) x => l.filter (fun y => decide (y = x))))).of_eq ?_
  intro l x
  rw [List.count_eq_length_filter]
  congr 2

private theorem prCodeAt : Primrec₂ codeAt := by
  have rel : PrimrecRel (fun x m => oddPart x = m) :=
    (Primrec.eq.comp (prOddPart.comp fst) snd).primrecRel
  have slice : Primrec₂ alphaSlice := rel.listFilter.comp₂ (fst.comp₂ .left) .right
  have c : Primrec₂ (fun t m => ((alphaSlice t m).map (· / m)).sum) :=
    (prSum.comp (list_map slice (nat_div.comp₂ .right (snd.comp₂ .left)))).to₂
  have p : Primrec₂ (fun (t : Triple) m => t.2.1.count (2 * m)) :=
    prCount.comp₂ (fst.comp₂ (snd.comp₂ .left)) (nat_mul.comp₂ (Primrec₂.const 2) .right)
  have qcount : Primrec₂ (fun t : Triple => fun m => t.2.2.count (3 * m)) :=
    prCount.comp₂ (snd.comp₂ (snd.comp₂ .left)) (nat_mul.comp₂ (Primrec₂.const 3) .right)
  have q : Primrec₂ (fun t : Triple => fun m => t.2.2.contains (3 * m)) := by
    refine (Primrec.not.comp₂ ((Primrec.eq.comp qcount (const 0)).decide.to₂)).of_eq ?_
    intro t m
    simp [List.count_eq_zero]
  exact Primrec₂.pair.comp₂ c (Primrec₂.pair.comp₂ p q)

theorem toDiagram_computable : Computable toDiagram := by
  have hw : Primrec tripleWeight := nat_add.comp
    (nat_add.comp (prSum.comp fst) (prSum.comp (fst.comp snd)))
    (prSum.comp (snd.comp snd))
  have hb : Primrec₂ blockAt := by
    have hom : PrimrecRel (fun (_ : Triple) (m : ℕ) => m % 2 = 1) :=
      (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 1)).primrecRel
    have fill : Primrec (fun (p : Triple × ℕ) =>
        (decodeBlock (codeAt p.1 p.2)).map (fun ab => (p.2, ab))) :=
      option_map (prDecode.comp₂ prCodeAt) (Primrec₂.pair.comp₂ (snd.comp₂ .left) .right)
    exact (Primrec.ite hom fill (const none)).to₂
  exact (listFilterMap (list_reverse.comp (list_range.comp (Primrec.succ.comp hw))) hb).to_comp

end MarkedOddPartitions
