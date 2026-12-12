import MarkedOddPartitions.Block
import MarkedOddPartitions.Dyadic
import Mathlib.Data.List.Sort

namespace MarkedOddPartitions

abbrev Block := ℕ × ℕ × ℕ
abbrev Diagram := List Block
abbrev Triple := List ℕ × List ℕ × List ℕ

def validDiagram (d : Diagram) : Prop :=
  d.Pairwise (fun a b => a.1 > b.1) ∧ ∀ block ∈ d, block.1 % 2 = 1

def validTriple (t : Triple) : Prop :=
  t.1.Pairwise (· > ·) ∧ (∀ a ∈ t.1, 0 < a) ∧
    t.2.1.Pairwise (· ≥ ·) ∧ (∀ b ∈ t.2.1, b % 4 = 2) ∧
    t.2.2.Pairwise (· > ·) ∧ (∀ c ∈ t.2.2, c % 6 = 3)

def blockWeight (b : Block) : ℕ := b.1 * (b.2.1 + 1 + b.2.2)
def diagramWeight (d : Diagram) : ℕ := (d.map blockWeight).sum
def tripleWeight (t : Triple) : ℕ := t.1.sum + t.2.1.sum + t.2.2.sum
def code (b : Block) : Codes := encodeBlock b.2.1 b.2.2

def firstParts (b : Block) : List ℕ := distinctParts b.1 (code b).1
def secondParts (b : Block) : List ℕ := List.replicate (code b).2.1 (2 * b.1)
def thirdParts (b : Block) : List ℕ := if (code b).2.2 then [3 * b.1] else []

def toTriple (d : Diagram) : Triple :=
  ((d.flatMap firstParts).insertionSort (· ≥ ·),
   (d.flatMap secondParts).insertionSort (· ≥ ·),
   (d.flatMap thirdParts).insertionSort (· ≥ ·))

def alphaSlice (t : Triple) (m : ℕ) : List ℕ :=
  t.1.filter (fun x => oddPart x == m)

def codeAt (t : Triple) (m : ℕ) : Codes :=
  (((alphaSlice t m).map (· / m)).sum, t.2.1.count (2 * m), t.2.2.contains (3 * m))

def blockAt (t : Triple) (m : ℕ) : Option Block :=
  if m % 2 = 1 then (decodeBlock (codeAt t m)).map (fun ab => (m, ab)) else none

def toDiagram (t : Triple) : Diagram :=
  ((List.range (tripleWeight t + 1)).reverse).filterMap (blockAt t)

theorem firstParts_sum (b : Block) : (firstParts b).sum = b.1 * (code b).1 :=
  distinctParts_sum _ _

theorem secondParts_sum (b : Block) : (secondParts b).sum = b.1 * (2 * (code b).2.1) := by
  simp [secondParts]
  ac_rfl

theorem thirdParts_sum (b : Block) :
    (thirdParts b).sum = b.1 * (if (code b).2.2 then 3 else 0) := by
  cases h : (code b).2.2 <;> simp [thirdParts, h, Nat.mul_comm]

theorem tripleWeight_toTriple (d : Diagram) : tripleWeight (toTriple d) = diagramWeight d := by
  simp only [tripleWeight, toTriple, (List.perm_insertionSort _ _).sum_eq]
  induction d with
  | nil => rfl
  | cons b d ih =>
    simp only [List.flatMap_cons, List.sum_append, firstParts_sum, secondParts_sum,
      thirdParts_sum, diagramWeight, List.map_cons, List.sum_cons] at *
    have hb : b.1 * codeWeight (code b) = blockWeight b := by
      simp [code, encodeBlock_weight, blockWeight]
    unfold codeWeight at hb
    simp only [Nat.mul_add] at hb
    omega

theorem mem_toDiagram {t : Triple} {b : Block} :
    b ∈ toDiagram t ↔
      b.1 ≤ tripleWeight t ∧ b.1 % 2 = 1 ∧ decodeBlock (codeAt t b.1) = some b.2 := by
  rcases b with ⟨m, ab⟩
  simp only [toDiagram, List.mem_filterMap, List.mem_reverse, List.mem_range,
    Nat.lt_succ_iff, blockAt]
  constructor
  · rintro ⟨n, hn, h⟩
    split at h
    · rename_i ho
      cases hd : decodeBlock (codeAt t n) with
      | none => simp [hd] at h
      | some x =>
        simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hn, ho, hd⟩
    · simp at h
  · rintro ⟨hm, ho, hd⟩
    exact ⟨m, hm, by simp [ho, hd]⟩

theorem blockAt_fst {t : Triple} {m : ℕ} {b : Block}
    (h : blockAt t m = some b) : b.1 = m := by
  rcases b with ⟨k, ab⟩
  unfold blockAt at h
  split at h
  · cases hd : decodeBlock (codeAt t m) with
    | none => simp [hd] at h
    | some ab' => simpa [hd] using (congrArg (Option.map Prod.fst) h).symm
  · simp at h

theorem pairwise_filterMap_key {xs : List ℕ} {f : ℕ → Option Block}
    (hs : xs.Pairwise (· > ·))
    (hf : ∀ m b, f m = some b → b.1 = m) :
    (xs.filterMap f).Pairwise (fun a b => a.1 > b.1) := by
  induction xs with
  | nil => simp
  | cons m xs ih =>
    obtain ⟨hm, hxs⟩ := List.pairwise_cons.mp hs
    cases he : f m with
    | none => simpa [he] using ih hxs
    | some b =>
      rw [List.filterMap_cons_some he, List.pairwise_cons]
      refine ⟨?_, ih hxs⟩
      intro c hc
      obtain ⟨n, hn, hn'⟩ := List.mem_filterMap.mp hc
      rw [hf _ _ he, hf _ _ hn']
      exact hm _ hn

theorem toDiagram_valid (t : Triple) : validDiagram (toDiagram t) := by
  refine ⟨pairwise_filterMap_key ?_ (fun _ _ => blockAt_fst), fun b hb => (mem_toDiagram.mp hb).2.1⟩
  simpa [List.pairwise_reverse] using
    (List.pairwise_lt_range (n := tripleWeight t + 1))

theorem toTriple_valid (d : Diagram) (hd : validDiagram d) : validTriple (toTriple d) := by
  obtain ⟨hs, ho⟩ := hd
  have first_disjoint : ∀ b ∈ d, ∀ c ∈ d, b.1 ≠ c.1 →
      List.Disjoint (firstParts b) (firstParts c) := by
    intro b hb c hc hne x hxb hxc
    have hb' := (distinctParts_mem (ho b hb)).mp hxb
    have hc' := (distinctParts_mem (ho c hc)).mp hxc
    exact hne (hb'.2.1.symm.trans hc'.2.1)
  have first_nodup : (d.flatMap firstParts).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun b hb => distinctParts_nodup (ho b hb), ?_⟩
    exact (List.Pairwise.and_mem.mp hs).imp
      (fun ⟨hb, hc, hbc⟩ => first_disjoint _ hb _ hc (Nat.ne_of_gt hbc))
  have third_nodup : (d.flatMap thirdParts).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => ?_, ?_⟩
    · unfold thirdParts
      split <;> simp
    · exact hs.imp (fun {b c} hbc x hb hc => by
        unfold thirdParts at hb hc
        split at hb <;> split at hc <;> simp_all)
  have sorted (l : List ℕ) : (l.insertionSort (· ≥ ·)).Pairwise (· ≥ ·) :=
    List.pairwise_insertionSort _ _
  have sorted_strict (l : List ℕ) (hn : l.Nodup) :
      (l.insertionSort (· ≥ ·)).Pairwise (· > ·) := by
    have hsn := (List.perm_insertionSort (· ≥ ·) l).nodup_iff.mpr hn
    exact ((sorted l).and hsn).imp (fun ⟨hle, hne⟩ => by omega)
  refine ⟨sorted_strict _ first_nodup, ?_, sorted _, ?_, sorted_strict _ third_nodup, ?_⟩
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp ((List.mem_insertionSort _).mp hx)
    exact ((distinctParts_mem (ho b hb)).mp hxb).1
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp ((List.mem_insertionSort _).mp hx)
    have he := List.eq_of_mem_replicate hxb
    have hodd := ho b hb
    change x = 2 * b.1 at he
    omega
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp ((List.mem_insertionSort _).mp hx)
    have hodd := ho b hb
    unfold thirdParts at hxb
    split at hxb <;> simp_all
    omega

/-- The unmerged data for a single odd size. It is zero when that size
is absent. -/
def diagramCodeAt (d : Diagram) (m : ℕ) : Codes :=
  ((d.find? (fun b => b.1 == m)).map code).getD (0, 0, false)

theorem codeAt_toTriple (d : Diagram) (hd : validDiagram d) (m : ℕ) :
    codeAt (toTriple d) m = diagramCodeAt d m := by
  have first_sort (l : List ℕ) :
      (((l.insertionSort (· ≥ ·)).filter (fun x => oddPart x == m)).map (· / m)).sum =
        ((l.filter (fun x => oddPart x == m)).map (· / m)).sum :=
    (((List.perm_insertionSort (· ≥ ·) l).filter _).map _).sum_eq
  have third_sort (l : List ℕ) :
      (l.insertionSort (· ≥ ·)).contains (3 * m) = l.contains (3 * m) := by
    simp
  simp only [codeAt, alphaSlice, toTriple, first_sort,
    (List.perm_insertionSort _ _).count_eq, third_sort]
  induction d with
  | nil => rfl
  | cons b d ih =>
    obtain ⟨hs, ho⟩ := hd
    obtain ⟨hbd, hsorted⟩ := List.pairwise_cons.mp hs
    have hob := ho b (List.mem_cons_self ..)
    have hdo : ∀ c ∈ d, c.1 % 2 = 1 := fun c hc => ho c (List.mem_cons_of_mem _ hc)
    specialize ih ⟨hsorted, hdo⟩
    have hfirst :
        (firstParts b).filter (fun x => oddPart x == m) =
          if b.1 = m then firstParts b else [] := by
      split
      · apply List.filter_eq_self.mpr
        intro x hx
        simp [((distinctParts_mem hob).mp hx).2.1, *]
      · apply List.filter_eq_nil_iff.mpr
        intro x hx
        simpa [((distinctParts_mem hob).mp hx).2.1] using ‹b.1 ≠ m›
    have hsum : ((firstParts b).map (· / b.1)).sum = (code b).1 := by
      unfold firstParts distinctParts
      rw [List.map_map]
      have he : (fun x : ℕ => (2 ^ x * b.1) / b.1) = fun x => 2 ^ x := by
        funext x
        exact Nat.mul_div_cancel _ (by omega)
      rw [show ((· / b.1) ∘ (fun x : ℕ => 2 ^ x * b.1)) = _ from he]
      exact Nat.sum_map_two_pow_bitIndices _
    rw [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, hfirst]
    simp only [List.flatMap_cons, List.count_append, diagramCodeAt, List.find?_cons]
    have hsecond :
        (secondParts b).count (2 * m) = if b.1 = m then (code b).2.1 else 0 := by
      simp [secondParts, List.count_replicate]
    have hthird :
        (thirdParts b).contains (3 * m) = if b.1 = m then (code b).2.2 else false := by
      cases h : (code b).2.2 <;> simp [thirdParts, h, eq_comm]
    have abs {x : ℕ} (hx : ∀ c ∈ d, c.1 ≠ x) :
        ((d.find? (fun b => b.1 == x)).map code).getD (0, 0, false) = (0, 0, false) := by
      have he : d.find? (fun b => b.1 == x) = none := by
        apply List.find?_eq_none.mpr
        intro c hc
        simpa using hx c hc
      simp [he]
    rw [hsecond, List.contains_append, hthird]
    by_cases he : b.1 = m
    · subst m
      have habs := abs (fun c hc => Nat.ne_of_lt (hbd c hc))
      rw [show diagramCodeAt d b.1 = (0, 0, false) from habs] at ih
      have h0 := congrArg Prod.fst ih
      have h1 := congrArg (fun q : Codes => q.2.1) ih
      have h2 := congrArg (fun q : Codes => q.2.2) ih
      dsimp only at h0 h1 h2
      simp only [ite_true, hsum, h0, h1, h2, Nat.add_zero, Bool.or_false,
        BEq.rfl, Option.map_some, Option.getD_some]
    · have hn : (b.1 == m) = false := by simpa using he
      simpa [he, hn, diagramCodeAt] using ih

theorem mem_alphaSlice {t : Triple} {m x : ℕ} :
    x ∈ alphaSlice t m ↔ x ∈ t.1 ∧ oddPart x = m := by
  simp [alphaSlice]

theorem alphaSlice_eq_parts (t : Triple) (ht : validTriple t) (m : ℕ) :
    (distinctParts m (codeAt t m).1).reverse = alphaSlice t m := by
  let s := alphaSlice t m
  have positive : ∀ x ∈ s, 0 < x := fun x hx => ht.2.1 x (mem_alphaSlice.mp hx).1
  have ex : ∀ x ∈ s, 2 ^ twoExponent x * m = x := by
    intro x hx
    simpa [(mem_alphaSlice.mp hx).2] using (oddPart_spec (positive x hx)).2
  have hs : s.Pairwise (· > ·) :=
    ht.1.sublist List.filter_sublist
  have hreverse : ((s.reverse.map twoExponent).SortedLT) := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_map, List.pairwise_reverse]
    exact (List.Pairwise.and_mem.mp hs).imp (fun {x y} ⟨hx, hy, hxy⟩ => by
      by_contra! hh
      have hpow : 2 ^ twoExponent x ≤ 2 ^ twoExponent y :=
        Nat.pow_le_pow_right (by decide) hh
      have hle := Nat.mul_le_mul_right m hpow
      rw [ex x hx, ex y hy] at hle
      omega)
  have hcoeff : (codeAt t m).1 = ((s.reverse.map twoExponent).map (fun i => 2 ^ i)).sum := by
    rw [List.map_map, List.map_reverse, List.sum_reverse]
    change (s.map (· / m)).sum = _
    congr 1
    apply List.map_congr_left
    intro x hx
    have hm : 0 < m := by
      have := (oddPart_spec (positive x hx)).1
      have := (mem_alphaSlice.mp hx).2
      omega
    change x / m = 2 ^ twoExponent x
    calc
      x / m = (2 ^ twoExponent x * m) / m := congrArg (· / m) (ex x hx).symm
      _ = _ := Nat.mul_div_cancel _ hm
  rw [distinctParts, hcoeff, Nat.bitIndices_sum_map_two_pow hreverse, List.map_map]
  rw [show (s.reverse.map ((fun i : ℕ => 2 ^ i * m) ∘ twoExponent)) = s.reverse from by
    conv_rhs => rw [← List.map_id s.reverse]
    apply List.map_congr_left
    intro x hx
    exact ex x (List.mem_reverse.mp hx)]
  exact List.reverse_reverse _

theorem triple_eq_of_codes {t u : Triple} (ht : validTriple t) (hu : validTriple u)
    (hc : ∀ m, m % 2 = 1 → codeAt t m = codeAt u m) : t = u := by
  have eq_sorted {xs ys : List ℕ} (hx : xs.Pairwise (· ≥ ·)) (hy : ys.Pairwise (· ≥ ·))
      (h : List.Perm xs ys) : xs = ys :=
    h.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => Nat.le_antisymm h₂ h₁) hx hy
  have eq_distinct {xs ys : List ℕ} (hx : xs.Pairwise (· > ·)) (hy : ys.Pairwise (· > ·))
      (h : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
    have hp := List.perm_ext_iff_of_nodup hx.nodup hy.nodup
    exact eq_sorted (hx.imp Nat.le_of_lt) (hy.imp Nat.le_of_lt) (hp.mpr h)
  have ha : t.1 = u.1 := by
    apply eq_distinct ht.1 hu.1
    intro x
    by_cases hx : 0 < x
    · have hm := (oddPart_spec hx).1
      have he : alphaSlice t (oddPart x) = alphaSlice u (oddPart x) := by
        rw [← alphaSlice_eq_parts t ht, ← alphaSlice_eq_parts u hu, hc _ hm]
      have ht' : x ∈ alphaSlice t (oddPart x) ↔ x ∈ t.1 := by simp [mem_alphaSlice]
      have hu' : x ∈ alphaSlice u (oddPart x) ↔ x ∈ u.1 := by simp [mem_alphaSlice]
      rw [← ht', ← hu', he]
    · exact ⟨fun h => (hx (ht.2.1 x h)).elim, fun h => (hx (hu.2.1 x h)).elim⟩
  have hb : t.2.1 = u.2.1 := by
    apply eq_sorted ht.2.2.1 hu.2.2.1
    apply List.perm_iff_count.mpr
    intro x
    by_cases hx : x % 4 = 2
    · have he : x = 2 * (x / 2) := by omega
      have ho : x / 2 % 2 = 1 := by omega
      have h := congrArg (fun q : Codes => q.2.1) (hc _ ho)
      change t.2.1.count (2 * (x / 2)) = u.2.1.count (2 * (x / 2)) at h
      rwa [← he] at h
    · rw [List.count_eq_zero.mpr fun h => hx (ht.2.2.2.1 x h),
          List.count_eq_zero.mpr fun h => hx (hu.2.2.2.1 x h)]
  have hg : t.2.2 = u.2.2 := by
    apply eq_distinct ht.2.2.2.2.1 hu.2.2.2.2.1
    intro x
    by_cases hx : x % 6 = 3
    · have he : x = 3 * (x / 3) := by omega
      have ho : x / 3 % 2 = 1 := by omega
      have h := congrArg (fun q : Codes => q.2.2) (hc _ ho)
      change t.2.2.contains (3 * (x / 3)) = u.2.2.contains (3 * (x / 3)) at h
      rw [← he] at h
      simp only [← List.contains_iff_mem, h]
    · exact ⟨fun h => (hx (ht.2.2.2.2.2 x h)).elim, fun h => (hx (hu.2.2.2.2.2 x h)).elim⟩
  exact Prod.ext ha (Prod.ext hb hg)

theorem diagram_eq_of_members {d e : Diagram} (hd : validDiagram d) (he : validDiagram e)
    (hm : ∀ b, b ∈ d ↔ b ∈ e) : d = e := by
  have key_unique {l : Diagram} (hs : l.Pairwise (fun a b => a.1 > b.1))
      {a b : Block} (ha : a ∈ l) (hb : b ∈ l) (h : a.1 = b.1) : a = b := by
    induction l with
    | nil => simp at ha
    | cons c l ih =>
      obtain ⟨hcl, hl⟩ := List.pairwise_cons.mp hs
      rcases List.mem_cons.mp ha with hac | ha'
      · subst a
        rcases List.mem_cons.mp hb with hbc | hb'
        · exact hbc.symm
        · exact (Nat.ne_of_gt (hcl b hb') h).elim
      · rcases List.mem_cons.mp hb with hbc | hb'
        · subst b
          exact (Nat.ne_of_gt (hcl a ha') h.symm).elim
        · exact ih hl ha' hb'
  have nd (l : Diagram) (h : validDiagram l) : l.Nodup :=
    h.1.imp (fun {a b} hab h' => Nat.ne_of_gt hab (congrArg Prod.fst h'))
  have hp := (List.perm_ext_iff_of_nodup (nd d hd) (nd e he)).mpr hm
  refine hp.eq_of_pairwise (le := fun a b => a.1 ≥ b.1) ?_
    (hd.1.imp Nat.le_of_lt) (he.1.imp Nat.le_of_lt)
  intro a b ha hb h₁ h₂
  exact key_unique hd.1 ha ((hm b).mpr hb) (Nat.le_antisymm h₂ h₁)

theorem diagramCodeAt_of_mem {d : Diagram} (hd : validDiagram d) {b : Block} (hb : b ∈ d) :
    diagramCodeAt d b.1 = code b := by
  induction d with
  | nil => simp at hb
  | cons a d ih =>
    obtain ⟨hs, ho⟩ := hd
    obtain ⟨hab, hs'⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [diagramCodeAt]
    · have hn : (a.1 == b.1) = false := by
        simpa using Nat.ne_of_gt (hab b hb)
      simpa [diagramCodeAt, hn] using
        ih ⟨hs', fun c hc => ho c (List.mem_cons_of_mem _ hc)⟩ hb

theorem le_list_sum {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

theorem toDiagram_toTriple (d : Diagram) (hd : validDiagram d) :
    toDiagram (toTriple d) = d := by
  refine diagram_eq_of_members (toDiagram_valid _) hd ?_
  intro b
  rw [mem_toDiagram, codeAt_toTriple _ hd, tripleWeight_toTriple]
  constructor
  · rintro ⟨_, _, h⟩
    unfold diagramCodeAt at h
    cases hf : d.find? (fun c => c.1 == b.1) with
    | none => simp [hf, decodeBlock, codeWeight] at h
    | some c =>
      have hc := List.mem_of_find?_eq_some hf
      have hk : c.1 = b.1 := by
        have h := List.find?_some hf
        exact beq_iff_eq.mp h
      simp only [hf, Option.map_some, Option.getD_some, code, decodeBlock_encodeBlock,
        Option.some.injEq] at h
      rwa [← Prod.ext hk h]
  · intro hb
    refine ⟨?_, hd.2 b hb, ?_⟩
    · have hw := le_list_sum (l := d.map blockWeight) (List.mem_map.mpr ⟨b, hb, rfl⟩)
      exact (Nat.le_mul_of_pos_right _ (by omega)).trans hw
    · rw [diagramCodeAt_of_mem hd hb, code, decodeBlock_encodeBlock]

theorem codeAt_zero_of_large {t : Triple} (ht : validTriple t) {m : ℕ}
    (hm : tripleWeight t < m) : codeAt t m = (0, 0, false) := by
  have hs : alphaSlice t m = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hx', he⟩ := mem_alphaSlice.mp hx
    have hix := (oddPart_spec (ht.2.1 x hx')).2
    rw [he] at hix
    have hle : m ≤ x := by
      rw [← hix]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have := le_list_sum hx'
    unfold tripleWeight at hm
    omega
  have hb : 2 * m ∉ t.2.1 := by
    intro h
    have := le_list_sum h
    unfold tripleWeight at hm
    omega
  have hg : 3 * m ∉ t.2.2 := by
    intro h
    have := le_list_sum h
    unfold tripleWeight at hm
    omega
  simp [codeAt, hs, List.count_eq_zero.mpr hb, hg]

theorem diagramCodeAt_toDiagram (t : Triple) (ht : validTriple t) (m : ℕ)
    (hm : m % 2 = 1) : diagramCodeAt (toDiagram t) m = codeAt t m := by
  cases h : decodeBlock (codeAt t m) with
  | none =>
    rw [(decodeBlock_eq_none _).mp h]
    have hf : (toDiagram t).find? (fun b => b.1 == m) = none := by
      apply List.find?_eq_none.mpr
      intro b hb hk
      have hmem := (mem_toDiagram.mp hb).2.2
      rw [beq_iff_eq.mp hk, h] at hmem
      contradiction
    simp [diagramCodeAt, hf]
  | some ab =>
    have hb : (m, ab) ∈ toDiagram t := by
      refine mem_toDiagram.mpr ⟨?_, hm, h⟩
      by_contra! hlarge
      rw [codeAt_zero_of_large ht hlarge] at h
      simp [decodeBlock, codeWeight] at h
    rw [diagramCodeAt_of_mem (toDiagram_valid t) hb]
    exact encodeBlock_decodeBlock h

theorem toTriple_toDiagram (t : Triple) (ht : validTriple t) :
    toTriple (toDiagram t) = t := by
  apply triple_eq_of_codes (toTriple_valid _ (toDiagram_valid t)) ht
  intro m hm
  rw [codeAt_toTriple _ (toDiagram_valid t), diagramCodeAt_toDiagram t ht m hm]

end MarkedOddPartitions
