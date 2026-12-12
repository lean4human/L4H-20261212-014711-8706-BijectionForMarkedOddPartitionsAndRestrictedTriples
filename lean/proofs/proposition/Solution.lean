import Target
import MarkedOddPartitions.Effective

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨MarkedOddPartitions.toTriple, MarkedOddPartitions.toDiagram,
    MarkedOddPartitions.toTriple_computable, MarkedOddPartitions.toDiagram_computable, ?_, ?_⟩
  · intro d hd
    exact ⟨MarkedOddPartitions.toTriple_valid d hd, MarkedOddPartitions.tripleWeight_toTriple d,
      MarkedOddPartitions.toDiagram_toTriple d hd⟩
  · intro t ht
    have he := MarkedOddPartitions.toTriple_toDiagram t ht
    refine ⟨MarkedOddPartitions.toDiagram_valid t, ?_, he⟩
    change MarkedOddPartitions.diagramWeight (MarkedOddPartitions.toDiagram t) =
      MarkedOddPartitions.tripleWeight t
    rw [← MarkedOddPartitions.tripleWeight_toTriple, he]
