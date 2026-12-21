import Projects.HG.KNRS.TwoColours

open HG.KNRS HG.KNRS.Tetra.Family SimpleGraph
open scoped Classical
noncomputable section
namespace BipartiteCommon

abbrev spec : Layout := ⟨![3,4,5],by decide⟩
local instance : Layout := spec
abbrev base : SimpleGraph Node := graph
abbrev face : SimpleGraph Node := circuitGraph (.inl 0)

theorem base_count : base.edgeSet.ncard = 24 := size
theorem face_count : face.edgeSet.ncard = 12 := by
  have hc : face.edgeSet.ncard = face.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [hc]
  exact (card_cost (circuit_le (.inl 0)) (circuit_used (.inl 0))).trans (face_cost 0)

theorem proper : face < base := by
  apply lt_of_le_of_ne (circuit_le (.inl 0))
  intro h
  change face = base at h
  have t := face_count
  rw [h,base_count] at t
  contradiction

theorem base_bipartite : base.IsBipartite := two_colours ⟨6, rfl⟩
theorem face_bipartite : face.IsBipartite :=
  SimpleGraph.Colorable.mono_left proper.le base_bipartite

theorem base_order : Fintype.card Node = 22 := order

#print axioms proper
end BipartiteCommon
