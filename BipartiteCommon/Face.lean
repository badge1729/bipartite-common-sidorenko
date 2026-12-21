import BipartiteCommon.Core
import BipartiteCommon.Walk

open HG.KNRS HG.KNRS.Tetra.Family KNRSKernels Finset
open scoped Classical
noncomputable section
namespace BipartiteCommon

local instance : Layout := spec

def cyc : Fin 12 → Node :=
  ![.inl 1, inner 5 ⟨0,by decide⟩, inner 5 ⟨1,by decide⟩, inner 5 ⟨2,by decide⟩,
    inner 5 ⟨3,by decide⟩, .inl 2, inner 1 ⟨0,by decide⟩, inner 1 ⟨1,by decide⟩,
    .inl 3, inner 3 ⟨2,by decide⟩, inner 3 ⟨1,by decide⟩, inner 3 ⟨0,by decide⟩]

def labelled : Fin 12 ↪ Node :=
  ⟨cyc,by intro a b; revert b a; decide +kernel⟩

def ends : Fin 12 → Fin 12 × Fin 12 :=
  ![(0,1),(1,2),(2,3),(6,5),(5,4),(4,3),(6,7),(7,8),(8,9),(0,11),(11,10),(10,9)]

def side (i : Fin 12) := s(cyc (ends i).1,cyc (ends i).2)

set_option maxHeartbeats 2000000 in
def sideMap : Fin 12 ↪ Sym2 Node :=
  ⟨side,by intro a b; revert b a; decide +kernel⟩

set_option maxHeartbeats 2000000 in
theorem faceEdges : face.edgeFinset = univ.map sideMap := by
  symm
  apply eq_of_subset_of_card_le
  · have h : ∀ i : Fin 12, ∃ t : Step, faceBits 0 t.1 = 1 ∧ edge t = side i := by
      decide +kernel
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_map.mp he
    obtain ⟨t,ht,hs⟩ := h i
    apply SimpleGraph.mem_edgeFinset.mpr
    change side i ∈ face.edgeSet
    rw [← hs]
    exact (circuit_mem (.inl 0) t).mpr ht
  · have hc : face.edgeFinset.card = 12 :=
      (Set.ncard_eq_toFinset_card' face.edgeSet).symm.trans face_count
    simp [hc]

variable {X : Type} [Fintype X]

set_option maxHeartbeats 1800000 in
theorem faceWalk (μ : FiniteProbability X) (W : SymmetricKernel X) :
    finiteDensity face μ W = twelfth μ W := by
  rw [← labelCycle μ W labelled]
  unfold finiteDensity expect
  apply sum_congr rfl
  intro f _
  rw [faceEdges, prod_map]
  congr 1
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change W (f (cyc 0)) (f (cyc 1)) * (W (f (cyc 1)) (f (cyc 2)) * (W (f (cyc 2)) (f (cyc 3)) * (W (f (cyc 6)) (f (cyc 5)) * (W (f (cyc 5)) (f (cyc 4)) * (W (f (cyc 4)) (f (cyc 3)) * (W (f (cyc 6)) (f (cyc 7)) * (W (f (cyc 7)) (f (cyc 8)) * (W (f (cyc 8)) (f (cyc 9)) * (W (f (cyc 0)) (f (cyc 11)) * (W (f (cyc 11)) (f (cyc 10)) * (W (f (cyc 10)) (f (cyc 9))))))))))))) = _
  change _ = (W (f (cyc 0)) (f (cyc 1)) * W (f (cyc 1)) (f (cyc 2)) * W (f (cyc 2)) (f (cyc 3))) * ((W (f (cyc 6)) (f (cyc 5)) * W (f (cyc 5)) (f (cyc 4)) * W (f (cyc 4)) (f (cyc 3))) * ((W (f (cyc 6)) (f (cyc 7)) * W (f (cyc 7)) (f (cyc 8)) * W (f (cyc 8)) (f (cyc 9))) * ((W (f (cyc 0)) (f (cyc 11)) * W (f (cyc 11)) (f (cyc 10)) * W (f (cyc 10)) (f (cyc 9))))))
  ring

theorem faceVariance (μ : FiniteProbability X) (W : SymmetricKernel X) (hm : μ.mean W = 1) :
    6 * variance μ W ≤ finiteDensity face μ W - 1 := by
  rw [faceWalk]
  exact varianceControl μ W hm

theorem faceLower (μ : FiniteProbability X)
    (W : SymmetricKernel X) (hm : μ.mean W = 1) :
    1 ≤ finiteDensity face μ W := by
  have hv : 0 ≤ variance μ W := sum_nonneg fun t _ => mul_nonneg (μ.nonneg t) (sq_nonneg _)
  linarith [faceVariance μ W hm]

#print axioms faceWalk
#print axioms faceVariance
end BipartiteCommon
