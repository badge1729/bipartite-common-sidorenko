import BipartiteCommon.Core
import BipartiteCommon.Products
import Support.Kernels.IsolatedVertices
import Projects.HG.KNRS.TheoremB
import Projects.HG.KNRS.Examples

open KNRSKernels HG.KNRS SimpleGraph Filter Topology
open HG.KNRS.Tetra.Family
open scoped Classical
noncomputable section
namespace BipartiteCommon

local instance deficitLayout : Layout := spec

/-- The number of components is fixed before taking the limit. -/
theorem deficit (n : ℕ) {V : Type} [Fintype V] (G : SimpleGraph V)
    (prod : ∀ (X : Type) [Fintype X] (μ : FiniteProbability X) (W : SymmetricKernel X),
        finiteDensity G μ W = finiteDensity base μ W * finiteDensity face μ W ^ n) :
    ¬ Sidorenko G ∧ ∃ p, p ∈ Set.Ioo (0:ℝ) 1 ∧ GraphonDeficit G p := by
  obtain ⟨η,A,⟨hη,h0,h1,_⟩,_⟩ := theoremB example_ok
  have lim : Tendsto (fun i => (A i).density G) atTop (𝓝 (1-η)) := by
    have h := h0.mul ((h1 face proper).pow n)
    rw [one_pow,mul_one] at h
    exact h.congr fun i => (prod _ (A i).μ (A i).P).symm
  obtain ⟨i,hi⟩ := (lim.eventually (gt_mem_nhds (show 1-η < 1 from
    sub_lt_self 1 hη.1))).exists
  obtain ⟨p,_,hp,_,hw,_,hs⟩ := ((A i).strict hi).transfer
  exact ⟨hs,p,hp,hw⟩

/-- There is a genuine finite graph with the product density formula and a strict
    Sidorenko violation for every finite multiplicity, including the computed one. -/
theorem witnesses (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.IsBipartite ∧
      G.edgeSet.ncard = 24 + n * 12 ∧ (¬ Sidorenko G ∧ ∃ p, p ∈ Set.Ioo (0:ℝ) 1 ∧ GraphonDeficit G p) ∧
      ∀ (X : Type) [Fintype X] (μ : FiniteProbability X) (W : SymmetricKernel X),
        finiteDensity G μ W = finiteDensity base μ W * finiteDensity face μ W ^ n := by
  have hb' : (face.induce face.support).IsBipartite :=
    SimpleGraph.Colorable.of_hom ⟨Subtype.val, fun h => h⟩ face_bipartite
  obtain ⟨V,fi,G,hb,he,hd⟩ := repeatGraph base (face.induce face.support) base_bipartite hb' n
  letI := fi
  rw [base_count,ncard_edges_induce_support,face_count] at he
  simp only [finiteDensity_induce_support] at hd
  exact ⟨V,fi,G,hb,he,deficit n G hd,hd⟩

#print axioms witnesses
end BipartiteCommon
