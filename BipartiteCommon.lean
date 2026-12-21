import BipartiteCommon.Deficit
import BipartiteCommon.Contract
import BipartiteCommon.Graphons
import BipartiteCommon.Completion

open KNRSKernels SimpleGraph HG.KNRS
noncomputable section
namespace BipartiteCommon

def copies : ℕ := (2^85 + 1)*2^194

theorem transfer {V : Type} [Fintype V] (G : SimpleGraph V)
    (he : G.edgeSet.ncard = 24 + copies * 12)
    (hd : ∀ (X : Type) [Fintype X] (μ : FiniteProbability X) (W : SymmetricKernel X),
      finiteDensity G μ W = finiteDensity base μ W * finiteDensity face μ W ^ copies) :
    Common G := by
  apply fromDense _ (by rw [he]; omega)
  intro X _ μ W hn hu hm
  rw [hd]
  have ha := finiteDensity_nonneg base μ W hn
  have hc := faceLower μ W hm
  have h1 := base_estimate μ W hn hu hm
  have h2 := completion base base_bipartite base_order base_count μ W hn hu hm
  have h3 : ((2:ℝ)^85+1)*2^194 ≤ (copies : ℝ) := by
    unfold copies
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    exact le_rfl
  have h := productBound _ _ _ _ _ ha (sub_nonneg.mpr hc) (by positivity) h1 h2 h3
  rw [show 1+(finiteDensity face μ W-1) = finiteDensity face μ W by ring] at h
  exact hc.trans h

/-- A bipartite common graph that is not Sidorenko. Commonness is supplied
    both for arbitrary finite weighted kernels and for measurable graphons.
    The failure is witnessed both by a finite simple graph and a graphon. -/
theorem separation :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsBipartite ∧ G.edgeSet.ncard = 24 + copies * 12 ∧
      Common G ∧ GraphonCommon G ∧ ¬ Sidorenko G ∧
      ∃ p, p ∈ Set.Ioo (0:ℝ) 1 ∧ GraphonDeficit G p := by
  obtain ⟨V,fi,G,hb,he,hs,hd⟩ := witnesses copies
  letI := fi
  have h := transfer G he hd
  exact ⟨V,fi,G,hb,he,h,graphons G h,hs⟩

#print axioms transfer
#print axioms separation

/-- The statement in integral form. The assumptions concern only the graphons
    being tested, with no analytic or combinatorial premises left to supply. -/
theorem counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsBipartite ∧
      (∀ W : SymmetricKernel unitInterval, IsGraphon W →
        2 ≤ 2 ^ G.edgeSet.ncard * (kernelDensity G MeasureTheory.volume W +
          kernelDensity G MeasureTheory.volume
            ⟨fun x y => 1 - W x y,fun x y => congrArg (fun t : ℝ => 1-t) (W.symm x y)⟩)) ∧
      (∃ W : SymmetricKernel unitInterval, IsGraphon W ∧
        kernelDensity G MeasureTheory.volume W <
          kernelMean MeasureTheory.volume W ^ G.edgeSet.ncard) := by
  obtain ⟨V,fi,G,hb,_,_,hc,_,p,_,W,hw,hr,_,hd⟩ := separation
  letI := fi
  exact ⟨V,fi,G,hb,hc,W,hw,by rw [hr.mean_eq hw.integrable]; exact hd⟩

#print axioms counterexample
end BipartiteCommon
