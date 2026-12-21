import Support.Kernels.FiniteKernels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open KNRSKernels SimpleGraph Finset
open scoped Classical
noncomputable section
namespace BipartiteCommon

variable {V X : Type} [Fintype V] [Fintype X]

def moment (μ : FiniteProbability X) (W : SymmetricKernel X) (S : Finset (Sym2 V)) : ℝ :=
  ∑ x : V → X, μ.assignmentMass x * ∏ e ∈ S, (W.edgeValue x e - 1)

theorem momentExpansion (G : SimpleGraph V) (μ : FiniteProbability X)
    (W : SymmetricKernel X) :
    finiteDensity G μ W = ∑ S ∈ G.edgeFinset.powerset, moment μ W S := by
  unfold finiteDensity moment
  rw [sum_comm (s := G.edgeFinset.powerset)]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, ← prod_add_one]
  simp

/-- The combinatorial 2^24 loss in the expansion estimate. -/
theorem aggregate (G : SimpleGraph V) (μ : FiniteProbability X)
    (W : SymmetricKernel X) (he : G.edgeSet.ncard = 24)
    (x : ℝ) (hx : 0 ≤ x)
    (bound : ∀ S ⊆ G.edgeFinset, S.Nonempty → -(2^61*x) ≤ moment μ W S) :
    1 ≤ finiteDensity G μ W + 2^85*x := by
  have hc : G.edgeFinset.card = 24 :=
    (Set.ncard_eq_toFinset_card' G.edgeSet).symm.trans he
  have h :
      (∑ S ∈ G.edgeFinset.powerset, ((if S = ∅ then (1:ℝ) else 0) - 2^61*x)) ≤
      ∑ S ∈ G.edgeFinset.powerset, moment μ W S := by
    apply sum_le_sum
    intro S hS
    by_cases hs : S = ∅
    · subst S
      have ht : moment (V:=V) μ W ∅ = 1 := by simp [moment]
      rw [ht, if_pos rfl]
      exact sub_le_self _ (by positivity)
    · rw [if_neg hs, zero_sub]
      exact bound S (mem_powerset.mp hS) (nonempty_iff_ne_empty.mpr hs)
  have hz : (∑ S ∈ G.edgeFinset.powerset, if S = ∅ then (1:ℝ) else 0) = 1 := by simp
  rw [sum_sub_distrib,hz,sum_const,card_powerset,hc,nsmul_eq_mul,← momentExpansion] at h
  norm_num at h ⊢
  linarith

#print axioms momentExpansion
#print axioms aggregate
end BipartiteCommon
