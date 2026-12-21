import BipartiteCommon.Leaves
import BipartiteCommon.Products
import BipartiteCommon.Completion
import BipartiteCommon.Window

/- The analytic estimate is only used near equality. This file exposes
   the outstanding inequalities explicitly and works for any eligible core. -/
open KNRSKernels SimpleGraph Finset
open scoped Classical
noncomputable section
namespace BipartiteCommon
variable {V X B : Type} [Fintype V] [Fintype X] [Fintype B]

def hasSingle (S : Finset (Sym2 V)) : Prop :=
  ∃ u v T, v ≠ u ∧ avoids u T ∧ avoids v T ∧ S = insert s(u,v) T

def hasPair (S : Finset (Sym2 V)) : Prop :=
  ∃ (u v a b : V) (T : Finset (Sym2 V)),
    u ≠ v ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧
    avoids u T ∧ avoids v T ∧ S = insert s(u,a) (insert s(v,b) T)

/-- A local estimate. Only the nonempty subsets without the leaf
    simplifications require a moment bound. -/
def LocalEstimate (G : SimpleGraph V) (C : SimpleGraph B) : Prop :=
  ∀ (Y : Type) [Fintype Y] (μ : FiniteProbability Y) (W : SymmetricKernel Y),
    (∀ x y, 0 ≤ W x y) → (∀ x y, W x y ≤ 4) → μ.mean W = 1 →
    finiteDensity G μ W < 1 → 1 ≤ finiteDensity C μ W →
    finiteDensity C μ W < 1 + gap →
    variance μ W ≤ 2^12 * (finiteDensity C μ W - 1) ∧
    ∀ S ⊆ G.edgeFinset, S.Nonempty → ¬ hasSingle S → ¬ hasPair S →
      -(2^61 * (finiteDensity C μ W - 1)) ≤ moment μ W S

theorem fromLocal {G : SimpleGraph V} {C : SimpleGraph B}
    (he : G.edgeSet.ncard = 24) (est : LocalEstimate G C)
    (μ : FiniteProbability X) (W : SymmetricKernel X)
    (hn : ∀ x y, 0 ≤ W x y) (hu : ∀ x y, W x y ≤ 4) (hm : μ.mean W = 1)
    (ha : finiteDensity G μ W < 1) (hc : 1 ≤ finiteDensity C μ W)
    (hs : finiteDensity C μ W < 1 + gap) :
    1 ≤ finiteDensity G μ W + 2^85 * (finiteDensity C μ W - 1) := by
  obtain ⟨hv,hrest⟩ := est X μ W hn hu hm ha hc hs
  apply aggregate G μ W he _ (sub_nonneg.mpr hc)
  intro S hS hne
  by_cases h : hasSingle S
  · obtain ⟨u,v,T,hv',hu',hw',rfl⟩ := h
    rw [isolatedEdge μ W hm hv' T hu' hw']
    linarith
  by_cases hp : hasPair S
  · obtain ⟨u,v,a,b,T,huv,h1,h2,h3,h4,h5,h6,rfl⟩ := hp
    have ht : T.card ≤ 24 := by
      have hsub : T ⊆ G.edgeFinset :=
        (subset_insert _ _).trans ((subset_insert _ _).trans hS)
      have hcard : G.edgeFinset.card = 24 :=
        (Set.ncard_eq_toFinset_card' G.edgeSet).symm.trans he
      exact (card_le_card hsub).trans hcard.le
    apply le_trans _ (twoLeaves μ W hn hu huv h1 h2 h3 h4 T ht h5 h6)
    linarith
  exact hrest S hS hne h hp

private def copies : ℕ := (2^85 + 1)*2^194

theorem denseProduct {G : SimpleGraph V} {C : SimpleGraph B}
    (hb : G.IsBipartite) (hv : Fintype.card V = 22)
    (he : G.edgeSet.ncard = 24) (est : LocalEstimate G C)
    (μ : FiniteProbability X) (W : SymmetricKernel X)
    (hn : ∀ x y, 0 ≤ W x y) (hu : ∀ x y, W x y ≤ 4) (hm : μ.mean W = 1)
    (hc : 1 ≤ finiteDensity C μ W) :
    1 ≤ finiteDensity G μ W * finiteDensity C μ W ^ copies := by
  have ha := finiteDensity_nonneg G μ W hn
  by_cases h : 1 ≤ finiteDensity G μ W
  · exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hc)
  have hmul := completion G hb hv he μ W hn hu hm
  by_cases hs : finiteDensity C μ W < 1 + gap
  · have hl := fromLocal he est μ W hn hu hm (lt_of_not_ge h) hc hs
    have hn' : ((2:ℝ)^85+1)*2^194 ≤ (copies : ℝ) := by
      unfold copies
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
      exact le_rfl
    have lift := productBound _ _ _ _ _ ha (sub_nonneg.mpr hc) (by positivity) hl hmul hn'
    rw [show 1+(finiteDensity C μ W-1) = finiteDensity C μ W by ring] at lift
    exact hc.trans lift
  · have hcopy : 2^271 * 195 ≤ copies := by decide +kernel
    have hh := mul_le_mul_of_nonneg_left (blockGrowth (le_of_not_gt hs) hcopy) ha
    exact hmul.trans ((mul_le_mul_of_nonneg_left (show (2:ℝ)^194 ≤ 2^195 by norm_num) ha).trans hh)

theorem productCommon {G : SimpleGraph V} {C : SimpleGraph B}
    (hb : G.IsBipartite) (hv : Fintype.card V = 22) (he : G.edgeSet.ncard = 24)
    (hc : Dense C) (est : LocalEstimate G C)
    {U : Type} [Fintype U] (F : SimpleGraph U) (hf : 2 ≤ F.edgeSet.ncard)
    (hd : ∀ (Y : Type) [Fintype Y] (μ : FiniteProbability Y) (W : SymmetricKernel Y),
        finiteDensity F μ W = finiteDensity G μ W * finiteDensity C μ W ^ copies) :
    Common F := by
  apply fromDense _ hf
  intro Y _ μ W hn hu hm
  rw [hd]
  exact denseProduct hb hv he est μ W hn hu hm (hc Y μ W hn hu hm)

#print axioms productCommon
end BipartiteCommon
