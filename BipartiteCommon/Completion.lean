import BipartiteCommon.Rectangle
import Mathlib.Logic.Equiv.Sum
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.FinCases

open SimpleGraph KNRSKernels Finset
open scoped Classical
noncomputable section
namespace BipartiteCommon
variable {X A B V : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype V]

private def cross (A B : Type) : A × B ↪ Sym2 (A ⊕ B) where
  toFun p := s(Sum.inl p.1, Sum.inr p.2)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,_⟩
    · simp only [Sum.inl.injEq] at h₁
      simp only [Sum.inr.injEq] at h₂
      exact Prod.ext h₁ h₂
    · contradiction

private theorem bigBox (μ : FiniteProbability X) (W : SymmetricKernel X)
    (hn : ∀ x y, 0 ≤ W x y) (hm : μ.mean W = 1) :
    1 ≤ ∑ z : A ⊕ B → X, μ.assignmentMass z *
      ∏ e ∈ univ.map (cross A B), W.edgeValue z e := by
  apply le_trans (rectangle (A:=A) (B:=B) μ W hn hm)
  apply le_of_eq
  symm
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B X)
  intro z
  rw [prod_map, Fintype.prod_prod_type]
  unfold FiniteProbability.assignmentMass
  rw [Fintype.prod_sum_type]
  rfl

private theorem extendBox (G : SimpleGraph (A ⊕ B))
    (h : G.edgeFinset ⊆ univ.map (cross A B)) (hsize : Fintype.card A * Fintype.card B ≤ 121)
    (he : G.edgeFinset.card = 24)
    (μ : FiniteProbability X) (W : SymmetricKernel X)
    (hn : ∀ x y, 0 ≤ W x y) (hu : ∀ x y, W x y ≤ 4) (hm : μ.mean W = 1) :
    1 ≤ finiteDensity G μ W * 2^194 := by
  apply le_trans (bigBox (A:=A) (B:=B) μ W hn hm)
  rw [finiteDensity, Finset.sum_mul]
  rw [show (fun a b : A ⊕ B => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (A ⊕ B)) from Subsingleton.elim _ _]
  apply sum_le_sum
  intro z _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (μ.assignmentMass_nonneg z)
  let S := univ.map (cross A B) \ G.edgeFinset
  have hcard : S.card ≤ 97 := by
    unfold S
    rw [card_sdiff_of_subset h, card_map, card_univ, Fintype.card_prod, he]
    omega
  have hrest : (∏ e ∈ S, W.edgeValue z e) ≤ 2^194 := by
    calc
      _ ≤ ∏ _e ∈ S, (4:ℝ) := by
        apply Finset.prod_le_prod
        · exact fun e _ => W.edgeValue_nonneg hn z e
        · intro e _
          induction e using Sym2.inductionOn with
          | hf x y => exact hu _ _
      _ = 4^S.card := prod_const _
      _ ≤ (4:ℝ)^97 := pow_le_pow_right₀ (by norm_num) hcard
      _ = 2^194 := by norm_num
  rw [← Finset.prod_sdiff h, mul_comm (∏ e ∈ S, W.edgeValue z e)]
  exact mul_le_mul_of_nonneg_left hrest (prod_nonneg fun e _ => W.edgeValue_nonneg hn z e)

theorem completion (G : SimpleGraph V) (hb : G.IsBipartite)
    (hv : Fintype.card V = 22) (he : G.edgeSet.ncard = 24)
    (μ : FiniteProbability X) (W : SymmetricKernel X)
    (hn : ∀ x y, 0 ≤ W x y) (hu : ∀ x y, W x y ≤ 4) (hm : μ.mean W = 1) :
    1 ≤ finiteDensity G μ W * 2^194 := by
  obtain ⟨c⟩ := hb
  let p := fun v => c v = 0
  let L := { v : V // p v }
  let R := { v : V // ¬ p v }
  let e : L ⊕ R ≃ V := Equiv.sumCompl p
  let F := G.comap e.toEmbedding
  have iso : F ≃g G := SimpleGraph.Iso.comap e G
  have sub : F.edgeFinset ⊆ univ.map (cross L R) := by
    intro s hs
    induction s using Sym2.inductionOn with
    | hf u v =>
      have hneq : c (e u) ≠ c (e v) := c.valid (show G.Adj (e u) (e v) from
        (show F.Adj u v by simpa using hs))
      cases u with
      | inl a =>
        cases v with
        | inl b => exact (hneq (a.property.trans b.property.symm)).elim
        | inr b => exact mem_map.mpr ⟨(a,b),mem_univ _,rfl⟩
      | inr a =>
        cases v with
        | inl b => exact mem_map.mpr ⟨(b,a),mem_univ _,Sym2.eq_swap⟩
        | inr b =>
          have ha : (c (e (.inr a))).val ≠ 0 := fun h => a.property (Fin.ext h)
          have hb' : (c (e (.inr b))).val ≠ 0 := fun h => b.property (Fin.ext h)
          exact (hneq (Fin.ext (by omega))).elim
  have size : Fintype.card L * Fintype.card R ≤ 121 := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum,hv] at h
    nlinarith [sq_nonneg ((Fintype.card L : ℤ) - Fintype.card R)]
  have count : F.edgeFinset.card = 24 := by
    have h := Nat.card_congr iso.mapEdgeSet
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h
    exact (Set.ncard_eq_toFinset_card' F.edgeSet).symm.trans (h.trans he)
  rw [← finiteDensity_graphIso iso]
  exact extendBox F sub size count μ W hn hu hm

#print axioms completion
end BipartiteCommon
