import Support.Kernels.FiniteKernels
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

open SimpleGraph KNRSKernels Finset
open scoped Classical
noncomputable section
namespace BipartiteCommon

variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X]

private def left : Sym2 A ↪ Sym2 (A ⊕ B) :=
  ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
private def right : Sym2 B ↪ Sym2 (A ⊕ B) :=
  ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩

private theorem apart (G : SimpleGraph A) (H : SimpleGraph B) :
    Disjoint (G.edgeFinset.map (left (B := B))) (H.edgeFinset.map (right (A := A))) := by
  rw [Finset.disjoint_left]
  intro e he hh
  obtain ⟨f,_,rfl⟩ := Finset.mem_map.mp he
  obtain ⟨g,_,hg⟩ := Finset.mem_map.mp hh
  revert hg
  induction f using Sym2.inductionOn with
  | hf a b =>
    induction g using Sym2.inductionOn with
    | hf u v => simp [left, right]

private theorem edges (G : SimpleGraph A) (H : SimpleGraph B) :
    (G ⊕g H).edgeFinset = G.edgeFinset.map left ∪ H.edgeFinset.map right := by
  ext e
  induction e using Sym2.inductionOn with
  | hf a b =>
    rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
    constructor
    · cases a <;> cases b
      · rename_i a b
        exact fun h => Or.inl ⟨s(a,b), by simpa using h, rfl⟩
      · simp
      · simp
      · rename_i a b
        exact fun h => Or.inr ⟨s(a,b), by simpa using h, rfl⟩
    · rintro (⟨f,hf,he⟩ | ⟨f,hf,he⟩) <;> rw [← he] <;>
        induction f using Sym2.inductionOn <;> simpa [left,right] using hf

theorem card_sum (G : SimpleGraph A) (H : SimpleGraph B) :
    (G ⊕g H).edgeSet.ncard = G.edgeSet.ncard + H.edgeSet.ncard := by
  have hc (V : Type) [Fintype V] (F : SimpleGraph V) :
      F.edgeSet.ncard = F.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [hc, hc A, hc B, edges, card_union_of_disjoint (apart G H), card_map, card_map]

theorem density_sum (G : SimpleGraph A) (H : SimpleGraph B)
    (μ : FiniteProbability X) (W : SymmetricKernel X) :
    finiteDensity (G ⊕g H) μ W = finiteDensity G μ W * finiteDensity H μ W := by
  unfold finiteDensity
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let e : (A ⊕ B → X) ≃ (A → X) × (B → X) :=
    ⟨fun x => (x ∘ Sum.inl, x ∘ Sum.inr), fun p => Sum.elim p.1 p.2,
      by intro x; funext a; cases a <;> rfl, by intro p; rfl⟩
  rw [show (fun a b : A ⊕ B => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (A ⊕ B)) from Subsingleton.elim _ _]
  apply Fintype.sum_equiv e
  intro x
  have l (a : Sym2 A) : W.edgeValue x (left a) = W.edgeValue (x ∘ Sum.inl) a := by
    induction a using Sym2.inductionOn; rfl
  have r (a : Sym2 B) : W.edgeValue x (right a) = W.edgeValue (x ∘ Sum.inr) a := by
    induction a using Sym2.inductionOn; rfl
  rw [edges, prod_union (apart G H), prod_map, prod_map]
  simp only [l, r, FiniteProbability.assignmentMass, Fintype.prod_sum_type, e,
    Equiv.coe_fn_mk, Function.comp_apply]
  ring

/-- The copy count may be enormous. The proof is by induction with no graph expansion. -/
theorem repeatGraph (G : SimpleGraph A) (H : SimpleGraph B)
    (hg : G.IsBipartite) (hh : H.IsBipartite) (n : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (F : SimpleGraph V), F.IsBipartite ∧
      F.edgeSet.ncard = G.edgeSet.ncard + n * H.edgeSet.ncard ∧
      ∀ (Y : Type) [Fintype Y] (μ : FiniteProbability Y) (W : SymmetricKernel Y),
        finiteDensity F μ W = finiteDensity G μ W * finiteDensity H μ W ^ n := by
  induction n with
  | zero => exact ⟨A, inferInstance, G, hg, by simp, by intros; simp⟩
  | succ n ih =>
    obtain ⟨V,fi,F,hf,he,hd⟩ := ih
    letI := fi
    refine ⟨V ⊕ B, inferInstance, F ⊕g H, colorable_sum.mpr ⟨hf,hh⟩, ?_, ?_⟩
    · rw [card_sum, he, Nat.succ_mul, add_assoc]
    · intro Y _ μ W
      rw [density_sum, hd, pow_succ, mul_assoc]

#print axioms density_sum
#print axioms repeatGraph
end BipartiteCommon
