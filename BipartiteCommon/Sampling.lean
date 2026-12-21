import BipartiteCommon.Colors
import Support.Kernels.Graphons
import Support.Kernels.KernelDensityBounds
import Support.Kernels.FiniteSymmetries
import Support.Sampling.InjectiveHomDensity

/- Injections have exactly the right integral. All other maps together cost
   at most the collision probability, independent of kernel values. -/
open KNRSKernels KNRSCounts MeasureTheory Finset Filter
open scoped Classical Topology
noncomputable section
namespace BipartiteCommon

variable {V I : Type} [Fintype V] [Fintype I]
local notation "U" => unitInterval
def productLaw (I : Type) [Fintype I] : Measure (I → U) :=
  Measure.pi fun _ : I => (volume : Measure U)

instance probability (I : Type) [Fintype I] : IsProbabilityMeasure (productLaw I) := by
  unfold productLaw; infer_instance

theorem sample_preserving (e : V ↪ I) :
    MeasurePreserving (fun x : I → U => x ∘ e) (productLaw I) (productLaw V) := by
  have hm : Measurable (fun x : I → U => x ∘ e) :=
    measurable_pi_lambda _ fun v => measurable_pi_apply (e v)
  refine ⟨hm,?_⟩
  unfold productLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : I → Set U := Function.extend e s (fun _ => Set.univ)
  have ht (v : V) : t (e v) = s v := e.injective.extend_apply s _ v
  have hp : (fun x : I → U => x ∘ e) ⁻¹' Set.univ.pi s =
      (↑(univ.map e) : Set I).pi t := by
    ext x
    constructor
    · intro hx i hi
      obtain ⟨v,_,rfl⟩ := mem_map.mp hi
      rw [ht]
      exact hx v (Set.mem_univ v)
    · intro hx v _
      rw [← ht]
      exact hx (e v) (mem_map.mpr ⟨v,mem_univ _,rfl⟩)
  rw [hp, Measure.pi_pi_finset, prod_map]
  simp only [ht]

variable (G : SimpleGraph V)

def edgeProd (W : SymmetricKernel U) (x : V → U) :=
  ∏ e ∈ G.edgeFinset, W.edgeValue x e

def onSample (W : SymmetricKernel U) (x : I → U) : SymmetricKernel I where
  val a b := W (x a) (x b)
  symm a b := W.symm (x a) (x b)

def injectivePart (W : SymmetricKernel U) (x : I → U) :=
  (∑ e : V ↪ I, edgeProd G W (x ∘ e)) / (Fintype.card I : ℝ) ^ Fintype.card V

theorem collision [Nonempty I] (W : SymmetricKernel U)
    (hw : ∀ x y, 0 ≤ W x y ∧ W x y ≤ 1) (x : I → U) :
    finiteDensity G FiniteProbability.uniform (onSample W x) ≤
      injectivePart G W x + (1-embeddingFraction V I) := by
  have h0 (f : V → I) (e : Sym2 V) :
      0 ≤ W.edgeValue (x ∘ f) e ∧ W.edgeValue (x ∘ f) e ≤ 1 := by
    induction e using Sym2.inductionOn with
    | hf a b => exact hw _ _
  have hb := (sum_assignment_sub_embedding_bounds (fun f : V → I => edgeProd G W (x ∘ f))
    (fun f => prod_nonneg fun e _ => (h0 f e).1)
    (fun f => prod_le_one (fun e _ => (h0 f e).1) (fun e _ => (h0 f e).2))).2
  have hd : 0 < (Fintype.card I : ℝ) ^ Fintype.card V :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have eq : finiteDensity G FiniteProbability.uniform (onSample W x) =
      (∑ f : V → I, edgeProd G W (x ∘ f)) / (Fintype.card I : ℝ)^Fintype.card V := by
    simp only [finiteDensity,FiniteProbability.assignmentMass,FiniteProbability.uniform_weight,
      prod_const,card_univ,inv_pow,← mul_sum,div_eq_inv_mul]
    congr 1
  rw [eq,injectivePart,embeddingFraction,← sub_le_iff_le_add',← sub_div]
  conv_rhs => rw [← div_self hd.ne',← sub_div]
  apply div_le_div_of_nonneg_right _ hd.le
  simpa only [Fintype.card_fun,Nat.cast_pow] using hb

theorem sample_integral (I : Type) [Fintype I] (W : SymmetricKernel U) (h : IsGraphon W) :
    Integrable (injectivePart G W) (productLaw I) ∧
    (∫ x, injectivePart G W x ∂productLaw I) =
      embeddingFraction V I * kernelDensity G volume W := by
  have he : Integrable (edgeProd G W) (productLaw V) :=
    integrable_edgeProduct G volume W h.aestronglyMeasurable 1
      (h.bounds.mono fun _ hz => by rw [abs_of_nonneg hz.1]; exact hz.2)
  have hi (e : V ↪ I) : Integrable (fun x => edgeProd G W (x ∘ e)) (productLaw I) :=
    ((sample_preserving e).integrable_comp he.aestronglyMeasurable).mpr he
  have ha (e : V ↪ I) : (∫ x, edgeProd G W (x ∘ e) ∂productLaw I) =
      kernelDensity G volume W := by
    have hm := sample_preserving e
    have hf : AEStronglyMeasurable (edgeProd G W)
        ((productLaw I).map (fun x : I → U => x ∘ e)) := by
      rw [hm.map_eq]; exact he.aestronglyMeasurable
    rw [← integral_map hm.measurable.aemeasurable hf,hm.map_eq]
    rfl
  constructor
  · exact (integrable_finsetSum _ (fun e _ => hi e)).div_const _
  · unfold injectivePart
    rw [integral_div,integral_finsetSum _ (fun e _ => hi e)]
    simp only [ha,sum_const,card_univ,nsmul_eq_mul,embeddingFraction]
    ring

#print axioms sample_integral
#print axioms collision
end BipartiteCommon
