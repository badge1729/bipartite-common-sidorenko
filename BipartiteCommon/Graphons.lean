import BipartiteCommon.Sampling
open KNRSKernels KNRSCounts MeasureTheory Finset Filter
open scoped Classical Topology
noncomputable section
namespace BipartiteCommon
variable {V : Type} [Fintype V]
local notation "U" => unitInterval

def blue (W : SymmetricKernel U) : SymmetricKernel U where
  val x y := 1 - W x y
  symm x y := by rw [W.symm x y]

def clip (W : SymmetricKernel U) : SymmetricKernel U where
  val x y := max 0 (min (W x y) 1)
  symm x y := by rw [W.symm x y]

theorem blue_valid {W : SymmetricKernel U} (h : IsGraphon W) : IsGraphon (blue W) := by
  refine ⟨aestronglyMeasurable_const.sub h.aestronglyMeasurable,?_⟩
  filter_upwards [h.bounds] with x hx
  exact ⟨sub_nonneg.mpr hx.2, sub_le_self 1 hx.1⟩

def GraphonCommon (G : SimpleGraph V) : Prop :=
  ∀ W : SymmetricKernel U, IsGraphon W →
    2 ≤ 2 ^ G.edgeSet.ncard * (kernelDensity G volume W + kernelDensity G volume (blue W))

variable (G : SimpleGraph V)

theorem sample_common (hc : Common G) (I : Type) [Fintype I] [Nonempty I]
    (W : SymmetricKernel U) (hw : IsGraphon W) (hr : ∀ x y, 0 ≤ W x y ∧ W x y ≤ 1) :
    2 ≤ 2 ^ G.edgeSet.ncard * (embeddingFraction V I *
      (kernelDensity G volume W + kernelDensity G volume (blue W)) +
      2 * (1 - embeddingFraction V I)) := by
  have hb (x y : U) : 0 ≤ blue W x y ∧ blue W x y ≤ 1 :=
    ⟨sub_nonneg.mpr (hr x y).2,sub_le_self 1 (hr x y).1⟩
  have hpt (x : I → U) : 2 ≤ 2 ^ G.edgeSet.ncard * (injectivePart G W x +
      injectivePart G (blue W) x + 2 * (1-embeddingFraction V I)) := by
    have h := hc I FiniteProbability.uniform (onSample W x) (onSample (blue W) x)
      (fun a b => (hr _ _).1) (fun a b => (hb _ _).1) (fun a b => by
        change W (x a) (x b) + (1-W (x a) (x b)) = 1
        ring)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [collision G W hr x,collision G (blue W) hb x]
  obtain ⟨ir,er⟩ := sample_integral G I W hw
  obtain ⟨ib,eb⟩ := sample_integral G I (blue W) (blue_valid hw)
  have h := integral_mono (μ := productLaw I) (integrable_const (2:ℝ))
    (((ir.add ib).add (integrable_const (2 * (1-embeddingFraction V I)))).const_mul
      ((2:ℝ) ^ G.edgeSet.ncard)) hpt
  have hir : Integrable (fun x : I → U => injectivePart G W x +
      injectivePart G (blue W) x) (productLaw I) := ir.add ib
  simp only [Pi.add_apply,integral_const_mul,integral_const,probReal_univ,one_smul] at h
  rw [integral_add hir (integrable_const _),integral_add ir ib,er,eb] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  rw [mul_add (embeddingFraction V I)]
  exact h

theorem graphons (hc : Common G) : GraphonCommon G := by
  intro W hw
  have hr (x y : U) : 0 ≤ clip W x y ∧ clip W x y ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  have he : (fun z : U × U => W z.1 z.2) =ᵐ[volume.prod volume] fun z => clip W z.1 z.2 := by
    filter_upwards [hw.bounds] with z hz
    simp only [clip,min_eq_left hz.2,max_eq_right hz.1]
  have he' : (fun z : U × U => blue W z.1 z.2) =ᵐ[volume.prod volume] fun z => blue (clip W) z.1 z.2 :=
    he.mono fun _ hz => congrArg (fun t : ℝ => 1-t) hz
  rw [kernelDensity_congr_ae G volume W (clip W) he,
      kernelDensity_congr_ae G volume (blue W) (blue (clip W)) he']
  have hv : IsGraphon (clip W) :=
    ⟨hw.aestronglyMeasurable.congr he,Eventually.of_forall fun _ => hr _ _⟩
  let s := kernelDensity G volume (clip W) + kernelDensity G volume (blue (clip W))
  have ht := tendsto_embeddingFraction V
  have hl : Tendsto (fun n : ℕ => (2:ℝ)^G.edgeSet.ncard *
      (embeddingFraction V (Fin (n+1)) * s + 2 * (1-embeddingFraction V (Fin (n+1)))))
      atTop (𝓝 (2^G.edgeSet.ncard * (1 * s + 2 * (1-1)))) :=
    ((ht.mul_const s).add ((ht.const_sub 1).const_mul 2)).const_mul _
  simp only [one_mul,sub_self,mul_zero,add_zero] at hl
  exact ge_of_tendsto hl (Eventually.of_forall fun n =>
    sample_common G hc (Fin (n+1)) (clip W) hv hr)

#print axioms graphons
end BipartiteCommon
