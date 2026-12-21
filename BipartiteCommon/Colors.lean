import Support.Kernels.FiniteKernels
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open KNRSKernels SimpleGraph Finset
open scoped Classical
noncomputable section
namespace BipartiteCommon
variable {V X : Type} [Fintype V] [Fintype X]

/-- The finite weighted formulation quantifies over all sizes and real weights. -/
def Common (G : SimpleGraph V) : Prop :=
  ∀ (Y : Type) [Fintype Y] (μ : FiniteProbability Y) (R B : SymmetricKernel Y),
    (∀ x y, 0 ≤ R x y) → (∀ x y, 0 ≤ B x y) → (∀ x y, R x y + B x y = 1) →
    2 ≤ 2 ^ G.edgeSet.ncard * (finiteDensity G μ R + finiteDensity G μ B)

def Dense (G : SimpleGraph V) : Prop :=
  ∀ (Y : Type) [Fintype Y] (μ : FiniteProbability Y) (W : SymmetricKernel Y),
    (∀ x y, 0 ≤ W x y) → (∀ x y, W x y ≤ 4) → μ.mean W = 1 →
    1 ≤ finiteDensity G μ W

theorem mean_pair (μ : FiniteProbability X) (R B : SymmetricKernel X)
    (h : ∀ x y, R x y + B x y = 1) : μ.mean R + μ.mean B = 1 := by
  calc
    _ = μ.mean (.const 1) := by
      simp only [FiniteProbability.mean, ← sum_add_distrib, ← mul_add, h,
        SymmetricKernel.const_apply]
    _ = 1 := μ.mean_const _

private theorem large (m : ℕ) (hm : 2 ≤ m) (p a : ℝ) (hp : 3/4 ≤ p) (ha : p^m ≤ a) :
    2 ≤ 2^m * a := by
  have he : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 2*p-1 by linarith) m
  rw [show 1 + (2*p-1) = 2*p by ring, mul_pow] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ 2^m by positivity))
  nlinarith

theorem twoColors (m : ℕ) (hm : 2 ≤ m) (p q a b : ℝ)
    (hp : 0 ≤ p) (_hq : 0 ≤ q) (he : p+q=1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (red : 1/4 ≤ p → p^m ≤ a) (blue : 1/4 ≤ q → q^m ≤ b) :
    2 ≤ 2^m*(a+b) := by
  have hw : (0:ℝ) ≤ 2^m := by positivity
  by_cases hr : 1/4 ≤ p
  · by_cases hs : 1/4 ≤ q
    · have u := one_add_mul_le_pow (show (-2:ℝ) ≤ 2*p-1 by linarith) m
      have v := one_add_mul_le_pow (show (-2:ℝ) ≤ 2*q-1 by linarith) m
      rw [show 1 + (2*p-1) = 2*p by ring, mul_pow] at u
      rw [show 1 + (2*q-1) = 2*q by ring, mul_pow] at v
      apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (red hr) (blue hs)) hw)
      linarith [congrArg (fun r : ℝ => (m : ℝ) * r) he]
    · exact (large m hm p a (by linarith) (red hr)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) hw)
  · exact (large m hm q b (by linarith) (blue (by linarith))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) hw)

theorem normalize {G : SimpleGraph V} (hd : Dense G) (μ : FiniteProbability X)
    (W : SymmetricKernel X) (hn : ∀ x y, 0 ≤ W x y) (hu : ∀ x y, W x y ≤ 1)
    (hp : 1/4 ≤ μ.mean W) : μ.mean W ^ G.edgeSet.ncard ≤ finiteDensity G μ W := by
  let p := μ.mean W
  have hpos : 0 < p := by dsimp [p]; linarith
  have hmean : μ.mean (W.scale p⁻¹) = 1 := by
    calc
      _ = p⁻¹ * μ.mean W := by
        simp only [FiniteProbability.mean, SymmetricKernel.scale_apply, mul_sum]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        ring
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have scaled := hd X μ (W.scale p⁻¹) (fun x y => mul_nonneg (inv_nonneg.mpr hpos.le) (hn x y))
    (fun x y => by
      rw [SymmetricKernel.scale_apply, inv_mul_le_iff₀ hpos]
      dsimp [p]
      linarith [hu x y]) hmean
  rw [finiteDensity_scale, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hpos _), one_mul] at scaled
  exact scaled

theorem fromDense {G : SimpleGraph V} (hd : Dense G) (he : 2 ≤ G.edgeSet.ncard) : Common G := by
  intro Y _ μ R B hr hb hs
  exact twoColors _ he _ _ _ _ (μ.mean_nonneg R hr) (μ.mean_nonneg B hb) (mean_pair μ R B hs)
    (finiteDensity_nonneg G μ R hr) (finiteDensity_nonneg G μ B hb)
    (normalize hd μ R hr (fun x y => by linarith [hs x y,hb x y]))
    (normalize hd μ B hb (fun x y => by linarith [hs x y,hr x y]))

/-- Apply Bernoulli’s inequality to the two density bounds. -/
theorem productBound (a x D M : ℝ) (n : ℕ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hD : 0 ≤ D)
    (expansion : 1 ≤ a+D*x) (completion : 1 ≤ a*M) (count : (D+1)*M ≤ (n:ℝ)) :
    1+x ≤ a*(1+x)^n := by
  have h1 := mul_le_mul_of_nonneg_left completion (show 0 ≤ D+1 by linarith)
  have h2 := mul_le_mul_of_nonneg_left count ha
  have h3 := mul_le_mul_of_nonneg_right (show D+1 ≤ a*n by linarith) hx
  have h4 := mul_le_mul_of_nonneg_left (one_add_mul_le_pow (show (-2:ℝ) ≤ x by linarith) n) ha
  linarith

#print axioms fromDense
#print axioms productBound
end BipartiteCommon
