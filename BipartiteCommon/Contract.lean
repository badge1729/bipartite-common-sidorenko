import BipartiteCommon.Six
import BipartiteCommon.Face
import Projects.HG.KNRS.PathIntegration

open KNRSKernels HG.KNRS HG.KNRS.Tetra.Family Finset
noncomputable section
namespace BipartiteCommon
local instance : Layout := spec
variable {X : Type} [Fintype X] (μ : FiniteProbability X) (W : SymmetricKernel X)

theorem power_path (n : ℕ) : kernelPower μ W (n+1) = path μ W n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [kernelPower,ih]; rfl

theorem contract_base :
    finiteDensity base μ W = six μ W := by
  rw [Ends.integrate μ W (family_simple (L := spec))]
  unfold Ends.contract six expect
  apply sum_congr rfl
  intro f _
  congr 1
  simp only [power_path,Tetra.Link,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  simp only [mul_assoc]
  rfl

theorem base_estimate (hn : ∀ x y, 0 ≤ W x y) (hu : ∀ x y, W x y ≤ 4)
    (hm : μ.mean W = 1) :
    1 ≤ finiteDensity base μ W + 2^85 * (finiteDensity face μ W - 1) := by
  rw [contract_base,faceWalk]
  exact six_bound μ W hm fun x y => by rw [abs_of_nonneg (hn x y)]; exact hu x y

#print axioms contract_base
#print axioms base_estimate
end BipartiteCommon
