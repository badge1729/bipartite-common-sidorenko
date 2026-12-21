import BipartiteCommon.Colors
import Support.Kernels.GraphIsomorphism

open SimpleGraph KNRSKernels Finset
open scoped Classical
noncomputable section
namespace BipartiteCommon
variable {X A B V : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype V]

/-- A one-sided Jensen inequality at 1, sufficient for the rectangle count. -/
theorem powerAverage (μ : FiniteProbability X) (f : X → ℝ) (n : ℕ)
    (hf : ∀ x, 0 ≤ f x) (h : 1 ≤ ∑ x, μ.weight x * f x) :
    1 ≤ ∑ x, μ.weight x * f x ^ n := by
  have h1 : 0 ≤ (n : ℝ) * ((∑ x, μ.weight x * f x)-1) :=
    mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h)
  calc
    1 ≤ 1 + (n : ℝ) * ((∑ x, μ.weight x * f x)-1) := le_add_of_nonneg_right h1
    _ = ∑ x, μ.weight x * (1 + n * (f x - 1)) := by
      simp_rw [show ∀ x, μ.weight x * (1 + n * (f x - 1)) =
        μ.weight x + (n:ℝ) * (μ.weight x * f x) - (n:ℝ)*μ.weight x from fun x => by ring]
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,μ.total]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
      have hx := one_add_mul_le_pow (show (-2:ℝ) ≤ f x - 1 by linarith [hf x]) n
      rwa [show 1+(f x-1)=f x by ring] at hx

def tupleLaw (A : Type) [Fintype A] (μ : FiniteProbability X) : FiniteProbability (A → X) :=
  ⟨μ.assignmentMass,μ.assignmentMass_nonneg,μ.sum_assignmentMass⟩

theorem independent (μ : FiniteProbability X) (f : A → X → ℝ) :
    (∑ x : A → X, μ.assignmentMass x * ∏ a, f a (x a)) =
      ∏ a, ∑ y, μ.weight y * f a y := by
  simp only [FiniteProbability.assignmentMass, ← prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem rectangle (μ : FiniteProbability X) (W : SymmetricKernel X)
    (hn : ∀ x y, 0 ≤ W x y) (hm : μ.mean W = 1) :
    1 ≤ ∑ x : A → X, ∑ y : B → X,
      (μ.assignmentMass x * μ.assignmentMass y) * ∏ i, ∏ j, W (x i) (y j) := by
  let f := fun x : A → X => ∑ z, μ.weight z * ∏ i, W (x i) z
  have hp : ∀ x, 0 ≤ f x := fun x => sum_nonneg fun z _ =>
    mul_nonneg (μ.nonneg z) (prod_nonneg fun _ _ => hn _ _)
  have he : 1 ≤ ∑ x, μ.assignmentMass x * f x := by
    dsimp [f]
    simp only [mul_sum]
    rw [sum_comm]
    let d := fun z => ∑ w, μ.weight w * W w z
    have hd : 1 ≤ ∑ z, μ.weight z * d z := by
      dsimp [d]
      simp only [mul_sum]
      rw [sum_comm]
      apply le_trans hm.ge
      unfold FiniteProbability.mean
      apply le_of_eq
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro z _
      ring
    apply le_trans (powerAverage μ d (Fintype.card A)
      (fun z => sum_nonneg fun w _ => mul_nonneg (μ.nonneg w) (hn _ _)) hd)
    apply le_of_eq
    apply sum_congr rfl
    intro z _
    have ht := independent μ (fun (_ : A) w => W w z)
    rw [prod_const,card_univ] at ht
    dsimp [d]
    rw [← ht,mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  apply le_trans (powerAverage (tupleLaw A μ) f (Fintype.card B) hp he)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  have ht := independent μ (fun (_ : B) z => ∏ i, W (x i) z)
  rw [prod_const,card_univ] at ht
  change μ.assignmentMass x * (∑ z, μ.weight z * ∏ i, W (x i) z) ^ Fintype.card B = _
  rw [← ht,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [mul_assoc, prod_comm (f := fun j i => W (x i) (y j))]

end BipartiteCommon
