import BipartiteCommon.Leaves

namespace BipartiteCommon
open KNRSKernels Finset
noncomputable section
variable {X : Type} [Fintype X]

def avg (μ : FiniteProbability X) (f : X → ℝ) := ∑ x, μ.weight x * f x
def op (μ : FiniteProbability X) (W : SymmetricKernel X) (f : X → ℝ) (x : X) :=
  avg μ fun y => W x y * f y
def dot (μ : FiniteProbability X) (f g : X → ℝ) := avg μ fun x => f x * g x
def one (X : Type) : X → ℝ := fun _ => 1
def third (μ : FiniteProbability X) (W : SymmetricKernel X) (x y : X) :=
  avg μ fun u => avg μ fun v => W x u * W u v * W v y
def halfWalk (μ : FiniteProbability X) (W : SymmetricKernel X) (s t : X) :=
  avg μ fun x => third μ W x s * third μ W x t
def twelfth (μ : FiniteProbability X) (W : SymmetricKernel X) :=
  avg μ fun s => avg μ fun t => (halfWalk μ W s t)^2

theorem interchange (μ : FiniteProbability X) (f : X → X → ℝ) :
    avg μ (fun x => avg μ (f x)) = avg μ (fun y => avg μ fun x => f x y) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

theorem avg_mul (μ : FiniteProbability X) (f : X → ℝ) (a : ℝ) :
    avg μ (fun x => a * f x) = a * avg μ f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem avg_scaled (μ : FiniteProbability X) (f : X → ℝ) (a : ℝ) :
    avg μ (fun x => f x * a) = avg μ f * a := by
  simp only [avg,sum_mul,mul_assoc]

theorem adjoint (μ : FiniteProbability X) (W : SymmetricKernel X) (f g : X → ℝ) :
    dot μ (op μ W f) g = dot μ f (op μ W g) := by
  unfold dot op avg
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [W.symm y x]
  ring

theorem sqDiff (μ : FiniteProbability X) (f g : X → ℝ) :
    0 ≤ dot μ f f - 2*dot μ f g + dot μ g g := by
  unfold dot avg
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_nonneg
  intro x _
  nlinarith [mul_nonneg (μ.nonneg x) (sq_nonneg (f x-g x))]

theorem walkLower (μ : FiniteProbability X) (W : SymmetricKernel X) (hm : μ.mean W = 1) :
    1 + 3 * variance μ W ≤ dot μ (op μ W (op μ W (op μ W (one X))))
        (op μ W (op μ W (op μ W (one X)))) := by
  let d := op μ W (one X)
  let e := op μ W d
  let h := op μ W e
  have h0 : dot μ (one X) (one X) = 1 := by simp [dot,avg,one,μ.total]
  have h1 : dot μ d (one X) = 1 := by
    rw [← hm]
    simp only [dot,d,op,avg,one,mul_one,mul_sum,FiniteProbability.mean,mul_assoc]
  have h2 : dot μ e (one X) = dot μ d d := adjoint μ W d _
  have h3 : dot μ h d = dot μ e e := adjoint μ W e _
  have hd (x : X) : bias μ W x = d x - 1 := by
    simp only [bias,d,op,avg,one,mul_one,mul_sub,sum_sub_distrib,μ.total]
    congr 1
    apply sum_congr rfl
    intro y _
    rw [W.symm y x]
  have hv : variance μ W = dot μ d d - 2*dot μ d (one X) + dot μ (one X) (one X) := by
    unfold variance dot avg
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [hd]
    simp only [one]
    ring
  change _ ≤ dot μ h h
  linarith [sqDiff μ h d,sqDiff μ e (one X)]

theorem rowThird (μ : FiniteProbability X) (W : SymmetricKernel X) (x : X) :
    avg μ (third μ W x) = op μ W (op μ W (op μ W (one X))) x := by
  unfold third op
  rw [interchange μ (fun y u => avg μ fun v => W x u * W u v * W v y)]
  apply congrArg (avg μ)
  funext u
  rw [interchange μ (fun y v => W x u * W u v * W v y)]
  simp only [one, mul_one,mul_assoc,avg_mul]

theorem averageHalf (μ : FiniteProbability X) (W : SymmetricKernel X) :
    (avg μ fun s => avg μ (halfWalk μ W s)) =
      dot μ (op μ W (op μ W (op μ W (one X)))) (op μ W (op μ W (op μ W (one X)))) := by
  unfold halfWalk
  have hi (s : X) : (avg μ fun t => avg μ fun x => third μ W x s * third μ W x t) =
      avg μ fun x => third μ W x s * avg μ (third μ W x) := by
    rw [interchange μ (fun t x => third μ W x s * third μ W x t)]
    simp only [avg_mul]
  simp only [hi]
  rw [interchange μ (fun s x => third μ W x s * avg μ (third μ W x))]
  simp only [avg_scaled,rowThird,dot]

theorem varianceControl (μ : FiniteProbability X) (W : SymmetricKernel X) (hm : μ.mean W = 1) :
    6*variance μ W ≤ twelfth μ W - 1 := by
  have h (f : X → ℝ) : 2 * avg μ f - 1 ≤ avg μ (fun t => (f t)^2) := by
    have hs := sqDiff μ f (one X)
    simp only [dot,one,avg,mul_one,μ.total] at hs
    simp only [avg,sq]
    linarith
  have hl : 2 * avg μ (fun s => avg μ (halfWalk μ W s)) - 1 ≤ twelfth μ W := by
    calc
      _ = avg μ (fun s => 2 * avg μ (halfWalk μ W s) - 1) := by
        simp only [avg,mul_sub,mul_one,sum_sub_distrib,μ.total,mul_sum]
        congr 1
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ _ := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h _) (μ.nonneg s)
  rw [averageHalf] at hl
  linarith [walkLower μ W hm]

#print axioms varianceControl
end
end BipartiteCommon
