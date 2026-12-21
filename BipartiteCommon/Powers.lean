import BipartiteCommon.Average

/- A positive-length path. The index is the number of internal vertices. -/
namespace BipartiteCommon
open KNRSKernels Finset
noncomputable section
variable {X : Type} [Fintype X] (μ : FiniteProbability X) (W : SymmetricKernel X)

def compose (A B : X → X → ℝ) (x y : X) := avg μ fun z => A x z * B z y

def path : ℕ → X → X → ℝ
  | 0 => W
  | n+1 => compose μ W (path n)

def row (n : ℕ) (x : X) := avg μ fun y => path μ W n x y
def R (n : ℕ) (x : X) := row μ W n x - 1
def D (n : ℕ) (x y : X) := path μ W n x y - 1
def B (n : ℕ) (x y : X) := path μ W n x y - row μ W n x
def err (n : ℕ) := avg μ fun x => R μ W n x ^ 2
def proj (n : ℕ) := energy μ (B μ W n)
def cost (n : ℕ) := energy μ (D μ W n)

theorem compose_assoc (A B' C : X → X → ℝ) :
    compose μ (compose μ A B') C = compose μ A (compose μ B' C) := by
  funext x y
  simp only [compose,avg,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem joinPath (i j : ℕ) :
    compose μ (path μ W i) (path μ W j) = path μ W (i+j+1) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add,path,compose_assoc,ih]; rfl

theorem path_symm (n : ℕ) (x y : X) : path μ W n x y = path μ W n y x := by
  induction n generalizing x y with
  | zero => exact W.symm x y
  | succ n ih =>
    rw [show path μ W (n+1) x y = compose μ (path μ W n) (path μ W 0) x y by
          rw [joinPath,Nat.add_zero],show path μ W (n+1) = compose μ W (path μ W n) from rfl]
    apply congrArg (avg μ)
    funext z
    rw [ih x z, path,W.symm z y,mul_comm]

theorem D_symm (n : ℕ) (x y : X) : D μ W n x y = D μ W n y x := by
  unfold D
  rw [path_symm μ W n x y]

theorem path_three : path μ W 2 = third μ W := by
  funext x y
  simp only [path,compose,third,mul_assoc,avg_mul]

theorem path_six : path μ W 5 = halfWalk μ W := by
  rw [show 5 = 2 + 2 + 1 from rfl, ← joinPath]
  funext s t
  unfold compose halfWalk
  apply congrArg (avg μ)
  funext x
  rw [path_symm μ W 2 s x,path_three]

theorem row_next (n : ℕ) : row μ W (n+1) = op μ W (row μ W n) := by
  funext x
  unfold row
  rw [path]
  unfold compose
  rw [interchange μ (fun y z => W x z * path μ W n z y)]
  simp only [op,avg_mul]

theorem R_zero (x : X) : R μ W 0 x = bias μ W x := by
  simp only [R,row,path,bias,avg,mul_sub,mul_one,sum_sub_distrib,μ.total]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [W.symm y x]

theorem R_next (n : ℕ) (x : X) :
    R μ W (n+1) x = op μ W (R μ W n) x + R μ W 0 x := by
  simp only [R,row_next,op,mul_sub,mul_one,avg_sub]
  change _ = _ - avg μ (W x) + (avg μ (W x)-1)
  ring

theorem B_next (n : ℕ) : B μ W (n+1) = compose μ W (B μ W n) := by
  funext x y
  simp only [B, row_next,path,compose,op,mul_sub,avg_sub]

theorem D_row (n : ℕ) (x : X) :
    avg μ (D μ W n x) = R μ W n x := by
  unfold D
  rw [avg_sub,avg_const]
  rfl

theorem decompose (n : ℕ) : cost μ W n = proj μ W n + err μ W n := by
  unfold cost proj energy err
  rw [← avg_add]
  apply congrArg (avg μ)
  funext x
  have hi (y : X) : D μ W n x y ^ 2 =
      B μ W n x y ^ 2 + 2*R μ W n x * D μ W n x y - R μ W n x ^ 2 := by
    unfold B D R; ring
  simp only [hi,avg_sub,avg_add,avg_mul,avg_const,D_row]
  ring

theorem err_pos (n : ℕ) : 0 ≤ err μ W n := avg_pos μ fun _ => sq_nonneg _
theorem cost_pos (n : ℕ) : 0 ≤ cost μ W n := energy_pos μ _
theorem proj_pos (n : ℕ) : 0 ≤ proj μ W n := energy_pos μ _

theorem costSix (hm : μ.mean W = 1) : cost μ W 5 ≤ twelfth μ W - 1 := by
  have h : cost μ W 5 = twelfth μ W - 2 * (avg μ fun s => avg μ (halfWalk μ W s)) + 1 := by
    have he (x y : X) : D μ W 5 x y ^ 2 =
        halfWalk μ W x y ^ 2 - 2 * halfWalk μ W x y + 1 := by
      unfold D; rw [path_six]; ring
    simp only [cost,energy,he,avg_add,avg_sub,avg_mul,avg_const,twelfth]
  rw [h,averageHalf]
  have hv : 0 ≤ variance μ W :=
    sum_nonneg fun t _ => mul_nonneg (μ.nonneg t) (sq_nonneg _)
  linarith [walkLower μ W hm]

#print axioms costSix
end
end BipartiteCommon
