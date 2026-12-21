import BipartiteCommon.Powers

namespace BipartiteCommon
open KNRSKernels Finset
open scoped Classical
noncomputable section
variable {X V : Type} [Fintype X] [Fintype V] (μ : FiniteProbability X) (W : SymmetricKernel X)

def Four (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

theorem marginalTwo (a b : V) (hab : a ≠ b) (A : X → X → ℝ) :
    expect μ (fun f => A (f a) (f b)) = avg μ fun x => avg μ (A x) := by
  rw [resamplePair μ a b]
  simp only [Function.update_self,Function.update_of_ne hab,expect_const]

theorem disjoint (a b c d : V) (hs : Four a b c d) (A H : X → X → ℝ) :
    expect μ (fun f => A (f a) (f b) * H (f c) (f d)) =
      (avg μ fun x => avg μ (A x)) * (avg μ fun x => avg μ (H x)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hs
  rw [resamplePair μ a b]
  simp only [Function.update_self,Function.update_of_ne h1,Function.update_of_ne h2.symm,
    Function.update_of_ne h3.symm,Function.update_of_ne h4.symm,Function.update_of_ne h5.symm,
    avg_scaled,expect_mul,marginalTwo μ c d h6]

theorem separate (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (A : X → ℝ) (H : X → X → ℝ) :
    expect μ (fun f => A (f a) * H (f b) (f c)) =
      avg μ A * (avg μ fun x => avg μ (H x)) := by
  rw [integrateAt μ a]
  change expect μ (fun f => avg μ fun y => A (Function.update f a y a) *
    H (Function.update f a y b) (Function.update f a y c)) = _
  simp only [Function.update_self,Function.update_of_ne hab.symm,Function.update_of_ne hac.symm,
    avg_scaled,expect_mul,marginalTwo μ b c hbc]

theorem dropEnd (i : ℕ) (a b : V) (h : b ≠ a) (F : (V → X) → ℝ)
    (hi : ∀ f z, F (Function.update f a z) = F f) :
    expect μ (fun f => D μ W i (f b) (f a) * F f) =
    expect μ (fun f => R μ W i (f b) * F f) := by
  rw [integrateAt μ a]
  simp only [Function.update_self,Function.update_of_ne h,hi,← mul_assoc,← sum_mul]
  have hr (x : X) : (∑ y, μ.weight y * D μ W i x y) = R μ W i x := D_row μ W i x
  simp only [hr]

theorem twoEnds (i j : ℕ) (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (F : (V → X) → ℝ)
    (hi : ∀ f z, F (Function.update f a z) = F f)
    (hj : ∀ f z, F (Function.update f b z) = F f) :
    expect μ (fun f => D μ W i (f c) (f a) * (D μ W j (f d) (f b) * F f)) =
    expect μ (fun f => R μ W j (f d) * (R μ W i (f c) * F f)) := by
  rw [dropEnd μ W i a c hac.symm _ (by
    intro f z; simp only [Function.update_of_ne had.symm,Function.update_of_ne hab.symm,hi])]
  simp_rw [mul_left_comm (R μ W i _) (D μ W j _ _)]
  exact dropEnd μ W j b d hbd.symm _ (by
    intro f z; simp only [Function.update_of_ne hbc.symm,hj])

theorem triplePath (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i j k : ℕ)
    (he : i+j+k=9) :
    expect μ (fun f => path μ W i (f a) (f b) * path μ W j (f b) (f c) *
      path μ W k (f c) (f a)) = twelfth μ W := by
  rw [integrateAt μ b]
  have hp (x y : X) : (∑ z, μ.weight z * (path μ W i x z * path μ W j z y)) =
      path μ W (i+j+1) x y := congrFun (congrFun (joinPath μ W i j) x) y
  simp only [Function.update_self,Function.update_of_ne hab,Function.update_of_ne hbc.symm]
  have hi (x y : X) : (∑ z, μ.weight z * (path μ W i x z * path μ W j z y * path μ W k y x)) =
      path μ W (i+j+1) x y * path μ W k y x := by
    rw [← hp,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp only [hi]
  rw [marginalTwo μ a c hac (fun x y => path μ W (i+j+1) x y * path μ W k y x)]
  unfold twelfth
  apply congrArg (avg μ)
  funext x
  change compose μ (path μ W (i+j+1)) (path μ W k) x x = _
  rw [joinPath,show i+j+1+k+1=5+5+1 by omega,← joinPath]
  apply congrArg (avg μ)
  funext y
  rw [path_symm μ W 5 y x,path_six,sq]

#print axioms triplePath
end
end BipartiteCommon
