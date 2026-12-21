import BipartiteCommon.Bounds
import BipartiteCommon.Corners
namespace BipartiteCommon
open KNRSKernels Finset
open scoped Classical
noncomputable section
variable {X V : Type} [Fintype X] [Fintype V] (μ : FiniteProbability X) (W : SymmetricKernel X)

def loss := 2^71 * excess μ W

theorem mixed_bound (hm : μ.mean W = 1) (A H F : (V → X) → ℝ)
    (hf : ∀ f, |F f| ≤ 2^22)
    (hs : (expect μ fun f => (A f)^2) * (expect μ fun f => (H f)^2) ≤
      (2^48 * excess μ W)^2) :
    -loss μ W ≤ expect μ (fun f => A f * (H f * F f)) := by
  have ht : (expect μ fun f => (H f * F f)^2) ≤
      2^44 * (expect μ fun f => (H f)^2) := by
    rw [← expect_mul]
    apply expect_le
    intro f
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (F f),hf f,abs_nonneg (F f)])
      (sq_nonneg _)
  have hc := (expect_cs μ A (fun f => H f * F f)).trans
    (mul_le_mul_of_nonneg_left ht (expect_pos μ fun _ => sq_nonneg _))
  have hm' : 0 ≤ loss μ W := mul_nonneg (by norm_num) (excess_pos μ W hm)
  have he : (expect μ (fun f => A f * (H f * F f)))^2 ≤ (loss μ W)^2 := by
    unfold loss
    linarith [mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2^44),
      sq_nonneg (excess μ W)]
  nlinarith

theorem err_small (hm : μ.mean W = 1) (h : ∀ x y, |W x y| ≤ 4) {i : ℕ} (hi : i ≤ 4) :
    err μ W i ≤ 2^48 * excess μ W := by
  unfold excess
  linarith [err_bound μ W h hi,varianceControl μ W hm,var_nonneg μ W]

theorem small_single (hm : μ.mean W = 1) (h : ∀ x y, |W x y| ≤ 4)
    (i : ℕ) (hi : i ≤ 4) (a b : V) (hab : a ≠ b) :
    expect μ (fun f => D μ W i (f a) (f b)) ≤ loss μ W := by
  rw [marginalTwo μ a b hab]
  simp only [D_row,loss]
  linarith [mean_bound μ W hm h hi,excess_pos μ W hm]

theorem twin (i : ℕ) (a b c d : V) (hs : Four a b c d) :
    0 ≤ expect μ (fun f => D μ W i (f a) (f b) * D μ W i (f c) (f d)) := by
  rw [disjoint μ a b c d hs]
  exact mul_self_nonneg _

theorem small_tree (hm : μ.mean W = 1) (h : ∀ x y, |W x y| ≤ 4)
    (i j k : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) (hk : k ≤ 4) (a b c d e g : V)
    (hs : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ a ≠ e ∧ a ≠ g ∧ b ≠ e ∧ b ≠ g) :
    -loss μ W ≤ expect μ (fun f => D μ W i (f c) (f a) *
      (D μ W j (f d) (f b) * D μ W k (f e) (f g))) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hs
  rw [twoEnds μ W i j a b c d h1 h2 h3 h4 h5 (fun f => D μ W k (f e) (f g))
    (by intro f z; simp only [Function.update_of_ne h6.symm,Function.update_of_ne h7.symm])
    (by intro f z; simp only [Function.update_of_ne h8.symm,Function.update_of_ne h9.symm])]
  apply mixed_bound μ W hm (fun f => R μ W j (f d)) (fun f => R μ W i (f c))
    (fun f => D μ W k (f e) (f g)) (fun f => (D_bound μ W h hk _ _).trans (by norm_num))
  rw [marginal μ d (fun x => R μ W j x ^ 2),marginal μ c (fun x => R μ W i x ^ 2),sq (2^48 * excess μ W)]
  exact mul_le_mul (err_small μ W hm h hj) (err_small μ W hm h hi) (err_pos μ W _)
    (mul_nonneg (by norm_num) (excess_pos μ W hm))

theorem small_tail (hm : μ.mean W = 1) (h : ∀ x y, |W x y| ≤ 4)
    (i j k : ℕ) (hi : 2 ≤ i ∧ i ≤ 4) (hij : i ≠ j) (hj : 2 ≤ j ∧ j ≤ 4) (hk : k ≤ 4)
    (a b c d : V) (hs : Four a b c d) :
    -loss μ W ≤ expect μ (fun f => D μ W i (f a) (f d) *
      (D μ W i (f b) (f c) * (D μ W j (f a) (f b) * D μ W k (f a) (f c)))) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hs
  rw [dropEnd μ W i d a h3 _ (by
    intro f z; simp only [Function.update_of_ne h3,Function.update_of_ne h5,Function.update_of_ne h6])]
  simp_rw [← mul_assoc (R μ W i _) (D μ W i _ _)]
  apply mixed_bound μ W hm (fun f => R μ W i (f a) * D μ W i (f b) (f c))
    (fun f => D μ W j (f a) (f b)) (fun f => D μ W k (f a) (f c))
    (fun f => (D_bound μ W h hk _ _).trans (by norm_num))
  conv_lhs => simp only [mul_pow]
  rw [separate μ a b c h1 h2 h4 (fun x => R μ W i x ^ 2) (fun x y => D μ W i x y ^ 2),
    marginalTwo μ a b h1 (fun x y => D μ W j x y ^ 2),mul_assoc,sq (2^48 * excess μ W)]
  have hcost : cost μ W i * cost μ W j ≤ 2^48 * excess μ W := by
    rcases lt_or_gt_of_ne hij with H|H
    · exact pair_bound_path μ W hm h hi.1 H hj.2
    · rw [mul_comm]; exact pair_bound_path μ W hm h hj.1 H hi.2
  exact mul_le_mul (err_small μ W hm h hi.2) hcost
    (mul_nonneg (cost_pos μ W _) (cost_pos μ W _)) (mul_nonneg (by norm_num) (excess_pos μ W hm))

theorem small_square (hm : μ.mean W = 1) (h : ∀ x y, |W x y| ≤ 4)
    (i j : ℕ) (hi : 2 ≤ i) (hij : i < j) (hj : j ≤ 4)
    (a b c d : V) (hs : Four a b c d)
    (F : (V → X) → ℝ) (hf : ∀ f, |F f| ≤ 2^22) :
    -loss μ W ≤ expect μ (fun f => (D μ W i (f a) (f b) * D μ W i (f c) (f d)) *
      ((D μ W j (f a) (f c) * D μ W j (f b) (f d)) * F f)) := by
  apply mixed_bound μ W hm (fun f => D μ W i (f a) (f b) * D μ W i (f c) (f d))
    (fun f => D μ W j (f a) (f c) * D μ W j (f b) (f d)) F hf
  have ht : Four a c b d := by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hs
    exact ⟨h2,h1,h3,h4.symm,h6,h5⟩
  conv_lhs => simp only [mul_pow]
  rw [disjoint μ a b c d hs (fun x y => D μ W i x y ^ 2) (fun x y => D μ W i x y ^ 2),
    disjoint μ a c b d ht (fun x y => D μ W j x y ^ 2) (fun x y => D μ W j x y ^ 2)]
  change cost μ W i * cost μ W i * (cost μ W j * cost μ W j) ≤ _
  rw [mul_mul_mul_comm,← sq]
  exact pow_le_pow_left₀ (mul_nonneg (cost_pos μ W _) (cost_pos μ W _))
    (pair_bound_path μ W hm h hi hij hj) 2

#print axioms small_square
#print axioms small_tail
end
end BipartiteCommon
