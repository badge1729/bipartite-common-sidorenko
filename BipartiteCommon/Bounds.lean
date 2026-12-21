import BipartiteCommon.Interpolation
import Mathlib.Tactic.IntervalCases
namespace BipartiteCommon
open KNRSKernels Finset
noncomputable section
variable {X : Type} [Fintype X] (μ : FiniteProbability X) (W : SymmetricKernel X)

def excess := twelfth μ W - 1

theorem var_nonneg : 0 ≤ variance μ W :=
  sum_nonneg fun t _ => mul_nonneg (μ.nonneg t) (sq_nonneg _)

theorem excess_pos (hm : μ.mean W = 1) : 0 ≤ excess μ W := by
  unfold excess
  linarith [varianceControl μ W hm,var_nonneg μ W]

theorem path_bound (h : ∀ x y, |W x y| ≤ 4) (n : ℕ) (x y : X) :
    |path μ W n x y| ≤ 4^(n+1) := by
  induction n generalizing x y with
  | zero => simpa [path] using h x y
  | succ n ih =>
    rw [path,compose,pow_succ']
    apply avg_abs
    intro z
    rw [abs_mul]
    exact mul_le_mul (h x z) (ih z y) (abs_nonneg _) (by norm_num)

theorem D_bound (h : ∀ x y, |W x y| ≤ 4) {n : ℕ} (hn : n ≤ 4) (x y : X) :
    |D μ W n x y| ≤ 2^11 := by
  have hb := (path_bound μ W h n x y).trans (pow_le_pow_right₀ (by norm_num) (by omega : n+1 ≤ 5))
  unfold D
  exact (abs_sub _ _).trans (by norm_num; linarith)

theorem err_zero : err μ W 0 = variance μ W := by
  simp only [err,R_zero,avg,variance]

theorem err_next (h : ∀ x y, |W x y| ≤ 4) (n : ℕ) :
    err μ W (n+1) ≤ 32 * err μ W n + 2 * variance μ W := by
  rw [← err_zero,← avg_const μ (32 * err μ W n)]
  unfold err
  rw [← avg_mul μ (fun x => R μ W 0 x ^ 2) 2,← avg_add]
  apply avg_le
  intro x
  have ht : op μ W (R μ W n) x ^ 2 ≤ 16 * err μ W n := by
    apply (avg_sq μ _).trans
    unfold err
    rw [← avg_mul]
    apply avg_le
    intro y
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (W x y), h x y,abs_nonneg (W x y)])
      (sq_nonneg _)
  rw [R_next]
  unfold err at ht
  nlinarith [sq_nonneg (op μ W (R μ W n) x - R μ W 0 x)]

theorem err_bound (h : ∀ x y, |W x y| ≤ 4) {n : ℕ} (hn : n ≤ 4) :
    err μ W n ≤ 2^24 * variance μ W := by
  have h0 := err_zero μ W
  have h1 := err_next μ W h 0
  have h2 := err_next μ W h 1
  have h3 := err_next μ W h 2
  have h4 := err_next μ W h 3
  have hv := var_nonneg μ W
  interval_cases n <;> norm_num at * <;> linarith

theorem mean_step (n : ℕ) (hm : μ.mean W = 1) :
    avg μ (R μ W (n+1)) ≤ avg μ (R μ W n) + (err μ W n + variance μ W) := by
  have hz : avg μ (R μ W 0) = 0 := by
    simp only [R_zero,avg]
    exact center μ W hm
  have h : avg μ (fun x => op μ W (R μ W n) x) =
      avg μ (fun x => R μ W n x * (R μ W 0 x + 1)) := by
    have ht := adjoint μ W (R μ W n) (one X)
    simp only [dot,one,mul_one] at ht
    rw [ht]
    simp only [R,row,path,op,one,mul_one,sub_add_cancel]
  rw [show R μ W (n+1) = fun x => op μ W (R μ W n) x + R μ W 0 x by
    funext x; exact R_next μ W n x,avg_add,h,hz,add_zero]
  rw [← err_zero,err,err,← avg_add,← avg_add]
  exact avg_le μ fun x => by
    nlinarith [sq_nonneg (R μ W n x - R μ W 0 x),sq_nonneg (R μ W n x),sq_nonneg (R μ W 0 x)]

theorem mean_bound (hm : μ.mean W = 1) (h : ∀ x y, |W x y| ≤ 4) {n : ℕ} (hn : n ≤ 4) :
    avg μ (R μ W n) ≤ 2^28 * excess μ W := by
  have hz : avg μ (R μ W 0) = 0 := by
    simp only [R_zero,avg]
    exact center μ W hm
  have hs (i : ℕ) (hi : i ≤ 4) :
      avg μ (R μ W (i+1)) ≤ avg μ (R μ W i) + 2^25 * variance μ W := by
    linarith [var_nonneg μ W,mean_step μ W i hm,err_bound μ W h hi]
  have h1 := hs 0 (by decide)
  have h2 := hs 1 (by decide)
  have h3 := hs 2 (by decide)
  have h4 := hs 3 (by decide)
  have hv := var_nonneg μ W
  have he := varianceControl μ W hm
  unfold excess
  interval_cases n <;> norm_num at * <;> linarith

theorem proj_bound (h : ∀ x y, |W x y| ≤ 4) {n : ℕ} (hn : n ≤ 4) :
    cost μ W n ≤ 2^22 ∧ proj μ W n ≤ 2^22 := by
  have hc : cost μ W n ≤ 2^22 := by
    unfold cost energy
    apply le_trans _ (avg_const μ _).le
    apply avg_le
    intro x
    apply le_trans _ (avg_const μ _).le
    apply avg_le
    intro y
    nlinarith [sq_abs (D μ W n x y),D_bound μ W h hn x y,abs_nonneg (D μ W n x y)]
  exact ⟨hc,by linarith [decompose μ W n,err_pos μ W n]⟩

theorem proj_pair (hm : μ.mean W = 1) (h : ∀ x y, |W x y| ≤ 4)
    {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (hj : j ≤ 4) :
    proj μ W i * proj μ W j ≤ 2^30 * excess μ W := by
  have he : proj μ W 5 ≤ excess μ W := by
    unfold excess
    linarith [costSix μ W hm,decompose μ W 5,err_pos μ W 5]
  have ha := (interpolation μ W).trans (mul_le_mul
    (proj_bound μ W h (show 0 ≤ 4 by decide)).2 he (proj_pos μ W 5) (by norm_num))
  have hb := mul_le_mul_of_nonneg_left (proj_step μ W h 3) (proj_pos μ W 2)
  have hc := mul_le_mul_of_nonneg_right (proj_step μ W h 2) (proj_pos μ W 4)
  have hx := excess_pos μ W hm
  have hij' : (i=2 ∧ j=3) ∨ (i=2 ∧ j=4) ∨ (i=3 ∧ j=4) := by omega
  rcases hij' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at * <;> linarith

theorem pair_bound_path (hm : μ.mean W = 1) (h : ∀ x y, |W x y| ≤ 4)
    {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (hj : j ≤ 4) :
    cost μ W i * cost μ W j ≤ 2^48 * excess μ W := by
  have hi' : i ≤ 4 := by omega
  have hv : variance μ W ≤ excess μ W := by
    unfold excess; linarith [var_nonneg μ W,varianceControl μ W hm]
  have p := proj_pair μ W hm h hi hij hj
  have a := mul_le_mul (err_bound μ W h hi') (proj_bound μ W h hj).1
    (cost_pos μ W j) (mul_nonneg (by norm_num) (var_nonneg μ W))
  have b := mul_le_mul (proj_bound μ W h hi').2 (err_bound μ W h hj)
    (err_pos μ W j) (by norm_num)
  have r : cost μ W i * cost μ W j = proj μ W i * proj μ W j +
      err μ W i * cost μ W j + proj μ W i * err μ W j := by
    rw [decompose μ W i,decompose μ W j]; ring
  linarith [excess_pos μ W hm]

#print axioms pair_bound_path
end
end BipartiteCommon
