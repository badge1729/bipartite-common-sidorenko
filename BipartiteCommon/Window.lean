import BipartiteCommon.Colors
import Mathlib.Tactic.NormNum

noncomputable section
namespace BipartiteCommon

def gap : ℝ := (2^271 : ℝ)⁻¹

/-- Repetition can amplify a very small surplus by a factor of 2^195. -/
theorem blockGrowth {y : ℝ} {n : ℕ} (hy : 1+gap ≤ y)
    (hn : 2^271 * 195 ≤ n) : (2:ℝ)^195 ≤ y^n := by
  have hp : 0 < gap := by unfold gap; positivity
  have hy1 : 1 ≤ y := by linarith
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ gap by linarith) (2^271)
  have hm : ((2^271:ℕ) : ℝ) * gap = 1 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,gap,mul_inv_cancel₀ (by positivity)]
  rw [hm] at h
  rw [one_add_one_eq_two] at h
  have h2 : 2 ≤ y^(2^271:ℕ) :=
    le_trans h (pow_le_pow_left₀ (by positivity) hy _)
  calc
    _ ≤ (y^(2^271:ℕ))^195 := pow_le_pow_left₀ (by norm_num) h2 _
    _ = _ := (pow_mul y (2^271) 195).symm
    _ ≤ _ := pow_le_pow_right₀ hy1 hn

/-- Any failure of the larger color to reach the whole two-color target
    forces both its density and normalized cycle count into narrow intervals. -/
theorem narrow {m n : ℕ} {p a c : ℝ}
    (hm : 2^271 * 195 ≤ m) (hn : 2^271 * 195 ≤ n)
    (hp : 1 ≤ 2*p) (ha : 1 ≤ a * 2^194) (hc : 1 ≤ c)
    (fail : 2^m * (p^m * (a * c^n)) < 2) :
    2*p < 1+gap ∧ c < 1+gap := by
  have hp' := one_le_pow₀ (n:=m) hp
  have hc' := one_le_pow₀ (n:=n) hc
  have ha' : 0 ≤ a := by norm_num at ha; linarith
  have had : 2 ≤ a * 2^195 := by norm_num at ha ⊢; linarith
  have limit : (2*p)^m * c^n < 2^195 := by
    by_contra! h
    have hl := had.trans (mul_le_mul_of_nonneg_left h ha')
    rw [mul_pow] at hl
    linarith
  constructor
  · by_contra! h
    have ht := mul_le_mul (blockGrowth h hm) hc' (by norm_num) (by linarith)
    linarith
  · by_contra! h
    have ht := mul_le_mul hp' (blockGrowth h hn) (by norm_num) (by linarith)
    linarith

#print axioms narrow
end BipartiteCommon
