import BipartiteCommon.Walk

open KNRSKernels Finset
noncomputable section
namespace BipartiteCommon
variable {X V : Type} [Fintype X] [Fintype V]

theorem avg_le (μ : FiniteProbability X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg μ f ≤ avg μ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x)

theorem avg_add (μ : FiniteProbability X) (f g : X → ℝ) :
    avg μ (fun x => f x + g x) = avg μ f + avg μ g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (μ : FiniteProbability X) (f g : X → ℝ) :
    avg μ (fun x => f x - g x) = avg μ f - avg μ g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_const (μ : FiniteProbability X) (a : ℝ) : avg μ (fun _ => a) = a := by
  simp only [avg, ← sum_mul,μ.total,one_mul]

theorem avg_pos (μ : FiniteProbability X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ avg μ f := sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (h x)

theorem avg_abs (μ : FiniteProbability X) {f : X → ℝ} {a : ℝ}
    (h : ∀ x, |f x| ≤ a) : |avg μ f| ≤ a := by
  exact abs_le.mpr ⟨(avg_const μ (-a)).symm.le.trans (avg_le μ fun x => (abs_le.mp (h x)).1),
    (avg_le μ fun x => (abs_le.mp (h x)).2).trans (avg_const μ a).le⟩

theorem avg_sq (μ : FiniteProbability X) (f : X → ℝ) :
    avg μ f ^ 2 ≤ avg μ (fun x => f x ^ 2) := by
  have h := avg_pos μ (fun x => show 0 ≤ f x ^2 - 2 * avg μ f * f x + (avg μ f)^2 by
    nlinarith [sq_nonneg (f x-avg μ f)])
  rw [avg_add,avg_sub,avg_mul,avg_const] at h
  linarith

theorem discriminant (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ r : ℝ, 0 ≤ r^2 * a - 2*r*b + c) : b^2 ≤ a*c := by
  rcases ha.eq_or_lt with h0|hp
  · subst a
    by_cases hb : b = 0
    · simp [hb]
    have hh := h ((c+1)/b)
    rw [mul_zero,mul_assoc,div_mul_cancel₀ _ hb] at hh
    linarith
  have hh := mul_nonneg hp.le (h (b/a))
  have ht : a * ((b/a)^2*a - 2*(b/a)*b+c) = a*c-b^2 := by field_simp; ring
  linarith

def energy (μ : FiniteProbability X) (A : X → X → ℝ) :=
  avg μ fun x => avg μ fun y => (A x y)^2

def pairing (μ : FiniteProbability X) (A B : X → X → ℝ) :=
  avg μ fun x => avg μ fun y => A x y * B x y

theorem energy_pos (μ : FiniteProbability X) (A : X → X → ℝ) :
    0 ≤ energy μ A := avg_pos μ fun _ => avg_pos μ fun _ => sq_nonneg _

theorem pair_cs (μ : FiniteProbability X) (A B : X → X → ℝ) :
    (pairing μ A B)^2 ≤ energy μ A * energy μ B := by
  apply discriminant _ _ _ (energy_pos μ A) (energy_pos μ B)
  intro r
  have h := avg_pos μ (fun x => avg_pos μ fun y => show
    0 ≤ r^2*(A x y)^2 - 2*r*(A x y*B x y) + (B x y)^2 by
      nlinarith [sq_nonneg (r*A x y-B x y)])
  simp only [avg_add,avg_sub,avg_mul] at h
  exact h

theorem expect_le (μ : FiniteProbability X) {f g : (V → X) → ℝ} (h : ∀ x, f x ≤ g x) :
    expect μ f ≤ expect μ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.assignmentMass_nonneg x)

theorem expect_add (μ : FiniteProbability X) (f g : (V → X) → ℝ) :
    expect μ (fun x => f x + g x) = expect μ f + expect μ g := by
  simp only [expect,mul_add,sum_add_distrib]

theorem expect_sub (μ : FiniteProbability X) (f g : (V → X) → ℝ) :
    expect μ (fun x => f x - g x) = expect μ f - expect μ g := by
  simp only [expect,mul_sub,sum_sub_distrib]

theorem expect_mul (μ : FiniteProbability X) (a : ℝ) (f : (V → X) → ℝ) :
    expect μ (fun x => a * f x) = a * expect μ f := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem expect_const (μ : FiniteProbability X) (a : ℝ) :
    expect μ (fun _ : V → X => a) = a := by
  simp only [expect,← sum_mul,μ.sum_assignmentMass,one_mul]

theorem expect_pos (μ : FiniteProbability X) {f : (V → X) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ expect μ f := sum_nonneg fun x _ => mul_nonneg (μ.assignmentMass_nonneg x) (h x)

theorem expect_cs (μ : FiniteProbability X) (A B : (V → X) → ℝ) :
    (expect μ fun f => A f * B f)^2 ≤
      (expect μ fun f => (A f)^2) * (expect μ fun f => (B f)^2) := by
  apply discriminant _ _ _ (expect_pos μ fun _ => sq_nonneg _) (expect_pos μ fun _ => sq_nonneg _)
  intro r
  have h := expect_pos μ (fun x => show
    0 ≤ r^2*(A x)^2 - 2*r*(A x*B x) + (B x)^2 by
      nlinarith [sq_nonneg (r*A x-B x)])
  simp only [expect_add,expect_sub,expect_mul] at h
  exact h

#print axioms pair_cs
#print axioms expect_cs
end BipartiteCommon
