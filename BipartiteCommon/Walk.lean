import BipartiteCommon.Twelve

namespace BipartiteCommon
open KNRSKernels Finset
open scoped Classical
noncomputable section
variable {V X : Type} [Fintype V] [Fintype X]

/-- One explicit labeling of a 12-cycle. The two opposite paths are
    traversed in opposite directions so each group has the same formula. -/
def walkProduct (W : SymmetricKernel X) (z : Fin 12 → X) :=
  (W (z 0) (z 1) * W (z 1) (z 2) * W (z 2) (z 3)) *
  ((W (z 6) (z 5) * W (z 5) (z 4) * W (z 4) (z 3)) *
  ((W (z 6) (z 7) * W (z 7) (z 8) * W (z 8) (z 9)) *
  (W (z 0) (z 11) * W (z 11) (z 10) * W (z 10) (z 9))))

theorem resamplePair (μ : FiniteProbability X) (a b : V) (F : (V → X) → ℝ) :
    expect μ F = expect μ (fun f => avg μ fun x => avg μ fun y =>
      F (Function.update (Function.update f a x) b y)) := by
  rw [integrateAt μ b,integrateAt μ a]
  rfl

private theorem triple (μ : FiniteProbability X) (W : SymmetricKernel X)
    (u : Fin 12 ↪ V) (a i j b : Fin 12) (hi : a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ i ≠ j)
    (R : (V → X) → ℝ)
    (hr : ∀ f x y, R (Function.update (Function.update f (u i) x) (u j) y) = R f) :
    expect μ (fun f => (W (f (u a)) (f (u i)) * W (f (u i)) (f (u j)) *
      W (f (u j)) (f (u b))) * R f) =
    expect μ (fun f => third μ W (f (u a)) (f (u b)) * R f) := by
  rw [resamplePair μ (u i) (u j)]
  obtain ⟨h1,h2,h3,h4,h5⟩ := hi
  have ne {r s} (h : r ≠ s) : u r ≠ u s := u.injective.ne h
  simp only [hr,Function.update_self,Function.update_of_ne (ne h1),
    Function.update_of_ne (ne h2),Function.update_of_ne (ne h3),Function.update_of_ne (ne h4),
    Function.update_of_ne (ne h5),third,avg_scaled]

private theorem integrateCorner (μ : FiniteProbability X) (W : SymmetricKernel X)
    (u : Fin 12 ↪ V) (a : Fin 12) (ha : 3 ≠ a ∧ 9 ≠ a)
    (R : (V → X) → ℝ)
    (hr : ∀ f x, R (Function.update f (u a) x) = R f) :
    expect μ (fun f => (third μ W (f (u a)) (f (u 3)) * third μ W (f (u a)) (f (u 9))) * R f) =
    expect μ (fun f => halfWalk μ W (f (u 3)) (f (u 9)) * R f) := by
  rw [integrateAt μ (u a)]
  simp only [hr,Function.update_self,Function.update_of_ne (u.injective.ne ha.1),
    Function.update_of_ne (u.injective.ne ha.2),halfWalk,avg,sum_mul,mul_assoc]

set_option maxHeartbeats 900000 in
theorem labelCycle (μ : FiniteProbability X) (W : SymmetricKernel X) (u : Fin 12 ↪ V) :
    expect μ (fun f => walkProduct W (f ∘ u)) = twelfth μ W := by
  let A := fun (a i j b : Fin 12) (f : V → X) =>
    W (f (u a)) (f (u i)) * W (f (u i)) (f (u j)) * W (f (u j)) (f (u b))
  let B := fun (a b : Fin 12) (f : V → X) => third μ W (f (u a)) (f (u b))
  let C := fun (f : V → X) => halfWalk μ W (f (u 3)) (f (u 9))
  calc
    _ = expect μ (fun f => B 0 3 f * (A 6 5 4 3 f * (A 6 7 8 9 f * A 0 11 10 9 f))) := by
      apply triple μ W u 0 1 2 3 (by decide) (fun f =>
        A 6 5 4 3 f * (A 6 7 8 9 f * A 0 11 10 9 f))
      intro f x y
      simp (config := { decide := true }) [A, Function.update_apply, u.injective.eq_iff]
    _ = expect μ (fun f => A 6 5 4 3 f * (B 0 3 f * (A 6 7 8 9 f * A 0 11 10 9 f))) := by
      apply congrArg (expect μ); funext f; ring
    _ = expect μ (fun f => B 6 3 f * (B 0 3 f * (A 6 7 8 9 f * A 0 11 10 9 f))) := by
      apply triple μ W u 6 5 4 3 (by decide) (fun f =>
        B 0 3 f * (A 6 7 8 9 f * A 0 11 10 9 f))
      intro f x y
      simp (config := { decide := true }) [A,B, Function.update_apply, u.injective.eq_iff]
    _ = expect μ (fun f => A 6 7 8 9 f * (B 0 3 f * (B 6 3 f * A 0 11 10 9 f))) := by
      apply congrArg (expect μ); funext f; ring
    _ = expect μ (fun f => B 6 9 f * (B 0 3 f * (B 6 3 f * A 0 11 10 9 f))) := by
      apply triple μ W u 6 7 8 9 (by decide) (fun f =>
        B 0 3 f * (B 6 3 f * A 0 11 10 9 f))
      intro f x y
      simp (config := { decide := true }) [A,B, Function.update_apply, u.injective.eq_iff]
    _ = expect μ (fun f => A 0 11 10 9 f * (B 0 3 f * (B 6 3 f * B 6 9 f))) := by
      apply congrArg (expect μ); funext f; ring
    _ = expect μ (fun f => B 0 9 f * (B 0 3 f * (B 6 3 f * B 6 9 f))) := by
      apply triple μ W u 0 11 10 9 (by decide) (fun f =>
        B 0 3 f * (B 6 3 f * B 6 9 f))
      intro f x y
      simp (config := { decide := true }) [B, Function.update_apply, u.injective.eq_iff]
    _ = expect μ (fun f => (B 0 3 f * B 0 9 f) * (B 6 3 f * B 6 9 f)) := by
      apply congrArg (expect μ); funext f; ring
    _ = expect μ (fun f => C f * (B 6 3 f * B 6 9 f)) := by
      apply integrateCorner μ W u 0 (by decide) (fun f => B 6 3 f * B 6 9 f)
      intro f x
      simp (config := { decide := true }) [B,Function.update_apply, u.injective.eq_iff]
    _ = expect μ (fun f => (B 6 3 f * B 6 9 f) * C f) := by
      apply congrArg (expect μ); funext f; ring
    _ = expect μ (fun f => C f * C f) := by
      apply integrateCorner μ W u 6 (by decide) C
      intro f x
      simp (config := { decide := true }) [C,Function.update_apply, u.injective.eq_iff]
    _ = _ := by
      rw [resamplePair μ (u 3) (u 9)]
      have ne : u 3 ≠ u 9 := u.injective.ne (by decide)
      simp only [C,Function.update_of_ne ne,Function.update_self,← sq]
      simp only [expect,← sum_mul, μ.sum_assignmentMass,one_mul,twelfth]

#print axioms labelCycle
end
end BipartiteCommon

