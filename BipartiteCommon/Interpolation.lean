import BipartiteCommon.Powers
namespace BipartiteCommon
open KNRSKernels Finset
noncomputable section
variable {X : Type} [Fintype X] (μ : FiniteProbability X) (W : SymmetricKernel X)

theorem slide (i j : ℕ) :
    pairing μ (B μ W (i+1)) (B μ W j) = pairing μ (B μ W i) (B μ W (j+1)) := by
  rw [B_next μ W i,B_next μ W j]
  unfold pairing
  rw [interchange μ (fun x y => compose μ W (B μ W i) x y * B μ W j x y),
      interchange μ (fun x y => B μ W i x y * compose μ W (B μ W j) x y)]
  apply congrArg (avg μ)
  funext y
  exact adjoint μ W (fun x => B μ W i x y) (fun x => B μ W j x y)

theorem diag_proj (i : ℕ) : pairing μ (B μ W i) (B μ W i) = proj μ W i := by
  simp only [pairing,proj,energy,sq]

theorem four_scalar {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h1 : b^2 ≤ a*c) (h2 : c^2 ≤ a*e) (h3 : d^2 ≤ b*f) (h4 : e^2 ≤ d*f) :
    c*d ≤ a*f := by
  have H : c*d ≤ b*e ∨ b*e ≤ c*d := le_total _ _
  have hbe : (b*e)^2 ≤ (a*f)*(c*d) := by
    rw [mul_pow,show a*f*(c*d) = a*c*(d*f) by ring]
    exact mul_le_mul h1 h4 (sq_nonneg _) (mul_nonneg ha hc)
  have hcd : (c*d)^2 ≤ (a*f)*(b*e) := by
    rw [mul_pow,show a*f*(b*e) = a*e*(b*f) by ring]
    exact mul_le_mul h2 h3 (sq_nonneg _) (mul_nonneg ha he)
  have I (x : ℝ) (h : x^2 ≤ (a*f)*x) : x ≤ a*f := by
    by_contra! hn
    have hx : 0 < x := lt_of_le_of_lt (mul_nonneg ha hf) hn
    nlinarith [mul_lt_mul_of_pos_right hn hx]
  rcases H with h|h
  · exact h.trans (I _ (hbe.trans (mul_le_mul_of_nonneg_left h (mul_nonneg ha hf))))
  · exact I _ (hcd.trans (mul_le_mul_of_nonneg_left h (mul_nonneg ha hf)))

theorem interpolation : proj μ W 2 * proj μ W 3 ≤ proj μ W 0 * proj μ W 5 := by
  apply four_scalar (b:=proj μ W 1) (e:=proj μ W 4) <;> try exact proj_pos μ W _
  · rw [← diag_proj,slide μ W 0 1]
    exact pair_cs μ _ _
  · rw [← diag_proj,slide μ W 1 2,slide μ W 0 3]
    exact pair_cs μ _ _
  · rw [← diag_proj,slide μ W 2 3,slide μ W 1 4]
    exact pair_cs μ _ _
  · rw [← diag_proj,slide μ W 3 4]
    exact pair_cs μ _ _

theorem proj_step (h : ∀ x y, |W x y| ≤ 4) (i : ℕ) :
    proj μ W (i+1) ≤ 16 * proj μ W i := by
  unfold proj energy
  rw [B_next, ← avg_const μ (16 * _)]
  apply avg_le
  intro x
  apply le_trans _ (show (avg μ fun y => avg μ fun z => 16 * (B μ W i z y)^2)
      ≤ 16 * (avg μ fun z => avg μ fun y => B μ W i z y ^ 2) by
    rw [interchange μ (fun y z => 16 * B μ W i z y ^ 2)]
    simp only [avg_mul,le_refl])
  apply avg_le
  intro y
  apply (avg_sq μ _).trans
  apply avg_le
  intro z
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (W x z), h x z,abs_nonneg (W x z)])
    (sq_nonneg _)

#print axioms interpolation
end
end BipartiteCommon
