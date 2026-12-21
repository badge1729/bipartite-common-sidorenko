import BipartiteCommon.Terms

namespace BipartiteCommon
open KNRSKernels
noncomputable section
variable {X V : Type} [Fintype X] [Fintype V] (μ : FiniteProbability X) (W : SymmetricKernel X)

theorem opposite (hm : μ.mean W = 1) (h : ∀ x y, |W x y| ≤ 4)
    (i : ℕ) (hi : i ≤ 4) (a b : V) (hab : a ≠ b) :
    -loss μ W ≤ expect μ (fun f => -(D μ W i (f a) (f b))) := by
  have ht := neg_le_neg (small_single μ W hm h i hi a b hab)
  simpa only [expect,mul_neg,Finset.sum_neg_distrib] using ht

theorem plus_two {a b : ℝ} (ha : |a| ≤ 2^11) (hb : |b| ≤ 2^11) :
    |1+a+b| ≤ 2^22 := by
  rcases abs_le.mp ha with ⟨_,_⟩
  rcases abs_le.mp hb with ⟨_,_⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def six := expect μ fun f : Fin 4 → X =>
  path μ W 2 (f 0) (f 1) * path μ W 2 (f 2) (f 3) *
  path μ W 3 (f 0) (f 2) * path μ W 3 (f 1) (f 3) *
  path μ W 4 (f 0) (f 3) * path μ W 4 (f 1) (f 2)

/- Count the four triangles without expanding them. The adjacent pairs cancel.
   The remaining terms are six negative singles, three opposite pairs,
   sixteen trees, twelve triangles with one pendant edge, and three groups
   containing opposite pairs from two matchings. The final identity is
   checked by polynomial normalization. -/
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4096 in
theorem six_bound (hm : μ.mean W = 1) (h : ∀ x y, |W x y| ≤ 4) :
    1 ≤ six μ W + 2^85 * excess μ W := by
  have u0 := (expect_const (V:=Fin 4) μ (-3)).ge
  have u1 := (triplePath μ W ( 1 : Fin 4) 2 3 (by decide) (by decide) (by decide) 4 2 3 (by decide)).ge
  have u2 := (triplePath μ W ( 0 : Fin 4) 2 3 (by decide) (by decide) (by decide) 3 2 4 (by decide)).ge
  have u3 := (triplePath μ W ( 0 : Fin 4) 1 3 (by decide) (by decide) (by decide) 2 3 4 (by decide)).ge
  have u4 := (triplePath μ W ( 0 : Fin 4) 1 2 (by decide) (by decide) (by decide) 2 4 3 (by decide)).ge
  have u5 := opposite μ W hm h 2 (by decide) ( 0 : Fin 4) 1 (by decide)
  have u6 := opposite μ W hm h 2 (by decide) ( 2 : Fin 4) 3 (by decide)
  have u7 := opposite μ W hm h 3 (by decide) ( 0 : Fin 4) 2 (by decide)
  have u8 := opposite μ W hm h 3 (by decide) ( 1 : Fin 4) 3 (by decide)
  have u9 := opposite μ W hm h 4 (by decide) ( 0 : Fin 4) 3 (by decide)
  have u10 := opposite μ W hm h 4 (by decide) ( 1 : Fin 4) 2 (by decide)
  have u11 := twin μ W 2 ( 0 : Fin 4) 1 2 3 (by unfold Four; decide)
  have u12 := twin μ W 3 ( 0 : Fin 4) 2 1 3 (by unfold Four; decide)
  have u13 := twin μ W 4 ( 0 : Fin 4) 3 1 2 (by unfold Four; decide)
  have u14 := small_tree μ W hm h 2 2 3 (by decide) (by decide) (by decide) ( 1 : Fin 4) 3 0 2 0 2 (by decide)
  have u15 := small_tree μ W hm h 2 2 3 (by decide) (by decide) (by decide) ( 0 : Fin 4) 2 1 3 1 3 (by decide)
  have u16 := small_tree μ W hm h 3 3 2 (by decide) (by decide) (by decide) ( 2 : Fin 4) 3 0 1 0 1 (by decide)
  have u17 := small_tree μ W hm h 3 3 2 (by decide) (by decide) (by decide) ( 0 : Fin 4) 1 2 3 2 3 (by decide)
  have u18 := small_tree μ W hm h 2 2 4 (by decide) (by decide) (by decide) ( 1 : Fin 4) 2 0 3 0 3 (by decide)
  have u19 := small_tree μ W hm h 2 3 4 (by decide) (by decide) (by decide) ( 1 : Fin 4) 2 0 0 0 3 (by decide)
  have u20 := small_tree μ W hm h 4 3 2 (by decide) (by decide) (by decide) ( 0 : Fin 4) 1 3 3 2 3 (by decide)
  have u21 := small_tree μ W hm h 3 3 4 (by decide) (by decide) (by decide) ( 1 : Fin 4) 2 3 0 0 3 (by decide)
  have u22 := small_tree μ W hm h 2 2 4 (by decide) (by decide) (by decide) ( 0 : Fin 4) 3 1 2 1 2 (by decide)
  have u23 := small_tree μ W hm h 3 4 2 (by decide) (by decide) (by decide) ( 0 : Fin 4) 1 2 2 2 3 (by decide)
  have u24 := small_tree μ W hm h 2 4 3 (by decide) (by decide) (by decide) ( 0 : Fin 4) 2 1 1 1 3 (by decide)
  have u25 := small_tree μ W hm h 3 3 4 (by decide) (by decide) (by decide) ( 0 : Fin 4) 3 2 1 1 2 (by decide)
  have u26 := small_tree μ W hm h 4 4 2 (by decide) (by decide) (by decide) ( 2 : Fin 4) 3 1 0 0 1 (by decide)
  have u27 := small_tree μ W hm h 4 4 2 (by decide) (by decide) (by decide) ( 0 : Fin 4) 1 3 2 2 3 (by decide)
  have u28 := small_tree μ W hm h 4 4 3 (by decide) (by decide) (by decide) ( 1 : Fin 4) 3 2 0 0 2 (by decide)
  have u29 := small_tree μ W hm h 4 4 3 (by decide) (by decide) (by decide) ( 0 : Fin 4) 2 3 1 1 3 (by decide)
  have u30 := small_tail μ W hm h 2 3 4 (by decide) (by decide) (by decide) (by decide) ( 0 : Fin 4) 2 3 1 (by unfold Four; decide)
  have u31 := small_tail μ W hm h 2 4 3 (by decide) (by decide) (by decide) (by decide) ( 3 : Fin 4) 0 1 2 (by unfold Four; decide)
  have u32 := small_tail μ W hm h 3 2 4 (by decide) (by decide) (by decide) (by decide) ( 0 : Fin 4) 1 3 2 (by unfold Four; decide)
  have u33 := small_tail μ W hm h 3 4 2 (by decide) (by decide) (by decide) (by decide) ( 3 : Fin 4) 0 2 1 (by unfold Four; decide)
  have u34 := small_tail μ W hm h 2 3 4 (by decide) (by decide) (by decide) (by decide) ( 2 : Fin 4) 0 1 3 (by unfold Four; decide)
  have u35 := small_tail μ W hm h 2 4 3 (by decide) (by decide) (by decide) (by decide) ( 1 : Fin 4) 2 3 0 (by unfold Four; decide)
  have u36 := small_tail μ W hm h 3 2 4 (by decide) (by decide) (by decide) (by decide) ( 1 : Fin 4) 0 2 3 (by unfold Four; decide)
  have u37 := small_tail μ W hm h 3 4 2 (by decide) (by decide) (by decide) (by decide) ( 2 : Fin 4) 1 3 0 (by unfold Four; decide)
  have u38 := small_tail μ W hm h 4 2 3 (by decide) (by decide) (by decide) (by decide) ( 0 : Fin 4) 1 2 3 (by unfold Four; decide)
  have u39 := small_tail μ W hm h 4 3 2 (by decide) (by decide) (by decide) (by decide) ( 2 : Fin 4) 0 3 1 (by unfold Four; decide)
  have u40 := small_tail μ W hm h 4 2 3 (by decide) (by decide) (by decide) (by decide) ( 1 : Fin 4) 0 3 2 (by unfold Four; decide)
  have u41 := small_tail μ W hm h 4 3 2 (by decide) (by decide) (by decide) (by decide) ( 3 : Fin 4) 1 2 0 (by unfold Four; decide)
  have u42 := small_square μ W hm h 2 3 (by decide) (by decide) (by decide) ( 0 : Fin 4) 1 2 3 (by unfold Four; decide)
    (fun f => path μ W 4 (f 0) (f 3) * path μ W 4 (f 1) (f 2))
    (by intro f; rw [abs_mul]; exact (mul_le_mul (path_bound μ W h 4 _ _) (path_bound μ W h 4 _ _) (abs_nonneg _) (by norm_num)).trans (by norm_num))
  have u43 := small_square μ W hm h 2 4 (by decide) (by decide) (by decide) ( 0 : Fin 4) 1 3 2 (by unfold Four; decide)
    (fun f => 1 + D μ W 3 (f 0) (f 2) + D μ W 3 (f 1) (f 3))
    (by intro f; exact plus_two (D_bound μ W h (by decide : 3 ≤ 4) _ _) (D_bound μ W h (by decide : 3 ≤ 4) _ _))
  have u44 := small_square μ W hm h 3 4 (by decide) (by decide) (by decide) ( 0 : Fin 4) 2 3 1 (by unfold Four; decide)
    (fun f => 1 + D μ W 2 (f 0) (f 1) + D μ W 2 (f 2) (f 3))
    (by intro f; exact plus_two (D_bound μ W h (by decide : 2 ≤ 4) _ _) (D_bound μ W h (by decide : 2 ≤ 4) _ _))
  have total := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add u0
    u1)
    (add_le_add u2
    (add_le_add u3
    u4)))
    (add_le_add (add_le_add u5
    (add_le_add u6
    u7))
    (add_le_add u8
    (add_le_add u9
    u10))))
    (add_le_add (add_le_add (add_le_add u11
    u12)
    (add_le_add u13
    (add_le_add u14
    u15)))
    (add_le_add (add_le_add u16
    (add_le_add u17
    u18))
    (add_le_add u19
    (add_le_add u20
    u21)))))
    (add_le_add (add_le_add (add_le_add (add_le_add u22
    u23)
    (add_le_add u24
    (add_le_add u25
    u26)))
    (add_le_add (add_le_add u27
    (add_le_add u28
    u29))
    (add_le_add u30
    (add_le_add u31
    u32))))
    (add_le_add (add_le_add (add_le_add u33
    (add_le_add u34
    u35))
    (add_le_add u36
    (add_le_add u37
    u38)))
    (add_le_add (add_le_add u39
    (add_le_add u40
    u41))
    (add_le_add u42
    (add_le_add u43
    u44))))))
  simp only [← expect_add] at total
  apply sub_le_iff_le_add.mp
  refine le_trans ?_ (le_trans total ?_)
  · unfold loss
    have he := excess_pos μ W hm
    unfold excess at he ⊢
    linarith only [he]
  · unfold six
    apply expect_le
    intro f
    simp only [D,path_symm μ W 2 (f 1) (f 0),path_symm μ W 2 (f 3) (f 2),
      path_symm μ W 3 (f 2) (f 0),path_symm μ W 3 (f 3) (f 1),
      path_symm μ W 4 (f 3) (f 0),path_symm μ W 4 (f 2) (f 1)]
    apply le_of_eq
    ring

#print axioms six_bound
end
end BipartiteCommon
