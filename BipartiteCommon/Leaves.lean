import BipartiteCommon.Moments

/- A finite change of variables at one vertex. The exchange of samples
   is the same idea as HG.KNRS.Paths.resample, specialized here to scalar
   moments so that it is independent of the path-network representation. -/
open KNRSKernels Finset
open scoped Classical
noncomputable section
namespace BipartiteCommon
variable {V X : Type} [Fintype V] [Fintype X]

def expect (μ : FiniteProbability X) (F : (V → X) → ℝ) :=
  ∑ f, μ.assignmentMass f * F f

theorem integrateAt (μ : FiniteProbability X) (u : V) (F : (V → X) → ℝ) :
    expect μ F = expect μ (fun f => ∑ z, μ.weight z * F (Function.update f u z)) := by
  let swap := fun p : (V → X) × X => (Function.update p.1 u p.2, p.1 u)
  have hs : Function.Involutive swap := by intro p; simp [swap]
  have hm (f : V → X) (z : X) :
      μ.assignmentMass (Function.update f u z) * μ.weight (f u) =
      μ.assignmentMass f * μ.weight z := by
    let w := fun x : V → X => fun v => μ.weight (x v)
    have dec (x : V → X) : μ.assignmentMass x = μ.weight (x u) * ∏ v ∈ univ.erase u, w x v :=
      (mul_prod_erase univ (w x) (mem_univ u)).symm
    have rest : (∏ v ∈ univ.erase u, w (Function.update f u z) v) =
        ∏ v ∈ univ.erase u, w f v := by
      apply prod_congr rfl
      intro v hv
      simp [w, Function.update_of_ne (mem_erase.mp hv).1]
    rw [dec, dec f, rest, Function.update_self]
    ring
  unfold expect
  symm
  simp only [mul_sum]
  calc
    _ = ∑ f : V → X, ∑ z : X, μ.assignmentMass f * μ.weight z * F f := by
      rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
      apply Fintype.sum_equiv hs.toPerm
      rintro ⟨f,z⟩
      change _ = μ.assignmentMass (Function.update f u z) * μ.weight (f u) * F _
      rw [hm,mul_assoc]
      rfl
    _ = _ := by simp only [← sum_mul, ← mul_sum, μ.total, mul_one]

def bias (μ : FiniteProbability X) (W : SymmetricKernel X) (t : X) :=
  ∑ z, μ.weight z * (W z t - 1)

def variance (μ : FiniteProbability X) (W : SymmetricKernel X) :=
  ∑ t, μ.weight t * bias μ W t ^ 2

def avoids (u : V) (S : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ S, u ∉ e

def remaining (W : SymmetricKernel X) (S : Finset (Sym2 V)) (f : V → X) :=
  ∏ e ∈ S, (W.edgeValue f e - 1)

omit [Fintype V] [Fintype X] in
theorem skip (W : SymmetricKernel X) {u : V} {S : Finset (Sym2 V)}
    (h : avoids u S) (f : V → X) (z : X) :
    remaining W S (Function.update f u z) = remaining W S f := by
  apply prod_congr rfl
  intro e he
  have hn := h e he
  induction e using Sym2.inductionOn with
  | hf a b =>
    have ha : a ≠ u := by intro h'; subst a; simp at hn
    have hb : b ≠ u := by intro h'; subst b; simp at hn
    simp only [SymmetricKernel.edgeValue_mk, Function.update_of_ne ha, Function.update_of_ne hb]

theorem leaf (μ : FiniteProbability X) (W : SymmetricKernel X)
    (u v : V) (h : v ≠ u) (F : (V → X) → ℝ)
    (hi : ∀ f z, F (Function.update f u z) = F f) :
    expect μ (fun f => (W (f u) (f v)-1) * F f) =
    expect μ (fun f => bias μ W (f v) * F f) := by
  rw [integrateAt μ u]
  simp only [Function.update_self, Function.update_of_ne h, hi, bias, sum_mul, mul_assoc]

theorem marginal (μ : FiniteProbability X) (u : V) (g : X → ℝ) :
    expect μ (fun f => g (f u)) = ∑ z, μ.weight z * g z := by
  rw [integrateAt μ u]
  simp only [Function.update_self,expect, ← sum_mul, μ.sum_assignmentMass, one_mul]

theorem center (μ : FiniteProbability X) (W : SymmetricKernel X) (h : μ.mean W = 1) :
    (∑ t, μ.weight t * bias μ W t) = 0 := by
  unfold bias
  simp only [mul_sub,mul_one,sum_sub_distrib,μ.total]
  simp only [mul_sum]
  rw [sum_comm]
  have he : (∑ z, ∑ t, μ.weight t * (μ.weight z * W z t)) = μ.mean W := by
    unfold FiniteProbability.mean
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro t _
    ring
  rw [he,h,sub_self]

theorem isolatedEdge (μ : FiniteProbability X) (W : SymmetricKernel X)
    (hm : μ.mean W = 1) {u v : V} (h : v ≠ u)
    (S : Finset (Sym2 V)) (su : avoids u S) (sv : avoids v S) :
    moment μ W (insert s(u,v) S) = 0 := by
  have hn : s(u,v) ∉ S := fun h => su _ h (by simp)
  unfold moment
  simp only [prod_insert hn,SymmetricKernel.edgeValue_mk]
  change expect μ (fun f => (W (f u) (f v)-1)*remaining W S f) = 0
  rw [leaf μ W u v h _ (skip W su),integrateAt μ v]
  simp only [Function.update_self,skip W sv,← mul_assoc,← sum_mul,center μ W hm,
    zero_mul]
  simp [expect]

omit [Fintype V] [Fintype X] in
theorem smallRest (W : SymmetricKernel X) (hn : ∀ x y, 0 ≤ W x y)
    (hu : ∀ x y, W x y ≤ 4) (S : Finset (Sym2 V)) (hs : S.card ≤ 24) (f : V → X) :
    |remaining W S f| ≤ 2^48 := by
  unfold remaining
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _e ∈ S, (4:ℝ) := by
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro e _
      induction e using Sym2.inductionOn with
      | hf a b =>
        rw [SymmetricKernel.edgeValue_mk]
        exact abs_le.mpr ⟨by linarith [hn (f a) (f b)], by linarith [hu (f a) (f b)]⟩
    _ = 4^S.card := prod_const _
    _ ≤ (4:ℝ)^24 := pow_le_pow_right₀ (by norm_num) hs
    _ = 2^48 := by norm_num

theorem pair_bound (a b c : ℝ) (hc : |c| ≤ 2^48) :
    -(2^48 * (a^2+b^2)) ≤ a*(b*c) := by
  have h1 := neg_le_abs (a*(b*c))
  rw [abs_mul,abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left hc (mul_nonneg (abs_nonneg a) (abs_nonneg b))
  have h3 : |a| * |b| ≤ a^2+b^2 := by
    nlinarith [sq_nonneg (|a| - |b|),sq_abs a,sq_abs b,sq_nonneg a,sq_nonneg b]
  linarith

theorem twoLeaves (μ : FiniteProbability X) (W : SymmetricKernel X)
    (hn : ∀ x y, 0 ≤ W x y) (hu : ∀ x y, W x y ≤ 4)
    {u v a b : V} (hne : u ≠ v) (ha : a ≠ u) (ha' : a ≠ v) (hb : b ≠ u) (hb' : b ≠ v)
    (S : Finset (Sym2 V)) (hs : S.card ≤ 24) (su : avoids u S) (sv : avoids v S) :
    -(2^49 * variance μ W) ≤ moment μ W (insert s(u,a) (insert s(v,b) S)) := by
  have hn1 : s(u,a) ∉ insert s(v,b) S := by
    intro hh
    rcases mem_insert.mp hh with h|h
    · rcases Sym2.eq_iff.mp h with ⟨h,_⟩|⟨h,_⟩
      · exact hne h
      · exact hb h.symm
    · exact su _ h (by simp)
  have hn2 : s(v,b) ∉ S := fun h => sv _ h (by simp)
  have he : moment μ W (insert s(u,a) (insert s(v,b) S)) =
      expect μ (fun f => bias μ W (f b) * (bias μ W (f a) * remaining W S f)) := by
    unfold moment
    simp only [prod_insert hn1,prod_insert hn2,SymmetricKernel.edgeValue_mk]
    change expect μ (fun f => (W (f u) (f a)-1)*((W (f v) (f b)-1)*remaining W S f)) = _
    rw [leaf μ W u a ha _ (by
      intro f z
      simp only [Function.update_of_ne hne.symm,Function.update_of_ne hb,skip W su])]
    simp_rw [mul_left_comm (bias μ W _) (W _ _ - 1)]
    exact leaf μ W v b hb' _ (by
      intro f z
      simp only [Function.update_of_ne ha',skip W sv])
  rw [he]
  let g := fun t => bias μ W t ^ 2
  have ea : expect μ (fun f => g (f a)) = variance μ W := marginal μ a g
  have eb : expect μ (fun f => g (f b)) = variance μ W := marginal μ b g
  calc
    _ = expect μ (fun f => -(2^48*(g (f b) + g (f a)))) := by
      have hlin : expect μ (fun f => -(2^48*(g (f b) + g (f a)))) =
          -(2^48*(expect μ (fun f => g (f b)) + expect μ (fun f => g (f a)))) := by
        unfold expect
        rw [← sum_add_distrib, mul_sum,← sum_neg_distrib]
        apply sum_congr rfl
        intro f _
        ring
      rw [hlin,ea,eb]
      ring
    _ ≤ _ := sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
      (pair_bound _ _ _ (smallRest W hn hu S hs f)) (μ.assignmentMass_nonneg f)

#print axioms twoLeaves
#print axioms isolatedEdge
end BipartiteCommon
