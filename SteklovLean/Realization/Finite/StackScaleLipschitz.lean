module

public import SteklovLean.Realization.Finite.ArticleStackingScale
public import SteklovLean.Realization.Finite.NormalChartTaylorTransfer

@[expose] public section

/-!
# Lipschitz bound for the scale function on the sheets of a stacking

On a sheet the scale function is `λ(t)`, corrected near the centres by one fixed cutoff. It is therefore
Lipschitz with respect to the ambient distance and `λ`, with a constant that depends only on `δ` and an
upper bound for `λ`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale

theorem flatRadius_lipschitz (x y : ℝ × ℝ) :
    |flatRadius x-flatRadius y| ≤ |x.1-y.1|+|x.2-y.2| := by
  have e (z : ℝ × ℝ) : flatRadius z = ‖(⟨z.1,z.2⟩ : ℂ)‖ := by
    rw [Complex.norm_def,Complex.normSq_apply]
    unfold flatRadius articlePregluingRadiusSq
    congr 1
    ring
  rw [e,e]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq (by simp))

/-- The horizontal radius in a moved chart is bounded and Lipschitz near the centre, uniformly in the
centre. -/
theorem stackRadius_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ (θ : Real.Angle) (b p : ℝ) (X Y : ExteriorAmbient),
    ‖X-stackPoint θ b p‖ ≤ 1/4 → ‖Y-stackPoint θ b p‖ ≤ 1/4 →
    |stackRadius θ b p X| ≤ 1 ∧ |stackRadius θ b p X-stackRadius θ b p Y| ≤ L*‖X-Y‖ := by
  obtain ⟨L,_,hL,_,d₁,_,d₂⟩ := sphereChartInverse_uniform_derivatives
  refine ⟨2*L,by positivity,fun θ b p X Y hX hY => ?_⟩
  let T := (stackFrame θ b p).symm
  have eZ : T (stackPoint θ b p) = sphereChartXAxis := (stackFrame θ b p).symm_apply_apply _
  have near (W : ExteriorAmbient) : ‖T W-sphereChartXAxis‖ = ‖W-stackPoint θ b p‖ := by
    rw [← eZ,← map_sub,T.norm_map]
  have mem (W : ExteriorAmbient) (h : ‖W-stackPoint θ b p‖ ≤ 1/4) :
      T W ∈ closedBall sphereChartXAxis (1/4 : ℝ) := by
    rw [mem_closedBall,dist_eq_norm,near]; exact h
  constructor
  · obtain ⟨_,h⟩ := sphereChartInverse_small le_rfl ((near X).trans_le hX)
    have h₀ := h 0
    have h₁ := h 1
    change |√(articlePregluingRadiusSq (chartPlane (T X)))| ≤ 1
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_one.mpr ?_
    change (sphereChartInverse (T X)).ofLp 0^2+(sphereChartInverse (T X)).ofLp 1^2 ≤ 1
    have q (t : ℝ) (ht : |t| ≤ 2*(1/4)) : t^2 ≤ 1/4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg t]
    linarith [q _ h₀,q _ h₁]
  · have h := (convex_closedBall sphereChartXAxis (1/4 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
      d₂ d₁ (mem Y hY) (mem X hX)
    rw [← map_sub,T.norm_map] at h
    have c (i : Fin 3) : |(sphereChartInverse (T X)).ofLp i-(sphereChartInverse (T Y)).ofLp i| ≤
        L*‖X-Y‖ := by
      have := PiLp.norm_apply_le (sphereChartInverse (T X)-sphereChartInverse (T Y)) i
      rw [Real.norm_eq_abs] at this
      exact this.trans h
    refine (flatRadius_lipschitz _ _).trans ?_
    have c₀ := c 0
    have c₁ := c 1
    change |(sphereChartInverse (T X)).ofLp 0-(sphereChartInverse (T Y)).ofLp 0|+
      |(sphereChartInverse (T X)).ofLp 1-(sphereChartInverse (T Y)).ofLp 1| ≤ _
    linarith

theorem stackBump_zero {δ : ℝ} (h : 0 < δ) {Y : ExteriorAmbient} (hY : 2*δ ≤ ‖Y‖) :
    stackBump δ Y = 0 := by
  rw [← sub_zero Y,stackBump_eq h]
  exact ContDiffBump.zero_of_le_dist _ (by rw [dist_zero_right]; exact hY)

theorem stackBump_unit {δ : ℝ} (h : 0 < δ) (Y : ExteriorAmbient) : stackBump δ Y ∈ Icc (0:ℝ) 1 := by
  rw [← sub_zero Y,stackBump_eq h]
  exact ⟨ContDiffBump.nonneg _,ContDiffBump.le_one _⟩

theorem stackBump_lipschitz {δ : ℝ} (h : 0 < δ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ X Y : ExteriorAmbient,
    |stackBump δ X-stackBump δ Y| ≤ L*‖X-Y‖ := by
  have hs : HasCompactSupport (stackBump δ) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ExteriorAmbient) (2*δ)) fun X hX =>
      stackBump_zero h (by
        rw [mem_closedBall_zero_iff] at hX
        exact (not_le.mp hX).le)
  obtain ⟨C,hC⟩ := (stackBump_contDiff δ).lipschitzWith_of_hasCompactSupport hs (by simp)
  refine ⟨C,C.2,fun X Y => ?_⟩
  have := hC.dist_le_mul X Y
  rwa [Real.dist_eq,dist_eq_norm] at this

/-- **Lipschitz bound for the scale function of a stacking on one sheet.** -/
theorem stackingScale_lipschitz {δ Λ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
      {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ : ℝ} {u : ℕ → stackCylinder → ℝ}
      {D : (i : ℕ) → Fin (N i) → StackHalfBridge}
      {s : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
      stackingScale a o p ell ρ δ u D s R →
      ∀ k ∈ Finset.Icc 1 ell, ∀ q ∈ stackCut a o p ell ρ k (u k), ∀ q' ∈ stackCut a o p ell ρ k (u k),
        annulusRadius (4/5) q.1 ≤ Λ → annulusRadius (4/5) q'.1 ≤ Λ →
        |R (outerSheet (4/5) (u k) q)-R (outerSheet (4/5) (u k) q')| ≤
          K*(‖outerSheet (4/5) (u k) q-outerSheet (4/5) (u k) q'‖+
            |annulusRadius (4/5) q.1-annulusRadius (4/5) q'.1|) := by
  obtain ⟨A,hA,rad⟩ := stackRadius_lipschitz
  obtain ⟨B,hB,bmp⟩ := stackBump_lipschitz hδ
  refine ⟨1+2*(B*(1+Λ))+A,by linarith [mul_nonneg hB (by linarith : (0:ℝ) ≤ 1+Λ)],?_⟩
  intro N a o p ell ρ u D s R hR k hk q hq q' hq' hl hl'
  obtain ⟨_,_,H⟩ := hR
  have l0 (t : ℝ) : 0 ≤ annulusRadius (4/5) t := (annulusRadius_pos (by norm_num) (by norm_num) t).le
  set l := annulusRadius (4/5) q.1 with el
  set l' := annulusRadius (4/5) q'.1 with el'
  have pl : 0 ≤ l := l0 _
  have pl' : 0 ≤ l' := l0 _
  have BΛ : 0 ≤ B*(1+Λ) := mul_nonneg hB (by linarith)
  let X := outerSheet (4/5) (u k) q
  let Y := outerSheet (4/5) (u k) q'
  have d0 : 0 ≤ ‖X-Y‖ := norm_nonneg _
  let P := fun (i : ℕ) (j : Fin (N i)) => stackPoint (a i j) (o i j) (p i j)
  by_cases both : ∃ i ∈ Finset.Ioo 0 ell, (i = k-1 ∨ i = k) ∧ ∃ j, ‖X-P i j‖ < 2*δ ∧ ‖Y-P i j‖ < 2*δ
  · obtain ⟨i,hi,hik,j,h₁,h₂⟩ := both
    have e₁ := (H k hk q hq).2.2.2 i hi hik j h₁
    have e₂ := (H k hk q' hq').2.2.2 i hi hik j h₂
    obtain ⟨r₁,r₂⟩ := rad (a i j) (o i j) (p i j) X Y (by change ‖X-P i j‖ ≤ _; linarith)
      (by change ‖Y-P i j‖ ≤ _; linarith)
    obtain ⟨r₃,_⟩ := rad (a i j) (o i j) (p i j) Y Y (by change ‖Y-P i j‖ ≤ _; linarith)
      (by change ‖Y-P i j‖ ≤ _; linarith)
    have b := bmp (X-P i j) (Y-P i j)
    rw [sub_sub_sub_cancel_right] at b
    obtain ⟨b₀,b₁⟩ := stackBump_unit hδ (X-P i j)
    change R X = l*(1-stackBump δ (X-P i j))+stackBump δ (X-P i j)*stackRadius (a i j) (o i j) (p i j) X at e₁
    change R Y = l'*(1-stackBump δ (Y-P i j))+stackBump δ (Y-P i j)*stackRadius (a i j) (o i j) (p i j) Y at e₂
    change |R X-R Y| ≤ (1+2*(B*(1+Λ))+A)*(‖X-Y‖+|l-l'|)
    rw [e₁,e₂]
    generalize stackBump δ (X-P i j) = β at b b₀ b₁ ⊢
    generalize stackBump δ (Y-P i j) = β' at b ⊢
    generalize stackRadius (a i j) (o i j) (p i j) X = r at r₁ r₂ ⊢
    generalize stackRadius (a i j) (o i j) (p i j) Y = r' at r₂ r₃ ⊢
    have t₁ : |(l-l')*(1-β)| ≤ |l-l'| := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-β)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
    have t₂ : |(β-β')*(r'-l')| ≤ B*‖X-Y‖*(1+Λ) := by
      rw [abs_mul]
      refine mul_le_mul b ?_ (abs_nonneg _) (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg pl']
      linarith
    have t₃ : |β*(r-r')| ≤ A*‖X-Y‖ := by
      rw [abs_mul,abs_of_nonneg b₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) b₁).trans r₂
    have e : l*(1-β)+β*r-(l'*(1-β')+β'*r') = (l-l')*(1-β)+(β-β')*(r'-l')+β*(r-r') := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have s₁ := mul_nonneg BΛ d0
    have s₂ := mul_nonneg BΛ (abs_nonneg (l-l'))
    have s₃ := mul_nonneg hA (abs_nonneg (l-l'))
    have : (1+2*(B*(1+Λ))+A)*(‖X-Y‖+|l-l'|) = ‖X-Y‖+|l-l'|+2*(B*(1+Λ)*‖X-Y‖)+2*(B*(1+Λ)*|l-l'|)+
      A*‖X-Y‖+A*|l-l'| := by ring
    rw [this]
    linarith
  · have one (x y : stackCylinder) (hx : x ∈ stackCut a o p ell ρ k (u k))
        (hxl : annulusRadius (4/5) x.1 ≤ Λ)
        (no : ∀ i ∈ Finset.Ioo 0 ell, (i = k-1 ∨ i = k) → ∀ j,
          ‖outerSheet (4/5) (u k) x-P i j‖ < 2*δ → 2*δ ≤ ‖outerSheet (4/5) (u k) y-P i j‖) :
        |R (outerSheet (4/5) (u k) x)-annulusRadius (4/5) x.1| ≤
          B*(1+Λ)*‖outerSheet (4/5) (u k) x-outerSheet (4/5) (u k) y‖ := by
      by_cases ex : ∃ i ∈ Finset.Ioo 0 ell, (i = k-1 ∨ i = k) ∧ ∃ j,
          ‖outerSheet (4/5) (u k) x-P i j‖ < 2*δ
      · obtain ⟨i,hi,hik,j,h₁⟩ := ex
        have e₁ := (H k hk x hx).2.2.2 i hi hik j h₁
        have z := stackBump_zero hδ (no i hi hik j h₁)
        have b := bmp (outerSheet (4/5) (u k) x-P i j) (outerSheet (4/5) (u k) y-P i j)
        rw [sub_sub_sub_cancel_right,z,sub_zero] at b
        obtain ⟨r₁,_⟩ := rad (a i j) (o i j) (p i j) (outerSheet (4/5) (u k) x)
          (outerSheet (4/5) (u k) x) (by change ‖_-P i j‖ ≤ _; linarith)
          (by change ‖_-P i j‖ ≤ _; linarith)
        rw [e₁]
        change |annulusRadius (4/5) x.1*(1-stackBump δ (outerSheet (4/5) (u k) x-P i j))+
          stackBump δ (outerSheet (4/5) (u k) x-P i j)*stackRadius (a i j) (o i j) (p i j)
            (outerSheet (4/5) (u k) x)-annulusRadius (4/5) x.1| ≤ _
        have pm := l0 x.1
        generalize stackBump δ (outerSheet (4/5) (u k) x-P i j) = β at b ⊢
        generalize stackRadius (a i j) (o i j) (p i j) (outerSheet (4/5) (u k) x) = r at r₁ ⊢
        generalize annulusRadius (4/5) x.1 = m at hxl pm ⊢
        have e : m*(1-β)+β*r-m = β*(r-m) := by ring
        rw [e,abs_mul]
        refine (mul_le_mul b (c := |r-m|) (d := 1+Λ) ?_ (abs_nonneg _) (by positivity)).trans
          (le_of_eq (by ring))
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg pm]
        linarith
      · have := (H k hk x hx).2.1 fun i hi hik j => by
          by_contra! h
          exact ex ⟨i,hi,hik,j,h⟩
        rw [this,sub_self,abs_zero]
        positivity
    have h₁ := one q q' hq hl fun i hi hik j h => by
      by_contra! h'
      exact both ⟨i,hi,hik,j,h,h'⟩
    have h₂ := one q' q hq' hl' fun i hi hik j h => by
      by_contra! h'
      exact both ⟨i,hi,hik,j,h',h⟩
    rw [norm_sub_rev] at h₂
    change |R X-l| ≤ B*(1+Λ)*‖X-Y‖ at h₁
    change |R Y-l'| ≤ B*(1+Λ)*‖X-Y‖ at h₂
    change |R X-R Y| ≤ (1+2*(B*(1+Λ))+A)*(‖X-Y‖+|l-l'|)
    have e : R X-R Y = (R X-l)+(l-l')+(-(R Y-l')) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    have s₂ := mul_nonneg BΛ (abs_nonneg (l-l'))
    have s₃ := mul_nonneg hA (abs_nonneg (l-l'))
    have s₄ := mul_nonneg hA d0
    have : (1+2*(B*(1+Λ))+A)*(‖X-Y‖+|l-l'|) = ‖X-Y‖+|l-l'|+2*(B*(1+Λ)*‖X-Y‖)+2*(B*(1+Λ)*|l-l'|)+
      A*‖X-Y‖+A*|l-l'| := by ring
    rw [this]
    linarith

end SteklovLean.Realization.Finite.BridgeScale
