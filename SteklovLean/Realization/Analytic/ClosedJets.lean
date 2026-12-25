module

public import SteklovLean.Realization.Analytic.BridgeJets

@[expose] public section

/-! **Jets up to the boundary.** A function with bounded derivatives up to order three on an open convex set of the plane extends, together with its derivatives up to order two, to the closure;
the extended jets satisfy the relations `IsJet` on the closure and keep the Hölder bounds. This is used at the edge of the surface, where the charts are controlled only from inside. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Analytic.Jets
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Hölder bounds pass to the closure. -/
theorem HB.closure {P : Type} [PseudoMetricSpace P] {D : Set P} {α B : ℝ} {f : P → ℝ} (hα : 0 ≤ α) (hf : Continuous f) (h : HB D (hd α) B f) : HB (closure D) (hd α) B f := by
  have c1 (x : P) : Continuous fun y => B * hd α x y := continuous_const.mul ((continuous_const.dist continuous_id).rpow_const fun _ => .inr hα)
  have c2 (y : P) : Continuous fun x => B * hd α x y := continuous_const.mul ((continuous_id.dist continuous_const).rpow_const fun _ => .inr hα)
  have s1 : ∀ x ∈ D, ∀ y ∈ _root_.closure D, |f x - f y| ≤ B * hd α x y := fun x hx =>
    closure_minimal (t := {y | |f x - f y| ≤ B * hd α x y}) (fun y hy => h.incr x hx y hy) (isClosed_le (by fun_prop) (c1 x))
  exact ⟨closure_minimal (t := {x | |f x| ≤ B}) h.bound (isClosed_le (by fun_prop) continuous_const), fun x hx y hy =>
    closure_minimal (s := D) (t := {x | |f x - f y| ≤ B * hd α x y}) (fun x hx => s1 x hx y hy) (isClosed_le (by fun_prop) (c2 y)) hx⟩

section ext
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {D : Set (ℝ × ℝ)}

/-- A function with bounded derivative on a convex open set extends continuously to the plane. -/
theorem exists_extension {g : ℝ × ℝ → G} {B : ℝ} (hD : Convex ℝ D) (hd : ∀ x ∈ D, DifferentiableAt ℝ g x) (hb : ∀ x ∈ D, ‖fderiv ℝ g x‖ ≤ B) :
    ∃ g' : ℝ × ℝ → G, Continuous g' ∧ EqOn g g' D := by
  have l : LipschitzOnWith B.toNNReal g D := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (hD.norm_image_sub_le_of_norm_fderiv_le hd hb hy hx).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal B) (norm_nonneg _))
  obtain ⟨g', h1, h2⟩ := l.extend_finite_dimension
  exact ⟨g', h1.continuous, h2⟩

omit [FiniteDimensional ℝ G] in
/-- The derivative of the extension on the closure. -/
theorem extension_hasFDerivWithinAt {g g' : ℝ × ℝ → G} {g₁ : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] G} (hD : Convex ℝ D) (hDo : IsOpen D) (hd : ∀ x ∈ D, DifferentiableAt ℝ g x)
    (c : Continuous g') (e : EqOn g g' D) (c₁ : Continuous g₁) (e₁ : EqOn (fderiv ℝ g) g₁ D) {p : ℝ × ℝ} : HasFDerivWithinAt g' (g₁ p) (closure D) p := by
  have ev (x) (hx : x ∈ D) : g' =ᶠ[𝓝 x] g := by filter_upwards [hDo.mem_nhds hx] with y hy using (e hy).symm
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv (fun x hx => ((hd x hx).congr_of_eventuallyEq (ev x hx)).differentiableWithinAt) hD hDo (fun y _ => c.continuousWithinAt) ?_
  refine (c₁.continuousWithinAt (s := D) (x := p)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [(ev x hx).fderiv_eq, e₁ hx]
end ext

/-- **The jets on the closure.** -/
theorem C3Bound.exists_closed_jet {ι : Type} [Fintype ι] {D : Set (ℝ × ℝ)} {α B : ℝ} {f : ℝ × ℝ → EuclideanSpace ℝ ι} (hD : IsOpen D) (hDc : Convex ℝ D) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hB : 0 ≤ B)
    (h : C3Bound D B f) : ∃ J : ι → Fin 6 → ℝ × ℝ → ℝ, (∀ k, IsJet (closure D) (J k)) ∧ (∀ k m, Continuous (J k m)) ∧ (∀ k m, HB (closure D) (hd α) (2 * B) (J k m)) ∧
      ∀ k m, EqOn (jetOf f k m) (J k m) D := by
  have cd (x) (hx : x ∈ D) : ContDiffAt ℝ 3 f x := h.smooth.contDiffAt (hD.mem_nhds hx)
  have c1 (x) (hx : x ∈ D) : ContDiffAt ℝ 2 (fderiv ℝ f) x := (cd x hx).fderiv_right (by norm_num)
  have c2 (x) (hx : x ∈ D) : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) x := (c1 x hx).fderiv_right (by norm_num)
  have d0 (x) (hx : x ∈ D) := (cd x hx).differentiableAt (by norm_num)
  have d1 (x) (hx : x ∈ D) := (c1 x hx).differentiableAt (by norm_num)
  have d2 (x) (hx : x ∈ D) := (c2 x hx).differentiableAt (by norm_num)
  obtain ⟨g₀, a0, e0⟩ := exists_extension hDc d0 fun x hx => by rw [← norm_iteratedFDeriv_one]; exact h.bound 1 (by norm_num) x hx
  obtain ⟨g₁, a1, e1⟩ := exists_extension hDc d1 fun x hx => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact h.bound 2 (by norm_num) x hx
  obtain ⟨g₂, a2, e2⟩ := exists_extension hDc d2 fun x hx => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]; exact h.bound 3 (by norm_num) x hx
  have h0 {p} (_ : p ∈ closure D) := extension_hasFDerivWithinAt (p := p) hDc hD d0 a0 e0 a1 e1
  have h1 {p} (_ : p ∈ closure D) := extension_hasFDerivWithinAt (p := p) hDc hD d1 a1 e1 a2 e2
  have sy : ∀ p ∈ closure D, g₂ p (1, 0) (0, 1) = g₂ p (0, 1) (1, 0) := by
    refine closure_minimal (fun p hp => ?_) (isClosed_eq (by fun_prop) (by fun_prop))
    change g₂ p (1, 0) (0, 1) = g₂ p (0, 1) (1, 0)
    rw [← e2 hp]
    exact ((cd p hp).isSymmSndFDerivAt (by simp; norm_num)) (1, 0) (0, 1)
  let J : ι → Fin 6 → ℝ × ℝ → ℝ := fun k m p =>
    (![g₀ p, g₁ p (1, 0), g₁ p (0, 1), g₂ p (1, 0) (1, 0), g₂ p (0, 1) (1, 0), g₂ p (0, 1) (0, 1)] : Fin 6 → EuclideanSpace ℝ ι) m k
  have cJ (k m) : Continuous (J k m) := by
    fin_cases m <;> simp only [J] <;> fun_prop
  have eJ (k m) : EqOn (jetOf f k m) (J k m) D := fun p hp => by
    fin_cases m <;> simp [J, jetOf, ← e0 hp, ← e1 hp, ← e2 hp]
  -- lines
  have l1 (p : ℝ × ℝ) : HasDerivWithinAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : ℝ)) {t | (t, p.2) ∈ closure D} p.1 := ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)).hasDerivWithinAt
  have l2 (p : ℝ × ℝ) : HasDerivWithinAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) {t | (p.1, t) ∈ closure D} p.2 := ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)).hasDerivWithinAt
  have pr (k : ι) (y : EuclideanSpace ℝ ι) : HasFDerivAt (fun z : EuclideanSpace ℝ ι => z k) (EuclideanSpace.proj (𝕜 := ℝ) k) y := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have ap (v : ℝ × ℝ) (L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ ι) : HasFDerivAt (fun T : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ ι => T v) (ContinuousLinearMap.apply ℝ _ v) L :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) v).hasFDerivAt
  refine ⟨J, fun k => ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, cJ, fun k m => ?_, eJ⟩
  · exact (pr k _).comp_hasDerivWithinAt p.1 ((h0 hp).comp_hasDerivWithinAt p.1 (l1 p) fun t ht => ht)
  · exact (pr k _).comp_hasDerivWithinAt p.2 ((h0 hp).comp_hasDerivWithinAt p.2 (l2 p) fun t ht => ht)
  · exact (pr k _).comp_hasDerivWithinAt p.1 ((ap (1, 0) _).comp_hasDerivWithinAt p.1 ((h1 hp).comp_hasDerivWithinAt p.1 (l1 p) fun t ht => ht))
  · exact (pr k _).comp_hasDerivWithinAt p.2 ((ap (1, 0) _).comp_hasDerivWithinAt p.2 ((h1 hp).comp_hasDerivWithinAt p.2 (l2 p) fun t ht => ht))
  · refine ((pr k _).comp_hasDerivWithinAt p.1 ((ap (0, 1) _).comp_hasDerivWithinAt p.1 ((h1 hp).comp_hasDerivWithinAt p.1 (l1 p) fun t ht => ht))).congr_deriv ?_
    exact congrArg (fun z : EuclideanSpace ℝ ι => z k) (sy p hp)
  · exact (pr k _).comp_hasDerivWithinAt p.2 ((ap (0, 1) _).comp_hasDerivWithinAt p.2 ((h1 hp).comp_hasDerivWithinAt p.2 (l2 p) fun t ht => ht))
  · exact HB.closure hα (cJ k m) ((HB_jetOf hα hα1 hB hDc hD h.smooth h.bound k m).congr fun p hp => (eJ k m hp).symm)


end Steklov.Realization.Analytic.Jets
