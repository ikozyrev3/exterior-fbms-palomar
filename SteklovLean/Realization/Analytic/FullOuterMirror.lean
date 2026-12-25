module

public import SteklovLean.Realization.Analytic.FullBridgeMirror

@[expose] public section

/-! **The outer heights at the full centres `i` and `-i` are reflected.** The sheet of a doubling over the shell of a full centre is `p + f(p) N(p)`, and all three terms are carried to each other by the reflection `θ ↦ -θ`. The graph at a centre is determined by the points of the sheet
(`full_outer_height`), so the graph at `-i` is the reflected graph at `i` (`fullGraphs_mirror`). -/
noncomputable section
open Set Filter Topology
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.FraserSargentProperEmbedding
namespace Steklov.Realization.Analytic
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Mir" => SteklovLean.Realization.Flux.mirror

theorem circle_neg (φ : AddCircle (2 * Real.pi)) : ((AddCircle.homeomorphCircle' (-φ) : Circle) : ℂ).re = ((AddCircle.homeomorphCircle' φ : Circle) : ℂ).re ∧
    ((AddCircle.homeomorphCircle' (-φ) : Circle) : ℂ).im = -((AddCircle.homeomorphCircle' φ : Circle) : ℂ).im := by
  induction φ using QuotientAddGroup.induction_on with | H b => ?_
  have e (x : ℝ) : ((AddCircle.homeomorphCircle' (x : AddCircle (2 * Real.pi)) : Circle) : ℂ).re = Real.cos x ∧ ((AddCircle.homeomorphCircle' (x : AddCircle (2 * Real.pi)) : Circle) : ℂ).im = Real.sin x := by
    rw [AddCircle.homeomorphCircle'_apply_mk]
    simp [Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have s : -((b : ℝ) : AddCircle (2 * Real.pi)) = ((-b : ℝ) : AddCircle (2 * Real.pi)) := (AddCircle.coe_neg _).symm
  constructor
  · refine ((congrArg (fun z : AddCircle (2 * Real.pi) => ((AddCircle.homeomorphCircle' z : Circle) : ℂ).re) s).trans (e _).1).trans ?_
    rw [Real.cos_neg]; exact (e b).1.symm
  · refine ((congrArg (fun z : AddCircle (2 * Real.pi) => ((AddCircle.homeomorphCircle' z : Circle) : ℂ).im) s).trans (e _).2).trans ?_
    rw [Real.sin_neg]; exact congrArg Neg.neg (e b).2.symm

theorem position_reflected (c : ℝ) (q : HalfCylinder (Real.artanh c)) : annulusCylinderPosition c (cylinderAngularReflection q) = Mir (annulusCylinderPosition c q) := by
  obtain ⟨h1, h2⟩ := circle_neg q.2
  ext i
  fin_cases i
  · exact congrArg (annulusRadius c q.1 * ·) h1
  · exact (congrArg (annulusRadius c q.1 * ·) h2).trans (mul_neg _ _)
  · rfl

theorem normal_reflected (c : ℝ) (q : HalfCylinder (Real.artanh c)) : articleAnnulusCylinderNormal c (cylinderAngularReflection q) = Mir (articleAnnulusCylinderNormal c q) := by
  obtain ⟨h1, h2⟩ := circle_neg q.2
  ext i
  fin_cases i
  · exact congrArg (-(Real.cosh (q.1 : ℝ))⁻¹ * ·) h1
  · exact (congrArg (-(Real.cosh (q.1 : ℝ))⁻¹ * ·) h2).trans (mul_neg _ _)
  · rfl

theorem mirror_norm_sub (u v : E3) : dist (Mir u) (Mir v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← SteklovLean.Realization.Flux.mirror_sub, SteklovLean.Realization.Flux.mirror_norm]

theorem fullShell_reflected {c ρ : ℝ} {p q : HalfCylinder (Real.artanh c)} (hq : q ∈ fullShell p ρ) : cylinderAngularReflection q ∈ fullShell (cylinderAngularReflection p) ρ := by
  have e : centreDistance (cylinderAngularReflection p) (cylinderAngularReflection q) = centreDistance p q := by
    unfold centreDistance
    rw [position_reflected, position_reflected, mirror_norm_sub]
  exact ⟨e ▸ hq.1, e ▸ hq.2⟩

/-- **The outer graphs at the centres `i` and `-i` are reflected.** -/
theorem fullGraphs_mirror : ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (hc : 0 < c) (hc1 : c < 1), 1 / 4 ≤ neckScale c → ∀ {γ b : ℕ} [NeZero γ] [NeZero b] {τ d : ℝ} {A : FiniteDoublingData c (ZMod γ) (ZMod b)}, FiniteDoublingDataReflected A → 0 < τ →
    Real.sqrt τ ≤ δ → fullShellControl A τ d 1 → fullShellDifference A τ d → ∀ (h : fullGraphs A τ d) (i : ZMod γ) (s : ℝ), ∀ x ∈ fullAnnulus (Real.sqrt τ), h.outer hc hc1 (-i) s (flp x) = h.outer hc hc1 i s x := by
  obtain ⟨δ, hδ, H⟩ := full_outer_height
  refine ⟨δ, hδ, fun {c} hc hc1 hn γ b _ _ τ d A hA ht hτ ctrl diff h i s x hx => ?_⟩
  unfold fullGraphs.outer
  generalize (if s < 0 then (0 : Fin 2) else 1) = k
  obtain ⟨_, _, hm, he, _⟩ := (h hc hc1 k i).choose_spec.choose_spec
  set g := (h hc hc1 k i).choose
  let v := h.graph hc hc1 k i
  let f := doublingSheets τ d A k
  have pole : (A.fullPole (-i)).val = cylinderAngularReflection (A.fullPole i).val := hA.2.2.1 i
  have hq := hm hx
  have eg : fullPlace hc hc1 (A.fullPole i).val (articlePregluingVerticalGraphPoint v x) = outerSheet c f (g x) := he _ hx
  have hq' : cylinderAngularReflection (g x) ∈ fullShell (A.fullPole (-i)).val (Real.sqrt τ) := pole ▸ fullShell_reflected hq
  have ff : f (cylinderAngularReflection (g x)) = f (g x) := by
    simp only [f, doublingSheets, finiteDoublingField_reflection τ d A hA]
  have hn1 (q : HalfCylinder (Real.artanh c)) : ‖articleAnnulusCylinderNormal c q‖ = 1 := by
    have := articleAnnulusCylinderNormal_unit c q
    rw [real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  have F1 := AnnulusGraph.relative_flat (p := annulusCylinderPosition c (g x)) (v := articleAnnulusCylinderNormal c (g x)) (h := f (g x)) (by rw [hn1, mul_one]; exact (ctrl k i).2.2.1 _ hq)
  have F2 := AnnulusGraph.relative_flat (p := annulusCylinderPosition c (cylinderAngularReflection (g x))) (v := articleAnnulusCylinderNormal c (cylinderAngularReflection (g x))) (h := f (cylinderAngularReflection (g x)))
    (by rw [hn1, mul_one]; exact (ctrl k (-i)).2.2.1 _ hq')
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x.1, -x.2]
  have hy : ((y 0, y 1) : Pl) = flp x := rfl
  have hy' : ((y 0, y 1) : Pl) ∈ fullAnnulus (Real.sqrt τ) := by
    rw [hy]
    change articlePregluingRadiusSq (flp x) ∈ Icc (Real.sqrt τ ^ 2) ((4 * Real.sqrt τ) ^ 2)
    rw [radiusSq_flp]
    exact hx
  have pt : AuxGraph.chart false (fullFrameAt hc hc1 (A.fullPole (-i)).val) (AuxGraph.emb y (v x)) = fullPlace hc hc1 (A.fullPole (-i)).val (Mir (articlePregluingVerticalGraphPoint v x)) := by
    have : AuxGraph.emb y (v x) = Mir (articlePregluingVerticalGraphPoint v x) := by
      ext k
      fin_cases k <;> simp [y, AuxGraph.emb, sphereChartHorizontalInclusion, sphereChartVertical, articlePregluingVerticalGraphPoint, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3]
    rw [this]; rfl
  have E : AnnulusGraph.ExpEndpoint (annulusCylinderPosition c (cylinderAngularReflection (g x))) (articleAnnulusCylinderNormal c (cylinderAngularReflection (g x))) (f (cylinderAngularReflection (g x)))
      (AuxGraph.chart false (fullFrameAt hc hc1 (A.fullPole (-i)).val) (AuxGraph.emb y (v x))) := by
    refine (F2.2.1 _).mpr ?_
    have m : fullPlace hc hc1 (A.fullPole (-i)).val (Mir (articlePregluingVerticalGraphPoint v x)) = Mir (fullPlace hc hc1 (A.fullPole i).val (articlePregluingVerticalGraphPoint v x)) := by
      rw [pole]; exact fullPlace_mirror hc hc1 _ _
    rw [pt, m, eg, ff, position_reflected, normal_reflected]
    have l := SteklovLean.Realization.Flux.mirror_linear 1 (f (g x)) (annulusCylinderPosition c (g x)) (articleAnnulusCylinderNormal c (g x))
    rw [one_smul, one_smul] at l
    exact l.symm.trans (congrArg _ F1.1.symm)
  exact (congrArg (h.graph hc hc1 k (-i)) hy.symm).trans (H hc hc1 hn ht hτ ctrl diff h k (-i) y hy' _ hq' _ E)


end Steklov.Realization.Analytic
