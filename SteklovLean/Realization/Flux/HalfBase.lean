module

public import SteklovLean.Realization.Finite.StackCollarNhds
public import SteklovLean.Realization.Flux.CutFlux

@[expose] public section

/-!
# The base at a half centre is symmetric

The reflection `y ↦ -y` of the chart of a half centre is a symmetry of the annulus, so the height of the base over the tangent
plane is even in `y` (`base_even`). Hence its trace on the cut is symmetric (`base_trace_mirror`), and the base has zero flux
through the half cut for the rotation field.
-/

noncomputable section
open Set Filter Topology Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

/-- The reflection of the plane. -/
def flip (x : Plane) : Plane := (x.1,-x.2)

theorem flip_norm (x : Plane) : ‖flip x‖ = ‖x‖ := by simp [flip,Prod.norm_def]

theorem halfFrame_apply_rot (c : ℝ) (θ : Real.Angle) (X : E3) : ∃ A : ℝ → ℝ → ℝ, ∃ C : ℝ → ℝ → ℝ, ∀ Y : E3,
    halfFrame c θ Y = articleAnnulusAzimuthRotation (θ.toReal : Real.Angle)
      (vec3 (A (Y.ofLp 0) (Y.ofLp 2)) (Y.ofLp 1) (C (Y.ofLp 0) (Y.ofLp 2))) := by
  let f := articleHalfRecenteringCandidateFirst (articleAnnulusBoundaryChartDisplacement c)
  let g := articleHalfRecenteringCandidateSine (articleAnnulusBoundaryChartDisplacement c)
  refine ⟨fun a b => f*a-g*b,fun a b => g*a+f*b,fun Y => ?_⟩
  change articleAnnulusAzimuthRotation _ ((articleHalfRecenteringQTransposeLinearIsometryEquiv _ 0).symm Y) = _
  rw [frame_columns]
  congr 1
  ext i
  fin_cases i <;> simp [vec3,articleHalfRecenteringQColumn0,articleHalfRecenteringQColumn1,articleHalfRecenteringQColumn2,
    articleHalfRecenteringQMeridian,f,g,sphereChartXAxis] <;> ring

/-- The annulus is symmetric in the frame of a half centre. -/
theorem frame_mirror (c : ℝ) (θ : Real.Angle) (t φ : ℝ) :
    (halfFrame c θ).symm (annulusPosition c t (θ.toReal-φ)) = mirror ((halfFrame c θ).symm (annulusPosition c t (θ.toReal+φ))) := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  set X := (halfFrame c θ).symm (annulusPosition c t (θ.toReal+φ)) with hX
  obtain ⟨A,C,h⟩ := halfFrame_apply_rot c θ X
  have rot (ψ : ℝ) : annulusPosition c t (θ.toReal+ψ) = articleAnnulusAzimuthRotation (θ.toReal : Real.Angle)
      (vec3 (annulusRadius c t*Real.cos ψ) (annulusRadius c t*Real.sin ψ) (annulusHeight c t)) := by
    ext i
    fin_cases i <;> simp [annulusPosition,annulusCoordinates,articleAnnulusAzimuthRotation,vec3,Real.cos_add,Real.sin_add] <;>
      ring
  have e : halfFrame c θ X = annulusPosition c t (θ.toReal+φ) := (halfFrame c θ).apply_symm_apply _
  rw [h,rot] at e
  have inj := (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ.toReal : Real.Angle)).injective e
  have c₀ := congrArg (fun v : E3 => v.ofLp 0) inj
  have c₁ := congrArg (fun v : E3 => v.ofLp 1) inj
  have c₂ := congrArg (fun v : E3 => v.ofLp 2) inj
  simp at c₀ c₁ c₂
  rw [h,sub_eq_add_neg,rot]
  congr 1
  simp only [mirror]
  ext i
  fin_cases i <;> simp [vec3,c₀,c₁,c₂]

theorem mirror_inverse (X : E3) : sphereChartInverse (mirror X) = mirror (sphereChartInverse X) := by
  have a : mirror X+sphereChartXAxis = mirror (X+sphereChartXAxis) := by
    have := mirror_linear 1 1 X sphereChartXAxis
    simpa [mirror_axis] using this.symm
  have b : sphereChartInverseNumerator (mirror X) = mirror (sphereChartInverseNumerator X) := by
    unfold sphereChartInverseNumerator
    rw [mirror_norm]
    ext i
    fin_cases i <;> simp [mirror,vec3]
  unfold sphereChartInverse
  rw [a,mirror_norm,b,mirror_smul]

/-- The reflection in the native coordinates of a half centre. -/
theorem native_flip (c : ℝ) (θ : Real.Angle) (w : Plane) :
    nativeBoundaryHorizontal c θ.toReal (flip w) = flip (nativeBoundaryHorizontal c θ.toReal w) ∧
      nativeBoundaryChartHeight c θ.toReal (flip w) = nativeBoundaryChartHeight c θ.toReal w := by
  have key : articleActualAnnulusChart c θ.toReal 0 (Real.artanh c+w.1) (θ.toReal+-w.2) =
      mirror (articleActualAnnulusChart c θ.toReal 0 (Real.artanh c+w.1) (θ.toReal+w.2)) := by
    unfold articleActualAnnulusChart
    rw [← mirror_inverse]
    congr 1
    exact frame_mirror c θ (Real.artanh c+w.1) w.2
  unfold nativeBoundaryHorizontal nativeBoundaryChartHeight articleHorizontalProjection articleAnnulusVerticalParam flip
  simp only [key]
  exact ⟨rfl,rfl⟩

/-- **The base over the tangent plane at a half centre is even**, uniformly along the critical branch. -/
theorem base_even : ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ (θ : Real.Angle) (ρ : ℝ) (P : Plane → ℝ), ρ ≤ ε →
    markedGraph (realizationCriticalParameter d) θ.toReal ρ P → ∀ x : Plane, ‖x‖ ≤ 4*ρ → P (flip x) = P x := by
  obtain ⟨ε,hε,H⟩ := criticalBranch_native_horizontal_uniform_injective
  refine ⟨ε/32,by positivity,fun d hd hd1 θ ρ P hρ hP x hx => ?_⟩
  obtain ⟨w,hw,h₁,h₂,-⟩ := hP x hx
  obtain ⟨w',hw',h₁',h₂',-⟩ := hP (flip x) (by rwa [flip_norm])
  rw [flip_norm] at hw'
  obtain ⟨n₁,n₂⟩ := native_flip (realizationCriticalParameter d) θ w
  have e : flip w = w' := by
    refine H d hd hd1 θ ?_ ?_ (by rw [n₁,h₁,h₁'])
    · rw [mem_ball_zero_iff,flip_norm]
      linarith
    · rw [mem_ball_zero_iff]
      linarith
  rw [← h₂',← e,n₂,h₂]

theorem cutNormal_neg (θ : ℝ) : cutNormal (-θ) = flip (cutNormal θ) := by simp [cutNormal,flip]

theorem halfPlane_unique : UniqueDiffOn ℝ halfPlane := by
  have c : Convex ℝ halfPlane := by
    intro x hx y hy a b ha hb _
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  refine uniqueDiffOn_convex c ⟨(1,0),?_⟩
  rw [mem_interior_iff_mem_nhds]
  exact mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds (show (0:ℝ) < ((1:ℝ),(0:ℝ)).1 by simp))
    fun x (hx : 0 < x.1) => hx.le

/-- The trace of an even height on the cut. -/
theorem even_trace {P : Plane → ℝ} {R θ : ℝ} (h : θ ∈ halfAngles) (he : ∀ᶠ x in 𝓝 (R • cutNormal θ), P (flip x) = P x)
    (hP : DifferentiableAt ℝ P (R • cutNormal θ)) (hR : 0 ≤ R) :
    heightJet P halfPlane (R • cutNormal (-θ)) = heightMirror (heightJet P halfPlane (R • cutNormal θ)) := by
  let F : Plane ≃L[ℝ] Plane := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hF (x : Plane) : F x = flip x := rfl
  have ff (x : Plane) : flip (flip x) = x := by simp [flip]
  have e : R • cutNormal (-θ) = flip (R • cutNormal θ) := by rw [cutNormal_neg]; simp [flip]
  set x := R • cutNormal θ with hx
  have m : x ∈ halfPlane := mul_nonneg hR (Real.cos_nonneg_of_mem_Icc h)
  have m' : flip x ∈ halfPlane := m
  have he' : P =ᶠ[𝓝 (flip x)] P ∘ F := by
    have c : Tendsto flip (𝓝 (flip x)) (𝓝 x) := by
      have := F.continuous.tendsto (flip x)
      rwa [hF,ff] at this
    filter_upwards [c.eventually he] with y hy
    rw [ff] at hy
    exact hy
  have d₀ : HasFDerivAt P (fderiv ℝ P x) (F (flip x)) := by rw [hF,ff]; exact hP.hasFDerivAt
  have d₁ : HasFDerivAt P ((fderiv ℝ P x).comp (F : Plane →L[ℝ] Plane)) (flip x) :=
    (d₀.comp (flip x) F.hasFDerivAt).congr_of_eventuallyEq he'
  rw [e]
  unfold heightJet heightMirror
  rw [fderivWithin_eq_fderiv (halfPlane_unique _ m') d₁.differentiableAt,d₁.fderiv,
    fderivWithin_eq_fderiv (halfPlane_unique _ m) hP,he.self_of_nhds]
  have a₁ : F (1,0) = (1,0) := by rw [hF]; simp [flip]
  have a₂ : F (0,1) = -(0,1) := by rw [hF]; simp [flip]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact congrArg (fderiv ℝ P x) a₁
  · exact (congrArg (fderiv ℝ P x) a₂).trans (map_neg _ _)

end SteklovLean.Realization.Flux
