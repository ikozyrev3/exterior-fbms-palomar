module

public import SteklovLean.Realization.Finite.FullCollarSource
public import SteklovLean.Realization.Finite.GraphSurfaceChart

@[expose] public section

/-!
# Graph charts at a scale, and their limits

`graphScale Φ y R C`: the chart `z ↦ Φ (y+Rz)` has bounded geometry at the scale `R`. The condition is closed in `y` where `Φ`
is `C²` (`graphScale_closure`). So it holds at the points where two regions of a bridge meet, and at the seams, as soon
as it holds nearby on one side. For the collars of a full bridge this gives the constant `32` at the scale `|y|`
(`FullCollarRings.graphScale`).
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.FreeBoundary
open BridgeScale InitialError StackOuter BridgeCurvature
local notation "Plane" => ℝ × ℝ

/-- The chart `Φ`, in the parameter rescaled by `R` at `y`, has bounded geometry at the scale `R`. -/
def graphScale (Φ : Plane → ExteriorAmbient) (y : Plane) (R C : ℝ) : Prop :=
  chartScale (fun z : Plane => Φ (y+R • z)) 0 R C

/-- The derivatives in the rescaled parameter. -/
theorem rescaled_jet {Φ : Plane → ExteriorAmbient} {y : Plane} (R : ℝ) (h : ContDiffAt ℝ 2 Φ y) :
    ContDiffAt ℝ 2 (fun z : Plane => Φ (y+R • z)) 0 ∧
    (∀ v, fderiv ℝ (fun z : Plane => Φ (y+R • z)) 0 v = R • fderiv ℝ Φ y v) ∧
      ∀ v w, fderiv ℝ (fderiv ℝ (fun z : Plane => Φ (y+R • z))) 0 v w = R • R • fderiv ℝ (fderiv ℝ Φ) y v w := by
  let q : Plane → Plane := fun z => y+R • z
  let J : Plane →L[ℝ] Plane := R • ContinuousLinearMap.id ℝ Plane
  have q0 : q 0 = y := by simp [q]
  have dq (z : Plane) : HasFDerivAt q J z := J.hasFDerivAt.const_add y
  have sq : ContDiff ℝ 2 q := contDiff_const.add (contDiff_const_smul R)
  have h' : ContDiffAt ℝ 2 Φ (q 0) := by rwa [q0]
  have near : ∀ᶠ z in 𝓝 (0 : Plane), ContDiffAt ℝ 2 Φ (q z) :=
    sq.continuous.continuousAt.eventually (h'.eventually (by simp))
  have e₁ : fderiv ℝ (fun z : Plane => Φ (y+R • z)) =ᶠ[𝓝 0] fun z => R • fderiv ℝ Φ (q z) := by
    filter_upwards [near] with z hz
    refine ((hz.differentiableAt (by norm_num)).hasFDerivAt.comp z (dq z)).fderiv.trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [J]
  have d₂ : HasFDerivAt (fun z => R • fderiv ℝ Φ (q z)) (R • (fderiv ℝ (fderiv ℝ Φ) (q 0)).comp J) 0 :=
    (((h'.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp 0 (dq 0)).const_smul R
  refine ⟨h'.comp (0 : Plane) sq.contDiffAt,fun v => ?_,fun v w => ?_⟩
  · rw [e₁.self_of_nhds]
    change R • fderiv ℝ Φ (q 0) v = _
    rw [q0]
  · rw [e₁.fderiv_eq,d₂.fderiv,q0]
    simp [J]

/-- The condition only depends on the germ. -/
theorem graphScale.congr {Φ Ψ : Plane → ExteriorAmbient} {y : Plane} {R C : ℝ} (h : graphScale Φ y R C)
    (e : Ψ =ᶠ[𝓝 y] Φ) : graphScale Ψ y R C := by
  have e' : (fun z : Plane => Ψ (y+R • z)) =ᶠ[𝓝 0] fun z => Φ (y+R • z) := by
    have c : Tendsto (fun z : Plane => y+R • z) (𝓝 0) (𝓝 y) := by
      have : Continuous fun z : Plane => y+R • z := by fun_prop
      simpa using this.tendsto 0
    exact c.eventually e
  refine ⟨h.smooth.congr_of_eventuallyEq e',fun v => ?_,fun v => ?_,fun v w => ?_⟩
  · rw [e'.fderiv_eq]; exact h.lower v
  · rw [e'.fderiv_eq]; exact h.upper v
  · rw [e'.fderiv.fderiv_eq]; exact h.second v w

theorem graphScale.place {Φ : Plane → ExteriorAmbient} {y : Plane} {R C : ℝ} (h : graphScale Φ y R C)
    (p : ExteriorAmbient) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) :
    graphScale (fun z => p+L (Φ z)) y R C :=
  chartScale.place h p L

/-- **Limits.** A `C²` map which has bounded geometry at points arbitrarily close to `y` has it at `y`. -/
theorem graphScale_closure {Φ : Plane → ExteriorAmbient} {y : Plane} {R C : ℝ} (s : ContDiffAt ℝ 2 Φ y)
    (h : y ∈ closure {z | ContDiffAt ℝ 2 Φ z ∧ graphScale Φ z R C}) : graphScale Φ y R C := by
  let S := {z | ContDiffAt ℝ 2 Φ z ∧ graphScale Φ z R C}
  have : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h
  have c₁ : ContinuousAt (fderiv ℝ Φ) y := (s.fderiv_right (m := 1) (by norm_num)).continuousAt
  have c₂ : ContinuousAt (fderiv ℝ (fderiv ℝ Φ)) y :=
    ((s.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨j₀,j₁,j₂⟩ := rescaled_jet R s
  have t₁ (v : Plane) : Tendsto (fun z => ‖R • fderiv ℝ Φ z v‖) (𝓝[S] y) (𝓝 ‖R • fderiv ℝ Φ y v‖) :=
    (((c₁.clm_apply continuousAt_const).const_smul R).norm).tendsto.mono_left nhdsWithin_le_nhds
  have t₂ (v w : Plane) : Tendsto (fun z => ‖R • R • fderiv ℝ (fderiv ℝ Φ) z v w‖) (𝓝[S] y)
      (𝓝 ‖R • R • fderiv ℝ (fderiv ℝ Φ) y v w‖) :=
    ((((c₂.clm_apply continuousAt_const).clm_apply continuousAt_const).const_smul R).const_smul R).norm.tendsto.mono_left
      nhdsWithin_le_nhds
  refine ⟨j₀,fun v => ?_,fun v => ?_,fun v w => ?_⟩
  · rw [j₁]
    refine ge_of_tendsto (t₁ v) (eventually_nhdsWithin_of_forall fun z hz => ?_)
    rw [← (rescaled_jet R hz.1).2.1]; exact hz.2.lower v
  · rw [j₁]
    refine le_of_tendsto (t₁ v) (eventually_nhdsWithin_of_forall fun z hz => ?_)
    rw [← (rescaled_jet R hz.1).2.1]; exact hz.2.upper v
  · rw [j₂]
    refine le_of_tendsto (t₂ v w) (eventually_nhdsWithin_of_forall fun z hz => ?_)
    rw [← (rescaled_jet R hz.1).2.2]; exact hz.2.second v w

/-- Rescaling of the parameter gives a chart of the surface. -/
theorem _root_.SteklovLean.Realization.Finite.InitialError.surfaceChart.rescale {M : Set ExteriorAmbient}
    {Φ : Plane → ExteriorAmbient} {D : Set Plane} {y : Plane} (h : surfaceChart M Φ D y) {R : ℝ} (hR : 0 < R) :
    surfaceChart M (fun z : Plane => Φ (y+R • z)) ((fun z : Plane => y+R • z) ⁻¹' D) 0 := by
  let q : Plane ≃ₜ Plane := (Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addLeft y)
  have q0 : q 0 = y := by simp [q]
  obtain ⟨j₀,j₁,_⟩ := rescaled_jet R h.smooth
  refine ⟨j₀,fun v w e => ?_,?_,?_,?_,?_⟩
  · rw [j₁,j₁] at e
    exact h.inj (smul_right_injective _ hR.ne' e)
  · intro a ha b hb s t hs ht st
    change y+R • (s • a+t • b) ∈ D
    have : y+R • (s • a+t • b) = s • (y+R • a)+t • (y+R • b) := by
      have : y = (s+t) • y := by rw [st,one_smul]
      nth_rewrite 1 [this]
      module
    rw [this]
    exact h.convex ha hb hs ht st
  · change (interior (q ⁻¹' D)).Nonempty
    rw [← q.preimage_interior]
    obtain ⟨z,hz⟩ := h.fat
    exact ⟨q.symm z,by change q (q.symm z) ∈ interior D; rwa [q.apply_symm_apply]⟩
  · change q 0 ∈ D
    rw [q0]; exact h.mem
  · change map (Φ ∘ q) (𝓝[q ⁻¹' D] 0) = 𝓝[M] (Φ (q 0))
    have e : map q (𝓝[q ⁻¹' D] 0) = 𝓝[D] (q 0) := by
      rw [q.isEmbedding.map_nhdsWithin_eq,q.image_preimage]
    rw [← map_map,e,q0]
    exact h.nhds

theorem flatMap_graph (f : ℂ → ℝ) (h : Plane → ℝ) {z : Plane} (e : h z = f (planeC z)) : flatGraph h z = flatMap f z := by
  unfold flatGraph articlePregluingVerticalGraphPoint
  rw [flatMap_lift,e]; rfl

theorem flatRadius_smul (t : ℝ) (y : Plane) : flatRadius (t • y) = |t| * flatRadius y := by
  rw [← planeC_norm,← planeC_norm,map_smul,norm_smul,Real.norm_eq_abs]

/-- **The collars of a full bridge**, up to and including the seam, have bounded geometry at the scale `|y|`. The map `Ψ` is
any `C²` map which agrees with the collar inside the radius `4ρ`. -/
theorem _root_.SteklovLean.Realization.Finite.StackOuter.FullCollarRings.graphScale {T : FullBridge} {ρ e lo α E : ℝ}
    (rings : FullCollarRings T ρ e lo α E) (hlo : 0 < lo) (hρ : 0 < ρ) {y₀ : Plane} (h₁ : 2*lo ≤ flatRadius y₀)
    (h₂ : flatRadius y₀ ≤ 4*ρ) {Ψ : Plane → ExteriorAmbient} (s : ContDiffAt ℝ 2 Ψ y₀) (p : ExteriorAmbient)
    (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient)
    (ev : ∀ᶠ z in 𝓝 y₀, flatRadius z ≤ 4*ρ → p+L (flatGraph (T.f e) z) = Ψ z) :
    FreeBoundary.graphScale Ψ y₀ (flatRadius y₀) 32 := by
  obtain ⟨f,ef,bf⟩ := rings.tail
  obtain ⟨g,sg,_,eg⟩ := rings.inner
  obtain ⟨g',sg',_,eg'⟩ := rings.outer
  have r0 : 0 < flatRadius y₀ := by linarith
  have fc := flatRadius_continuous
  -- one ring
  have ring {k : ℂ → ℝ} {R : ℝ} {y : Plane} (hR : 0 < R) (jk : BridgeTail.ringJet false R k)
      (hy : R < flatRadius y) (hy' : flatRadius y < 4*R) (near : flatRadius y₀ ≤ 2*flatRadius y)
      (ek : ∀ᶠ z in 𝓝 y, T.f e z = k (planeC z)) (evy : ∀ᶠ z in 𝓝 y, p+L (flatGraph (T.f e) z) = Ψ z) :
      FreeBoundary.graphScale Ψ y (flatRadius y₀) 32 := by
    have m : planeC y ∈ BridgeTail.ringP false R :=
      ⟨by rwa [planeC_norm],by rwa [planeC_norm],fun h => by simp at h⟩
    have h₃ : flatRadius y₀*‖fderiv ℝ (fderiv ℝ k) (planeC y)‖ ≤ 8 := by
      have := jk.second _ m
      have := mul_le_mul_of_nonneg_right (show flatRadius y₀ ≤ 8*R by linarith)
        (norm_nonneg (fderiv ℝ (fderiv ℝ k) (planeC y)))
      linarith
    have main := flat_chartScale r0 (K := 8) (by norm_num)
      ((jk.smooth.contDiffAt ((BridgeTail.ringP_open false hR).mem_nhds m)).of_le (by simp)) (jk.slope _ m) h₃
    rw [show (4:ℝ)*8 = 32 by norm_num] at main
    refine graphScale.congr (graphScale.place (Φ := flatMap k) main p L) ?_
    filter_upwards [ek,evy] with z z₁ z₂
    rw [← z₂,flatMap_graph k _ z₁]
  refine graphScale_closure s ?_
  have lim : Tendsto (fun t : ℝ => t • y₀) (𝓝[<] 1) (𝓝 y₀) := by
    have : Tendsto (fun t : ℝ => t • y₀) (𝓝 1) (𝓝 ((1:ℝ) • y₀)) := (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto lim ?_
  have ne : ∀ᶠ t : ℝ in 𝓝[<] 1, flatRadius (t • y₀) ≠ ρ := by
    by_cases q : flatRadius y₀ = ρ
    · filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds] with t ht t0
      rw [flatRadius_smul,abs_of_pos t0,q]
      exact (mul_lt_of_lt_one_left hρ ht).ne
    · exact (fc.continuousAt.tendsto.comp lim).eventually_ne q
  filter_upwards [ne,self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num : (3/4:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
    lim.eventually (s.eventually (by simp)),lim.eventually ev.eventually_nhds] with t ne ht t1 st evt
  change t < 1 at ht
  set y := t • y₀
  have ry : flatRadius y = t*flatRadius y₀ := by rw [flatRadius_smul,abs_of_pos (by linarith)]
  have lt : flatRadius y < 4*ρ := by
    rw [ry]
    exact (mul_lt_of_lt_one_left r0 ht).trans_le h₂
  have gt : 3/4*flatRadius y₀ < flatRadius y := by rw [ry]; exact mul_lt_mul_of_pos_right t1 r0
  have evy : ∀ᶠ z in 𝓝 y, p+L (flatGraph (T.f e) z) = Ψ z := by
    filter_upwards [evt,fc.continuousAt.eventually_lt_const lt] with z z₁ z₂ using z₁ z₂.le
  refine ⟨st,?_⟩
  rcases lt_or_gt_of_ne ne with k | k
  · refine ring (R := 2/3*flatRadius y) (by linarith) (bf _ (by linarith) (by linarith)).1 (by linarith) (by linarith)
      (by linarith) ?_ evy
    filter_upwards [fc.continuousAt.eventually_lt_const k,
      fc.continuousAt.eventually_const_lt (show lo < flatRadius y by linarith)] with z z₁ z₂ using ef z z₂.le z₁.le
  have inR (z : Plane) (z₁ : ρ < flatRadius z) (z₂ : flatRadius z < 4*ρ) : planeC z ∈ BridgeTail.ringP false ρ :=
    ⟨by rwa [planeC_norm],by rwa [planeC_norm],fun h => by simp at h⟩
  rcases lt_or_ge (flatRadius y) (3*ρ) with k' | k'
  · refine ring hρ sg k lt (by linarith) ?_ evy
    filter_upwards [fc.continuousAt.eventually_const_lt k,fc.continuousAt.eventually_lt_const k'] with z z₁ z₂
    exact eg z (inR z z₁ (by linarith)) z₂.le
  · refine ring hρ sg' k lt (by linarith) ?_ evy
    filter_upwards [fc.continuousAt.eventually_const_lt (show 2*ρ < flatRadius y by linarith),
      fc.continuousAt.eventually_lt_const lt] with z z₁ z₂
    exact eg' z (inR z (by linarith) z₂) z₁.le

end SteklovLean.Realization.Finite.FreeBoundary
