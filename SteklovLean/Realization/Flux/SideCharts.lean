module

public import SteklovLean.Realization.Finite.DoublingAuxiliaryGraph
public import SteklovLean.Realization.Finite.DoublingFullScaled
public import SteklovLean.Realization.Flux.HalfCapCarry

@[expose] public section

/-!
# The charts of the constructed tails

`full_side_charts`, `half_side_charts`: on the ring `2a/ε ≤ r₀ < |x| < R' ≤ 4√τ` the graphs of the constructed full and half
bridges have charts of bounded geometry in the sense of `sideHeights` and `edgeData`. The surface `M` lies outside the unit ball,
and `V` contains the phases of its unit normals.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- `V` contains the phases of all unit normals of `M`. -/
def normalPhases (M : Set E3) (V : Set Phase) : Prop := ∀ X ∈ M, ∀ N, normalAt M X N → ‖N‖ = 1 → (X,(Ω X)⁻¹ • N) ∈ V

theorem chart_point {M : Set E3} {Φ : Plane → E3} {D : Set Plane} {x : Plane} (h : surfaceChart M Φ D x) : Φ x ∈ M := by
  have m : M ∈ 𝓝[M] (Φ x) := self_mem_nhdsWithin
  rw [← h.nhds] at m
  exact mem_of_mem_nhdsWithin (s := D) (t := Φ ⁻¹' M) h.mem m

theorem chart_phase {M : Set E3} {V : Set Phase} (hV : normalPhases M V) {Φ : Plane → E3} {D : Set Plane} {x : Plane}
    (h : surfaceChart M Φ D x) {s : ℝ} (hs : |s| = 1) : (Φ x,(Ω (Φ x))⁻¹ • s • unitCross (fderiv ℝ Φ x)) ∈ V := by
  obtain ⟨-,n₂,n₃⟩ := chart_normal h.smooth h.inj
  refine hV _ (chart_point h) _ (h.normal fun v => ?_) ?_
  · rw [real_inner_smul_left,n₃.self_of_nhds v,mul_zero]
  · rw [norm_smul,Real.norm_eq_abs,hs,n₂.self_of_nhds,one_mul]

variable {U V : Type} [Fintype U] [Fintype V]

/-- **The tails of the full bridges of a doubling.** -/
theorem full_side_charts {l τ d : ℝ} {A : FiniteDoublingData l U V} {P : U ⊕ V → Set E3} (set : doublingSetting A τ d P)
    (hl : 0 < l) (hl1 : l < 1) (hρ : 0 < Real.sqrt τ) {α α' S ε E : ℝ} (hε : 0 < ε) (h : fullGraphs A τ d) (k : U)
    (B gap : Plane → ℝ) (χ : ℝ → ℝ)
    (eP : P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hl hl1 k X) ''
      (fullModel h hl hl1 k B gap χ).patch (Real.sqrt τ))
    (rings : fullRings (fullModel h hl hl1 k B gap χ) τ α S ε E) (reg : fullHeights h hl hl1 k B gap α')
    (ext : ∀ X ∈ doublingSurface A τ d P, 1 ≤ ‖X‖) {Q : Set Phase} (hQ : normalPhases (doublingSurface A τ d P) Q)
    {r₀ R' s : ℝ} (hr₀ : 2*((fullModel h hl hl1 k B gap χ).a/ε) ≤ r₀) (hR' : R' ≤ 4*Real.sqrt τ) (hs : |s| = 1) :
    ∀ e, e = 1 ∨ e = -1 → ∀ x ∈ ring r₀ R', ∃ Ψ : Plane → E3, ContDiffAt ℝ 3 Ψ x ∧
      (fun y => centrePoint A (.inl k)+fullAxesAt A hl hl1 k (flatGraph ((fullModel h hl hl1 k B gap χ).f e) y)) =ᶠ[𝓝[univ] x] Ψ ∧
      graphScale Ψ x (flatRadius x) 32 ∧ 1 ≤ ‖Ψ x‖ ∧ (Ψ x,(Ω (Ψ x))⁻¹ • (s*e) • unitCross (fderiv ℝ Ψ x)) ∈ Q ∧
      surfaceChart (doublingSurface A τ d P) Ψ univ x := by
  obtain ⟨hv,small,lo₂,lo₁,err,col⟩ := rings
  intro e he x hx
  obtain ⟨i,rfl⟩ := sheetSign_cases he
  set T := fullModel h hl hl1 k B gap χ
  have a0 : 0 < T.a/ε := div_pos hv.2.1.1 hε
  have h₁ : T.a*(Real.cosh 1+1) < flatRadius x := by linarith [hx.1]
  have h₂ : flatRadius x < 4*Real.sqrt τ := hx.2.trans_le hR'
  obtain ⟨G,hG,eG⟩ := full_height_extension hv (sheetSign_abs i) reg.1 (reg.2 i).1 (by rw [full_outer_sign]; exact (reg.2 i).2) h₁ h₂.le
  obtain ⟨Ψ₁,ch,-,ev⟩ := full_graph_chart set hl hl1 h k B gap χ eP hv reg i h₁ h₂
  let p := centrePoint A (.inl k)
  let L := fullAxesAt A hl hl1 k
  let Ψ : Plane → E3 := fun y => p+L (flatGraph G y)
  have e₁ : (fun y => p+L (flatGraph (T.f (sheetSign i)) y)) =ᶠ[𝓝 x] Ψ := by
    filter_upwards [eG,flatRadius_continuous.continuousAt.eventually_lt_const h₂] with z z₁ z₂
    simp only [Ψ,flatGraph,articlePregluingVerticalGraphPoint]
    rw [z₁ z₂.le]
  have cΨ : ContDiffAt ℝ 6 Ψ x := contDiffAt_const.add (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp x (flatGraph_regular hG).1)
  have e₂ : Ψ =ᶠ[𝓝 x] Ψ₁ := e₁.symm.trans ev
  have m := chart_point ch
  have ph := chart_phase hQ ch (s := s*sheetSign i) (by rw [abs_mul,hs,one_mul,sheetSign_abs])
  rw [← e₂.self_of_nhds] at m ph
  rw [← e₂.fderiv_eq] at ph
  exact ⟨Ψ,cΨ.of_le (by norm_num),by rw [nhdsWithin_univ]; exact e₁,
    (col i).graphScale a0 hρ (hr₀.trans hx.1.le) h₂.le (cΨ.of_le (by norm_num)) p L (e₁.mono fun z hz _ => hz),ext _ m,ph,
    cΨ.of_le (by norm_num),by rw [e₂.fderiv_eq]; exact ch.inj,ch.convex,ch.fat,ch.mem,
    by rw [nhdsWithin_univ,e₂.self_of_nhds,Filter.map_congr e₂,← nhdsWithin_univ]; exact ch.nhds⟩

/-- **The tails of the half bridges**, placed in a surface `M` by the linear isometry `L`. -/
theorem half_side_charts : ∃ C : ℝ, 0 < C ∧ ∀ {B : StackHalfBridge} {τ α S ε E : ℝ}, halfRings B τ α S ε E →
    0 < Real.sqrt τ → Real.sqrt τ ≤ 1/400 → 0 < ε → heightsRegular B (Real.sqrt τ) →
    ∀ {M : Set E3} (L : E3 ≃ₗᵢ[ℝ] E3), L '' range (B.rectangle (Real.sqrt τ)) ⊆ M →
    (∀ Y ∈ range (B.rectangle (Real.sqrt τ)), flatRadius (chartPlane Y) ≠ 4*Real.sqrt τ →
      L '' range (B.rectangle (Real.sqrt τ)) ∈ 𝓝[M] (L Y)) →
    (∀ X ∈ M, 1 ≤ ‖X‖) → ∀ {Q : Set Phase}, normalPhases M Q → ∀ {r₀ R' s : ℝ}, 2*(B.a/ε) ≤ r₀ → R' ≤ 4*Real.sqrt τ → |s| = 1 →
    ∀ e, e = 1 ∨ e = -1 → ∀ x ∈ halfRingOpen r₀ R', ∃ Ψ : Plane → E3, ContDiffAt ℝ 3 Ψ x ∧
      (fun y => 0+L (collarGraph B (Real.sqrt τ) e y)) =ᶠ[𝓝[halfPlane] x] Ψ ∧ graphScale Ψ x (flatRadius x) C ∧ 1 ≤ ‖Ψ x‖ ∧
      (Ψ x,(Ω (Ψ x))⁻¹ • (s*e) • unitCross (fderiv ℝ Ψ x)) ∈ Q ∧ surfaceChart M Ψ halfPlane x ∧ (x.1 = 0 → ‖Ψ x‖ = 1) := by
  obtain ⟨C,hC,geom⟩ := collarRings_graphScale
  refine ⟨C,hC,?_⟩
  intro B τ α S ε E rings hρ hρ1 hε reg M L sub nb ext Q hQ r₀ R' s hr₀ hR' hs e he x hx
  obtain ⟨hv,small,lo₂,lo₁,err,col⟩ := rings
  obtain ⟨i,rfl⟩ := sheetSign_cases he
  have hρ4 : 4*Real.sqrt τ < 1 := by linarith
  have a0 : 0 < B.a/ε := div_pos hv.2.1.1 hε
  have h₁ : B.a*(Real.cosh 1+1) < flatRadius x := by linarith [hx.2.1]
  have h₂ : flatRadius x < 4*Real.sqrt τ := hx.2.2.trans_le hR'
  have hd := sheetSign_abs i
  obtain ⟨G,hG,eG⟩ := collar_extension hv hd reg hx.1 h₁ h₂
  have x1 : x.1 < 1 := by
    have : x.1 ≤ flatRadius x := (le_abs_self _).trans (Real.abs_le_sqrt (by
      unfold articlePregluingRadiusSq; linarith [sq_nonneg x.2]))
    linarith
  obtain ⟨sm,inj⟩ := graph_chart_regular hG x1
  have ev : collarGraph B (Real.sqrt τ) (sheetSign i) =ᶠ[𝓝[halfPlane] x] chartGraph G := chartGraph_congr eG
  have e₀ : collarGraph B (Real.sqrt τ) (sheetSign i) x = chartGraph G x := ev.self_of_nhdsWithin hx.1
  have nh := (collar_graph hv hρ4 hd).2.2.1 x hx.1 h₁ h₂
  have ch₀ : surfaceChart (range (B.rectangle (Real.sqrt τ))) (chartGraph G) halfPlane x := by
    refine ⟨sm.of_le (by norm_num),inj,halfPlane_convex,halfPlane_fat,hx.1,?_⟩
    rw [← e₀,← nh]
    exact Filter.map_congr ev.symm
  have mY := chart_point ch₀
  have rY : flatRadius (chartPlane (chartGraph G x)) = flatRadius x := by
    rw [← e₀]
    exact congrArg flatRadius (plane_collar hρ4 h₂.le).1
  have ch : surfaceChart M (fun y => 0+L (chartGraph G y)) halfPlane x := by
    have mv := chart_move ch₀ 0 L
    have im : (fun X => 0+L X) '' range (B.rectangle (Real.sqrt τ)) = L '' range (B.rectangle (Real.sqrt τ)) := by
      simp only [zero_add]
    rw [im] at mv
    refine chart_enlarge mv sub ?_
    rw [zero_add]
    exact nb _ mY (by rw [rY]; exact h₂.ne)
  have cΨ : ContDiffAt ℝ 6 (fun y => 0+L (chartGraph G y)) x :=
    contDiffAt_const.add (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp x sm)
  refine ⟨_,cΨ.of_le (by norm_num),ev.mono fun z hz => by simp only [hz],?_,ext _ (chart_point ch),
    chart_phase hQ ch (by rw [abs_mul,hs,one_mul,hd]),ch,fun x0 => ?_⟩
  · exact geom (col i) a0 hρ (by linarith) hx.1 (hr₀.trans hx.2.1.le) h₂.le (cΨ.of_le (by norm_num)) L
      (ev.mono fun z hz _ => by simp only [hz,zero_add])
  · rw [zero_add,L.norm_map]
    let Y := articlePregluingVerticalGraphPoint G x
    have Y0 : Y.ofLp 0 = 0 := (articlePregluingVerticalGraphPoint_coord0 G x).trans x0
    have den : 0 < sphereChartDenom Y := by rw [sphereChartDenom,Y0]; positivity
    have hn := sphereChart_norm_sq_sub_one Y den.ne'
    rw [Y0] at hn
    simp at hn
    change ‖sphereChart Y‖ = 1
    nlinarith [norm_nonneg (sphereChart Y)]

end SteklovLean.Realization.Flux
