module

public import SteklovLean.Realization.Flux.RegularCases
public import SteklovLean.Realization.Flux.TotalCurvature

@[expose] public section

/-!
# Total curvature of the ends

`end_piece`: the end of the graph of a decaying height over a sheet is covered by one piece of finite total curvature.
`finiteCurvature_sheets`: a surface of finitely many sheets with ends and finitely many compact bridges has finite total curvature,
if every point has a neighbourhood which is a piece.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux.EndDecay
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

theorem density_germ {Ψ Ψ' : Plane → E3} {y : Plane} (h : Ψ =ᶠ[𝓝 y] Ψ') : curvatureDensity Ψ y = curvatureDensity Ψ' y := by
  rw [density_eq,density_eq,h.fderiv_eq,h.fderiv.fderiv_eq]

theorem density_continuousAt {Ψ : Plane → E3} {y : Plane} (h : ContDiffAt ℝ 2 Ψ y) (inj : Injective (fderiv ℝ Ψ y)) :
    ContinuousAt (curvatureDensity Ψ) y := by
  have c₁ : ContDiffAt ℝ 1 (fderiv ℝ Ψ) y := h.fderiv_right (by norm_num)
  have c₂ : ContinuousAt (fderiv ℝ (fderiv ℝ Ψ)) y := (c₁.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact continuousWithinAt_univ _ _ |>.mp
    (jetDensity_continuousAt c₁.continuousAt.continuousWithinAt c₂.continuousWithinAt inj)

theorem polar_smooth (y : Plane) : ContDiffAt ℝ 2 polar y := by
  have a₁ : ContDiff ℝ 2 fun x : Plane => (x.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have a₂ : ContDiff ℝ 2 fun x : Plane => (x.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (a₁.add (a₂.mul contDiff_const)).cexp.contDiffAt

theorem polarSheet_smooth {U : Plane → ℝ} {y : Plane} (h : ContDiffAt ℝ 2 U y) : ContDiffAt ℝ 2 (polarSheet U) y := by
  have p := polar_smooth y
  refine contDiffAt_piLp' (p := 2) fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp y p
  · exact Complex.imCLM.contDiff.contDiffAt.comp y p
  · exact h

theorem polar_log {Z : ℂ} (hZ : Z ≠ 0) : polar (Real.log ‖Z‖,Z.arg) = Z := by
  unfold polar
  rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr hZ),Complex.norm_mul_exp_arg_mul_I]

theorem cylinderPoint_turn (T : ℝ) (x : Plane) (n : ℤ) : cylinderPoint T (x+(0,n*(2*Real.pi))) = cylinderPoint T x := by
  have e₁ : (x+((0:ℝ),(n:ℝ)*(2*Real.pi))).1 = x.1 := by simp
  have e₂ : (((x+((0:ℝ),(n:ℝ)*(2*Real.pi))).2 : ℝ) : AddCircle (2*Real.pi)) = (x.2 : AddCircle (2*Real.pi)) := by
    rw [Prod.snd_add,AddCircle.coe_add]
    have : (((n:ℝ)*(2*Real.pi) : ℝ) : AddCircle (2*Real.pi)) = 0 := by
      rw [← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero]
    rw [this,add_zero]
  unfold cylinderPoint
  rw [e₂]
  exact Prod.ext (Subtype.ext (congrArg (max T) e₁)) rfl

theorem exp_strip_integrable (C T a b : ℝ) :
    IntegrableOn (fun y : Plane => C*Real.exp (-(2*y.1))) (Ici T ×ˢ Icc a b) := by
  have h₁ : Integrable (fun t : ℝ => C*Real.exp (-(2*t))) (volume.restrict (Ici T)) := by
    refine Integrable.const_mul ?_ C
    have := (integrableOn_Ici_iff_integrableOn_Ioi (μ := volume)).mpr (exp_neg_integrableOn_Ioi T (show (0:ℝ) < 2 by norm_num))
    simp only [neg_mul] at this
    exact this
  have h₂ : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Icc a b)) := integrable_const _
  have h := h₁.mul_prod h₂
  rw [Measure.prod_restrict,← Measure.volume_eq_prod] at h
  simp only [mul_one] at h
  exact h

/-- **The total curvature of an end is finite**: one piece covers the end. -/
theorem end_piece {α δ μ c : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hc : 0 < c) (hc1 : c < 1) {M : Set E3}
    {u : HalfCylinder (Real.artanh c) → ℝ} (h : endSheet M c u) {β : Phase × ℝ → Phase} {ν : E3 → E3} {w : E3 → ℝ}
    (g : graphicalEnd α δ μ c u β ν w) :
    ∃ Φ K T, curvaturePiece M (graphOver β ν w) Φ K ∧ ∀ x : Plane, T ≤ x.1 → outerSheet c u (cylinderPoint (Real.artanh c) x) ∈ Φ '' K := by
  obtain ⟨f,T₁,h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨T₅,-,ch⟩ := sheet_chart hc hc1 h₁ h₂ h₃ h₄ h₅
  obtain ⟨F,ζ,T₂,g,⟨ψ,C,T₃,P⟩,⟨T₄,sm₀⟩,gr⟩ := g
  obtain ⟨T₆,-,J⟩ := g.jets hα hδ
  let a := Real.artanh c
  let Φ : Plane → E3 := fun y => outerSheet c u (cylinderPoint a (ψ y))
  let U : Plane → ℝ := fun y => F (polar y)
  let T₀ := max (max (T₃+1) (max T₄ T₅+C)) (max (max T₆ 0) (T₂+C))
  have a₁ : T₃+1 ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  have a₂' : max T₄ T₅+C ≤ T₀ := (le_max_right _ _).trans (le_max_left _ _)
  have a₂ : T₅+C ≤ T₀ := by linarith [le_max_right T₄ T₅]
  have a₆ : T₄+C ≤ T₀ := by linarith [le_max_left T₄ T₅]
  have a₃ : T₆ ≤ T₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have a₄ : 0 ≤ T₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have a₅ : T₂+C ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
  let K : Set Plane := Ici T₀ ×ˢ Icc (-Real.pi) Real.pi
  have key (y : Plane) (hy : T₀ ≤ y.1) : Φ y ∈ M ∧ (ContDiffAt ℝ 2 Φ y ∧ Injective (fderiv ℝ Φ y)) ∧
      graphOver β ν w ∘ Φ =ᶠ[𝓝 y] polarSheet U ∧ ContDiffAt ℝ 2 U y := by
    obtain ⟨p₁,p₂,-⟩ := P y (by linarith)
    obtain ⟨c₀,sm,-,ev⟩ := ch (ψ y) (by linarith)
    have cU := (J y (a₃.trans hy)).1
    have ed : graphOver β ν w ∘ Φ =ᶠ[𝓝 y] polarSheet U := by
      filter_upwards [half_nhds (a₁.trans hy)] with x hx
      obtain ⟨-,-,q₃,q₄,-⟩ := P x hx
      change endMap c u β ν w (ψ x) = lift (polar x) (F (polar x))
      rw [← lift_hor (endMap c u β ν w (ψ x))]
      exact congrArg₂ lift q₃ q₄
    have eΦ : Φ =ᶠ[𝓝 y] AnnulusGraph.sheet c f ∘ ψ := p₂.continuousAt.eventually ev
    have sm₂ : ContDiffAt ℝ 2 (AnnulusGraph.sheet c f) (ψ y) := sm.of_le (by simp)
    have cΦ : ContDiffAt ℝ 2 Φ y := (sm₂.comp y p₂).congr_of_eventuallyEq eΦ
    have mem : Φ y ∈ M := by rw [eΦ.self_of_nhds]; exact chart_point (Φ := AnnulusGraph.sheet c f) c₀
    refine ⟨mem,⟨cΦ,?_⟩,ed,cU⟩
    -- the change of parameters is regular, since the polar chart is an immersion
    have sE := sm₀ (ψ y) (by linarith)
    have e₁ : fderiv ℝ (polarSheet U) y = (fderiv ℝ (endMap c u β ν w) (ψ y)).comp (fderiv ℝ ψ y) := by
      rw [← ed.fderiv_eq]
      exact fderiv_comp y (g := endMap c u β ν w) (sE.differentiableAt (by norm_num)) (p₂.differentiableAt (by norm_num))
    have i₁ := polarSheet_injective (cU.differentiableAt (by norm_num))
    rw [e₁] at i₁
    have i₂ : Injective (fderiv ℝ ψ y) := Injective.of_comp (f := fderiv ℝ (endMap c u β ν w) (ψ y)) i₁
    rw [eΦ.fderiv_eq,fderiv_comp y (sm₂.differentiableAt (by norm_num)) (p₂.differentiableAt (by norm_num))]
    exact c₀.inj.comp i₂
  have mK : MeasurableSet K := measurableSet_Ici.prod measurableSet_Icc
  have imm (y : Plane) (hy : T₀ ≤ y.1) : ContDiffAt ℝ 2 (graphOver β ν w ∘ Φ) y ∧ Injective (fderiv ℝ (graphOver β ν w ∘ Φ) y) := by
    obtain ⟨-,-,ed,cU⟩ := key y hy
    refine ⟨(polarSheet_smooth cU).congr_of_eventuallyEq ed,?_⟩
    rw [ed.fderiv_eq]
    exact polarSheet_injective (cU.differentiableAt (by norm_num))
  let k := |μ|+1
  have k1 : 1 ≤ k := by linarith [abs_nonneg μ]
  have int : IntegrableOn (curvatureDensity (graphOver β ν w ∘ Φ)) K := by
    refine Integrable.mono' (exp_strip_integrable (64*k^2*(1+k^2)^2+16*k^2) T₀ (-Real.pi) Real.pi) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) mK
      obtain ⟨c₁,c₂⟩ := imm y hy.1
      exact (density_continuousAt c₁ c₂).continuousWithinAt
    · refine (ae_restrict_iff' mK).mpr (ae_of_all _ fun y hy => ?_)
      rw [density_germ (key y hy.1).2.2.1,Real.norm_eq_abs]
      obtain ⟨j₀,j₁,j₂⟩ := J y (a₃.trans hy.1)
      exact polar_density k1 (a₄.trans hy.1) j₀ j₁ j₂
  obtain ⟨R,R0,-,uniq⟩ := gr T₂ le_rfl
  refine ⟨Φ,K,max (max T₃ T₂) (max (T₀+C) (Real.log R+1+C)),⟨mK.nullMeasurableSet,fun y hy => (key y hy.1).1,fun y hy => (key y hy.1).2.1,
    (ae_restrict_iff' mK).mpr (ae_of_all _ fun y hy => imm y hy.1),int⟩,fun x hx => ?_⟩
  obtain ⟨hx₁,hx₂⟩ := max_le_iff.mp hx
  obtain ⟨b₁,b₂⟩ := max_le_iff.mp hx₁
  obtain ⟨b₃,b₄⟩ := max_le_iff.mp hx₂
  set Z := (hor ∘ endMap c u β ν w) x with hZ
  have lo : Real.exp (x.1-C) ≤ ‖Z‖ := (P x b₁).2.2.2.2
  have Z0 : 0 < ‖Z‖ := (Real.exp_pos _).trans_le lo
  have lg : x.1-C ≤ Real.log ‖Z‖ := (Real.le_log_iff_exp_le Z0).mpr lo
  have big : R < ‖Z‖ := (Real.log_lt_log_iff R0 Z0).mp (by linarith)
  let y : Plane := (Real.log ‖Z‖,Z.arg)
  have hy : T₀ ≤ y.1 := show T₀ ≤ Real.log ‖Z‖ by linarith
  obtain ⟨p₁,-,p₃,-⟩ := P y (by linarith)
  obtain ⟨n,en⟩ := (uniq x b₂ big).2 (ψ y) (by linarith) (p₃.trans (polar_log (norm_pos_iff.mp Z0)))
  refine ⟨y,⟨hy,(Complex.neg_pi_lt_arg Z).le,Complex.arg_le_pi Z⟩,?_⟩
  change outerSheet c u (cylinderPoint a (ψ y)) = _
  rw [en,cylinderPoint_turn]

/-- **Finite total curvature of a surface of sheets and bridges.** -/
theorem finiteCurvature_sheets {c : ℝ} {M : Set E3} {ι κ : Type} [Finite ι] [Finite κ]
    {u : ι → HalfCylinder (Real.artanh c) → ℝ} {D : ι → Set (HalfCylinder (Real.artanh c))} {P : κ → Set E3} {Ψ : E3 → E3}
    (eM : M = (⋃ i, outerSheet c (u i) '' D i) ∪ ⋃ k, P k) (cl : ∀ i, IsClosed (D i)) (ct : ∀ i, ContinuousOn (outerSheet c (u i)) (D i))
    (cp : ∀ k, IsCompact (P k)) (near : ∀ X ∈ M, ∃ Φ K, curvaturePiece M Ψ Φ K ∧ Φ '' K ∈ 𝓝[M] X)
    (ends : ∀ i, ∃ Φ K T, curvaturePiece M Ψ Φ K ∧ ∀ x : Plane, T ≤ x.1 → outerSheet c (u i) (cylinderPoint (Real.artanh c) x) ∈ Φ '' K) :
    finiteCurvature M Ψ := by
  choose Φ K T piece cov using ends
  let C := (⋃ i, outerSheet c (u i) '' (D i ∩ {q | (q.1 : ℝ) ≤ T i})) ∪ ⋃ k, P k
  have sub : C ⊆ M := by
    rw [eM]
    exact union_subset_union_left _ (iUnion_mono fun i => image_mono inter_subset_left)
  have hC : IsCompact C := (isCompact_iUnion fun i =>
    ((isCompact_time_truncation _ (T i)).inter_left (cl i)).image_of_continuousOn ((ct i).mono inter_subset_left)).union (isCompact_iUnion cp)
  refine finiteCurvature_of (E := fun i => outerSheet c (u i) '' {q | T i ≤ (q.1 : ℝ)}) hC sub near
    (fun i => ⟨Φ i,K i,piece i,?_⟩) fun X hX => ?_
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective q.2
    have e : cylinderPoint (Real.artanh c) ((q.1 : ℝ),θ) = q := by
      rw [cylinderPoint_eq (show Real.artanh c ≤ ((q.1 : ℝ),θ).1 from q.1.2)]
      exact Prod.ext rfl hθ
    have := cov i ((q.1 : ℝ),θ) hq
    rwa [e] at this
  · rw [eM] at hX
    rcases hX with hX | hX
    · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hX
      rcases le_total (q.1 : ℝ) (T i) with h | h
      · exact .inl (.inl (mem_iUnion.mpr ⟨i,q,⟨hq,h⟩,rfl⟩))
      · exact .inr (mem_iUnion.mpr ⟨i,q,h,rfl⟩)
    · exact .inl (.inr hX)

end SteklovLean.Realization.Flux.EndDecay
