module

public import SteklovLean.Realization.Flux.CapForce
public import SteklovLean.Realization.Flux.EndGrowth
public import SteklovLean.Realization.Flux.EndMinimal

@[expose] public section

/-!
# Minimal surfaces: the ends are regular

`graphicalEnd.regular`: if the graph of the height is minimal, a graphical end of growth `μ` is a regular end of multiplicity one: the
graph of `f` over the complement of a disk in the horizontal plane with `f = μ log r + ζ + O(r^{-1})`, and `|Df| → 0`, so its limiting
tangent plane is horizontal.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux.EndDecay
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary FraserSargentProperEmbedding
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

/-- An end is immersed near infinity. -/
theorem endForm.injective {α δ : ℝ} (hδ : 0 < δ) {k : ℕ} {ρ μ ζ : ℝ} (hρ : 0 < ρ) {Φ : Plane → E3} {T : ℝ}
    {q : Plane → ℂ} {p : Plane → ℝ} (h : endForm α δ (k+1) ρ μ ζ Φ T q p) :
    ∃ T', ∀ x : Plane, T' ≤ x.1 → DifferentiableAt ℝ Φ x ∧ Injective (fderiv ℝ Φ x) := by
  obtain ⟨T₁,-,D⟩ := h.derivative
  obtain ⟨T₂,-,s₂⟩ := h.decq.zero.small hδ (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨T₃,-,s₃⟩ := h.decq.2.2.zero.small hδ (show (0:ℝ) < 1/8 by norm_num)
  refine ⟨max T₁ (max T₂ T₃),fun x hx => ?_⟩
  obtain ⟨-,-,L,hL,f⟩ := D x ((le_max_left _ _).trans hx)
  have b₂ := s₂ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  have b₃ := s₃ x (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  refine ⟨hL.differentiableAt,?_⟩
  rw [hL.fderiv,injective_iff_map_eq_zero]
  intro v hv
  have e := (f v).1
  rw [hv] at e
  have e' : (ρ:ℂ)*polar x*(v.1*coefA q x+v.2*coefB q x) = 0 := e.symm.trans (by simp [hor]; rfl)
  have c := (mul_eq_zero.mp e').resolve_left (mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _))
  have d (u : Plane) (hu : ‖u‖ = 1) : ‖fderiv ℝ q x u‖ ≤ 1/8 := by
    have := (fderiv ℝ q x).le_of_opNorm_le b₃.le u
    rwa [hu,mul_one] at this
  have d₁ := d (1,0) (by simp [Prod.norm_def])
  have d₂ := d (0,1) (by simp [Prod.norm_def])
  have r : (v.1:ℂ)+v.2*Complex.I = -(v.1*(q x+fderiv ℝ q x (1,0))+v.2*(Complex.I*q x+fderiv ℝ q x (0,1))) := by
    unfold coefA coefB at c
    linear_combination c
  have n : ‖(v.1:ℂ)+v.2*Complex.I‖ ≤ (|v.1|+|v.2|)/4 := by
    rw [r,norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real]
    have a₁ : ‖q x+fderiv ℝ q x (1,0)‖ ≤ 1/4 := (norm_add_le _ _).trans (by linarith)
    have a₂ : ‖Complex.I*q x+fderiv ℝ q x (0,1)‖ ≤ 1/4 := (norm_add_le _ _).trans (by rw [norm_mul,Complex.norm_I,one_mul]; linarith)
    calc ‖v.1‖*_+‖v.2‖*_ ≤ ‖v.1‖*(1/4)+‖v.2‖*(1/4) := by gcongr
      _ = _ := by rw [Real.norm_eq_abs,Real.norm_eq_abs]; ring
  have r₁ := (Complex.abs_re_le_norm _).trans n
  have r₂ := (Complex.abs_im_le_norm _).trans n
  simp at r₁ r₂
  have z₁ : |v.1| = 0 := by linarith [abs_nonneg v.1,abs_nonneg v.2]
  have z₂ : |v.2| = 0 := by linarith [abs_nonneg v.1,abs_nonneg v.2]
  exact Prod.ext (abs_eq_zero.mp z₁) (abs_eq_zero.mp z₂)

/-- Vanishing mean curvature in a chart gives the minimal surface equation in the coordinates `(log r, θ)`. -/
theorem minimal_polar {Ψ : Plane → E3} {ψ : Plane → Plane} {U : Plane → ℝ} {y : Plane} (cΨ : ContDiffAt ℝ 2 Ψ (ψ y))
    (cψ : ContDiffAt ℝ 2 ψ y) (e : Ψ ∘ ψ =ᶠ[𝓝 y] polarSheet U) (cU : ContDiffAt ℝ 2 U y) {s : ℝ} (hs : |s| = 1)
    (z : secondTrace (s • unitCross (fderiv ℝ Ψ (ψ y))) Ψ (ψ y) = 0) :
    secondTrace (polarNormal U y) (polarSheet U) y = 0 := by
  have dU := cU.differentiableAt (by norm_num)
  have ch : fderiv ℝ (polarSheet U) y = (fderiv ℝ Ψ (ψ y)).comp (fderiv ℝ ψ y) := by
    rw [← e.fderiv_eq]
    exact fderiv_comp y (cΨ.differentiableAt (by norm_num)) (cψ.differentiableAt (by norm_num))
  have inj := polarSheet_injective dU
  have c0 := crossOf_ne_zero inj
  rw [ch,crossOf_comp] at c0
  have det : planeDet (fderiv ℝ ψ y) ≠ 0 := left_ne_zero_of_smul c0
  have iψ := inj_of_det det
  have sψ : Surjective (fderiv ℝ ψ y) := (LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ y).toLinearMap)).mp iψ
  have iΨ : Injective (fderiv ℝ Ψ (ψ y)) := by
    intro a b hab
    obtain ⟨a',rfl⟩ := sψ a
    obtain ⟨b',rfl⟩ := sψ b
    have : fderiv ℝ (polarSheet U) y a' = fderiv ℝ (polarSheet U) y b' := by rw [ch]; exact hab
    rw [inj this]
  have oN (v : Plane) : ⟪s • unitCross (fderiv ℝ Ψ (ψ y)),fderiv ℝ Ψ (ψ y) v⟫ = 0 := by
    rw [real_inner_smul_left,real_inner_comm,unitCross_orthogonal,mul_zero]
  have t := secondTrace_comp cΨ cψ iΨ det oN
  rw [z,trace_germ e] at t
  -- the two normals are proportional
  have n1 : ‖s • unitCross (fderiv ℝ Ψ (ψ y))‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,hs,one_mul,unitCross_norm iΨ]
  obtain ⟨u₁,u₂⟩ := unit_normal_cases inj n1 fun v => by rw [ch]; exact oN _
  have N0 : polarNormal U y ≠ 0 := by
    intro h
    have : polarNormal U y 2 = 1 := lift_two _ _
    rw [h] at this
    norm_num at this
  have N0' : 0 < ‖polarNormal U y‖ := norm_pos_iff.mpr N0
  obtain ⟨w₁,-⟩ := unit_normal_cases inj (N := ‖polarNormal U y‖⁻¹ • polarNormal U y)
    (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ N0'.ne']) fun v => by
      rw [real_inner_smul_left,polarNormal_orthogonal dU,mul_zero]
  set c := ⟪s • unitCross (fderiv ℝ Ψ (ψ y)),unitCross (fderiv ℝ (polarSheet U) y)⟫
  set c' := ⟪‖polarNormal U y‖⁻¹ • polarNormal U y,unitCross (fderiv ℝ (polarSheet U) y)⟫
  have cz : c ≠ 0 := by
    intro h
    rw [h] at u₂
    norm_num at u₂
  have t' : secondTrace (unitCross (fderiv ℝ (polarSheet U) y)) (polarSheet U) y = 0 := by
    rw [u₁,trace_smul] at t
    exact (mul_eq_zero.mp t).resolve_left cz
  have eN : polarNormal U y = (‖polarNormal U y‖*c') • unitCross (fderiv ℝ (polarSheet U) y) := by
    rw [mul_smul,← w₁,smul_smul,mul_inv_cancel₀ N0'.ne',one_smul]
  rw [eN,trace_smul,t',mul_zero]

/-- The gradient of an end tends to zero. -/
theorem logGraph.gradient {α δ μ ζ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {F : ℂ → ℝ} (h : logGraph α δ 2 μ ζ F) :
    ∃ C R : ℝ, 0 < R ∧ ∀ Z : ℂ, R ≤ ‖Z‖ → ContDiffAt ℝ 2 F Z ∧ ‖fderiv ℝ F Z‖ ≤ C/‖Z‖ := by
  obtain ⟨T,-,J⟩ := h.jets hα hδ
  refine ⟨|μ|+1,Real.exp T,Real.exp_pos _,fun Z hZ => ?_⟩
  have Z0 : 0 < ‖Z‖ := (Real.exp_pos _).trans_le hZ
  have Zn := norm_pos_iff.mp Z0
  obtain ⟨y,y₁,ey⟩ := polar_surj Zn
  have hy : T ≤ y.1 := by rw [y₁]; exact (Real.le_log_iff_exp_le Z0).mpr hZ
  obtain ⟨j₀,j₁,-⟩ := J y hy
  let L : ℂ → Plane := fun W => y+((Complex.log (W/Z)).re,(Complex.log (W/Z)).im)
  have L0 : L Z = y := by simp [L,Zn]
  have lg : HasFDerivAt (fun W : ℂ => Complex.log (W/Z)) ((ContinuousLinearMap.toSpanSingleton ℂ Z⁻¹).restrictScalars ℝ) Z := by
    have a : HasDerivAt (fun W : ℂ => Complex.log (W/Z)) Z⁻¹ Z := by
      have := ((hasDerivAt_id Z).div_const Z).clog (by simp [Zn])
      simpa [Zn] using this
    exact a.hasFDerivAt.restrictScalars ℝ
  have dL : HasFDerivAt L ((Complex.reCLM.prod Complex.imCLM).comp ((ContinuousLinearMap.toSpanSingleton ℂ Z⁻¹).restrictScalars ℝ)) Z :=
    ((Complex.reCLM.prod Complex.imCLM).hasFDerivAt.comp Z lg).const_add y
  have cL : ContDiffAt ℝ 2 L Z := by
    have a : ContDiffAt ℂ 2 (fun W : ℂ => Complex.log (W/Z)) Z :=
      (Complex.contDiffAt_log (by simp [Zn])).comp Z (contDiffAt_id.div_const Z)
    exact contDiffAt_const.add ((Complex.reCLM.prod Complex.imCLM).contDiff.contDiffAt.comp Z (a.restrict_scalars ℝ))
  have ev : F =ᶠ[𝓝 Z] (fun y => F (polar y)) ∘ L := by
    filter_upwards [isOpen_ne.mem_nhds Zn] with W hW
    have : polar (L W) = W := by
      have e : ((L W).1:ℂ)+((L W).2:ℂ)*Complex.I = ((y.1:ℂ)+(y.2:ℂ)*Complex.I)+Complex.log (W/Z) := by
        have q := Complex.re_add_im (Complex.log (W/Z))
        simp only [L,Prod.fst_add,Prod.snd_add,Complex.ofReal_add]
        linear_combination q
      unfold polar at ey ⊢
      rw [e,Complex.exp_add,ey,Complex.exp_log (div_ne_zero hW Zn)]
      field_simp
    simp only [comp_apply,this]
  refine ⟨(ContDiffAt.comp Z (by rw [L0]; exact j₀) cL).congr_of_eventuallyEq ev,?_⟩
  have d : HasFDerivAt ((fun y => F (polar y)) ∘ L) _ Z :=
    HasFDerivAt.comp Z (by rw [L0]; exact (j₀.differentiableAt (by norm_num)).hasFDerivAt) dL
  rw [ev.fderiv_eq,d.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have b : ‖(((v*Z⁻¹).re,(v*Z⁻¹).im) : Plane)‖ ≤ ‖v‖/‖Z‖ := by
    rw [Prod.norm_def,div_eq_mul_inv,← norm_inv,← norm_mul]
    exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
  change ‖fderiv ℝ (fun y => F (polar y)) y ((v*Z⁻¹).re,(v*Z⁻¹).im)‖ ≤ _
  refine ((fderiv ℝ (fun y => F (polar y)) y).le_of_opNorm_le j₁ _).trans ?_
  calc (|μ|+1)*_ ≤ (|μ|+1)*(‖v‖/‖Z‖) := by gcongr
    _ = _ := by ring

/-- **A regular end of multiplicity one** with growth `μ` and horizontal limiting plane: the end of the graph of `w` over the sheet of `u`
is, over the complement of a disk, the graph of `F = μ log r + ζ + O(r^{-1})`, covered once, and `|DF| = O(r^{-1})`. -/
def regularEnd (α δ μ c : ℝ) (u : HalfCylinder (Real.artanh c) → ℝ) (β : (E3 × E3) × ℝ → E3 × E3) (ν : E3 → E3) (w : E3 → ℝ) : Prop :=
  ∃ (F : ℂ → ℝ) (ζ T₂ : ℝ), logGraph α δ 2 μ ζ F ∧
    (∃ A R : ℝ, 0 < R ∧ ∀ Z : ℂ, R ≤ ‖Z‖ → |F Z-(μ*Real.log ‖Z‖+ζ)| ≤ A/‖Z‖ ∧ ContDiffAt ℝ 2 F Z ∧ ‖fderiv ℝ F Z‖ ≤ A/‖Z‖) ∧
    ∀ T, T₂ ≤ T → ∃ R, 0 < R ∧ graphOverExterior (hor ∘ endMap c u β ν w) (fun x => endMap c u β ν w x 2) T R F

/-- The mean curvature of the end of the graph vanishes near infinity. -/
def flatEnd (c : ℝ) (u : HalfCylinder (Real.artanh c) → ℝ) (β : (E3 × E3) × ℝ → E3 × E3) (ν : E3 → E3) (w : E3 → ℝ) : Prop :=
  ∃ T, ∀ x : Plane, T ≤ x.1 → ∃ s : ℝ, |s| = 1 ∧
    secondTrace (s • unitCross (fderiv ℝ (endMap c u β ν w) x)) (endMap c u β ν w) x = 0

theorem graphicalEnd.minimal {α δ μ c : ℝ} (hα : 0 < α) (hδ : 0 < δ) {u : HalfCylinder (Real.artanh c) → ℝ}
    {β : (E3 × E3) × ℝ → E3 × E3} {ν : E3 → E3} {w : E3 → ℝ} (h : graphicalEnd α δ μ c u β ν w) (m : flatEnd c u β ν w) :
    regularEnd α δ μ c u β ν w := by
  obtain ⟨F,ζ,T₂,g,⟨ψ,C,T₃,P⟩,⟨T₄,sm⟩,gr⟩ := h
  obtain ⟨T₅,m⟩ := m
  obtain ⟨T₆,-,J⟩ := g.jets hα hδ
  have big := le_max_left (max T₄ T₅) 0
  obtain ⟨A,R,hR,reg⟩ := minimal_end hα hδ g (T := max (T₃+1) (max T₆ (max T₄ T₅+C))) fun y hy => by
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hy
    obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂
    obtain ⟨p₁,p₂,p₃,p₄,-⟩ := P y (by linarith)
    have k₄ : T₄ ≤ (ψ y).1 := by linarith [le_max_left T₄ T₅]
    have k₅ : T₅ ≤ (ψ y).1 := by linarith [le_max_right T₄ T₅]
    obtain ⟨s,hs,z⟩ := m (ψ y) k₅
    refine minimal_polar (sm _ k₄) p₂ ?_ (J y h₂).1 hs z
    filter_upwards [half_nhds h₁] with x hx
    obtain ⟨-,-,q₃,q₄,-⟩ := P x hx
    change endMap c u β ν w (ψ x) = lift (polar x) (F (polar x))
    rw [← lift_hor (endMap c u β ν w (ψ x))]
    exact congrArg₂ lift q₃ q₄
  obtain ⟨A',R',hR',gd⟩ := g.gradient hα hδ
  refine ⟨F,ζ,T₂,g,⟨max A A',max R R',lt_of_lt_of_le hR (le_max_left _ _),fun Z hZ => ?_⟩,gr⟩
  have r₁ := (le_max_left _ _).trans hZ
  have r₂ := (le_max_right _ _).trans hZ
  exact ⟨(reg Z r₁).trans (div_le_div_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),(gd Z r₂).1,
    (gd Z r₂).2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

/-- Near the point with the parameters `x` the surface `M` is the sheet of `u`. -/
def sheetIn (M : Set E3) (c : ℝ) (u : HalfCylinder (Real.artanh c) → ℝ) (x : Plane) : Prop :=
  ∃ cut : Set (HalfCylinder (Real.artanh c)), IsEmbedding (cut.domRestrict (outerSheet c u)) ∧
    cut ∈ 𝓝 (cylinderPoint (Real.artanh c) x) ∧ outerSheet c u '' cut ⊆ M ∧
    outerSheet c u '' cut ∈ 𝓝[M] (outerSheet c u (cylinderPoint (Real.artanh c) x))

theorem sheet_smooth {c : ℝ} {f : Plane → ℝ} {x : Plane} (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (AnnulusGraph.sheet c f) x := by
  have g := AnnulusGraph.global_phase_smooth c x
  have hpos : ContDiffAt ℝ ∞ (fun x : Plane => annulusPosition c x.1 x.2) x := contDiffAt_fst.comp x g
  have hn : ContDiffAt ℝ ∞ (fun x : Plane => annulusNormal x.1 x.2) x := contDiffAt_snd.comp x g
  exact hpos.add (h.smul hn)

/-- The end of the sheet is a chart of the surface. -/
theorem sheet_chart {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {u : HalfCylinder (Real.artanh c) → ℝ} {f : Plane → ℝ} {T₁ : ℝ}
    (hT : Real.artanh c ≤ T₁) (hT0 : 0 ≤ T₁) (hf : ∀ x : Plane, T₁ ≤ x.1 → u (cylinderPoint (Real.artanh c) x) = f x)
    (cl : CylinderEnd.endClass 4 T₁ f) {M : Set E3} (hM : ∀ x : Plane, T₁ ≤ x.1 → sheetIn M c u x) :
    ∃ T, T₁ < T ∧ ∀ x : Plane, T ≤ x.1 → surfaceChart M (AnnulusGraph.sheet c f) (upperHalf (Real.artanh c)) x ∧
      ContDiffAt ℝ ∞ (AnnulusGraph.sheet c f) x ∧ x ∈ interior (upperHalf (Real.artanh c)) ∧
      ∀ᶠ y in 𝓝 x, outerSheet c u (cylinderPoint (Real.artanh c) y) = AnnulusGraph.sheet c f y := by
  obtain ⟨K,-,b⟩ := cl.grow 0 (Nat.zero_le _)
  obtain ⟨T₂,hT₂,eq⟩ := outer_eq hc hc1 hT hf fun x hx => by simpa using b x hx
  obtain ⟨B,C,df⟩ := CylinderEnd.smooth_expansion (α := 1) one_pos le_rfl (k := 3) hT0 cl
  obtain ⟨q,p,form⟩ := sheet_form (δ := 1/2) one_pos le_rfl (by norm_num) (by norm_num) hc hc1 cl.per df
  obtain ⟨T₃,inj⟩ := form.injective (by norm_num) (by linarith [neckScale_pos hc hc1])
  refine ⟨max (T₂+1) T₃,lt_of_lt_of_le (by linarith) (le_max_left _ _),fun x hx => ?_⟩
  have h₂ : T₂+1 ≤ x.1 := (le_max_left _ _).trans hx
  have sm := sheet_smooth (c := c) (cl.smooth x (by linarith))
  have ev : ∀ᶠ y in 𝓝 x, outerSheet c u (cylinderPoint (Real.artanh c) y) = AnnulusGraph.sheet c f y := by
    filter_upwards [half_nhds h₂] with y hy using eq y hy
  have hx' : x ∈ upperHalf (Real.artanh c) := show Real.artanh c ≤ x.1 by linarith
  obtain ⟨cut,e₁,e₂,e₃,e₄⟩ := hM x (by linarith)
  refine ⟨⟨sm.of_le (by simp),(inj x ((le_max_right _ _).trans hx)).2,upperHalf_convex _,upperHalf_fat _,hx',
    sheet_nhds e₁ hx' e₂ e₃ e₄ ((ev.mono fun y hy => hy.symm).filter_mono nhdsWithin_le_nhds)⟩,sm,?_,ev⟩
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (half_nhds h₂) fun y hy => show Real.artanh c ≤ y.1 by linarith [show T₂ ≤ y.1 from hy])

/-- If the graph of the height is minimal, its ends are minimal. -/
theorem flatEnd_of_source {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {u : HalfCylinder (Real.artanh c) → ℝ} {f : Plane → ℝ} {T₁ : ℝ}
    (hT : Real.artanh c ≤ T₁) (hT0 : 0 ≤ T₁) (hf : ∀ x : Plane, T₁ ≤ x.1 → u (cylinderPoint (Real.artanh c) x) = f x)
    (cl : CylinderEnd.endClass 4 T₁ f) {M : Set E3} (hM : ∀ x : Plane, T₁ ≤ x.1 → sheetIn M c u x) {ν : E3 → E3} (hν : unitNormalOn M ν)
    {β : (E3 × E3) × ℝ → E3 × E3} {R w : E3 → ℝ} (hR : ∀ X ∈ M, 0 < R X) (src : sourceEq M β ν R w fun _ => 0) : flatEnd c u β ν w := by
  obtain ⟨T,-,ch⟩ := sheet_chart hc hc1 hT hT0 hf cl hM
  refine ⟨T,fun x hx => ?_⟩
  obtain ⟨c₀,sm,int,ev⟩ := ch x hx
  have mem : AnnulusGraph.sheet c f x ∈ M := chart_point c₀
  obtain ⟨n₁,n₂⟩ := hν.2 _ mem
  obtain ⟨e,e'⟩ := unit_normal_cases c₀.inj n₁ (c₀.orthogonal n₂)
  set s := ⟪ν (AnnulusGraph.sheet c f x),unitCross (fderiv ℝ (AnnulusGraph.sheet c f) x)⟫
  have hs : |s| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg s) two_ne_zero).mp (by rw [sq_abs,e'])
  have z := src _ _ x c₀ (sm.of_le (by simp)) int s hs e
  have pos : 0 < articleSectionTwoAuxiliaryAmbientOmega (AnnulusGraph.sheet c f x)*R (AnnulusGraph.sheet c f x)^2 :=
    mul_pos (articleSectionTwoAuxiliaryAmbientOmega_pos _) (pow_pos (hR _ mem) 2)
  have g : endMap c u β ν w =ᶠ[𝓝 x] graphOver β ν w ∘ AnnulusGraph.sheet c f := by
    filter_upwards [ev] with y hy
    unfold endMap
    rw [hy]
    rfl
  refine ⟨s,hs,?_⟩
  rw [trace_germ g,g.fderiv_eq]
  exact (mul_eq_zero.mp z).resolve_right pos.ne'

end SteklovLean.Realization.Flux.EndDecay
