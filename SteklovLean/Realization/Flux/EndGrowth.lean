module

public import SteklovLean.Realization.Flux.EndFields
public import SteklovLean.Realization.Flux.EndSheets

@[expose] public section

/-!
# The ends of the corrected surfaces

`endHeight`: the form `u = u_∞ + ũ` with `e^{δt} ũ ∈ C^{2,α}` in unit patches of `(t,θ)` of the heights of the paper on an end.
`stacking_ends`, `doubling_ends`: the ends of the graph of such a height over the constructed surfaces are graphs over the complement of
a disk with the growths of the pregluing, which are pairwise distinct.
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
  SteklovLean.Realization.Finite.StripJacobi
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

/-- The function `g` has on `t ≥ T` the form `w₀ + g̃`, where `e^{δt} g̃` has `C^{2,α}` norm at most `B` in unit patches. -/
def endHeight (α δ B T w₀ : ℝ) (g : Plane → ℝ) : Prop :=
  let h : Plane → ℝ := fun x => Real.exp (δ*x.1)*(g x-w₀)
  (∀ x : Plane, T ≤ x.1 → ContDiffAt ℝ 2 h x ∧ ∀ j ≤ 2, ‖iteratedFDeriv ℝ j h x‖ ≤ B) ∧
    ∀ x y : Plane, T ≤ x.1 → T ≤ y.1 → dist x y ≤ 1 → ‖iteratedFDeriv ℝ 2 h x-iteratedFDeriv ℝ 2 h y‖ ≤ B*dist x y^α

theorem endHeight.dec {α δ B T w₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 ≤ δ) {g : Plane → ℝ} (h : endHeight α δ B T w₀ g) :
    dec α 2 δ fun x => g x-w₀ := by
  obtain ⟨a,b⟩ := h
  set f : Plane → ℝ := fun x => Real.exp (δ*x.1)*(g x-w₀) with hf
  have B0 : 0 ≤ B := (norm_nonneg _).trans ((a (T,0) le_rfl).2 0 (by norm_num))
  have n₀ (x : Plane) (hx : T ≤ x.1) : ‖f x‖ ≤ B := by simpa using (a x hx).2 0 (by norm_num)
  have n₁ (x : Plane) (hx : T ≤ x.1) : ‖fderiv ℝ f x‖ ≤ B := by
    have := (a x hx).2 1 (by norm_num)
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at this
  have n₂ (x : Plane) (hx : T ≤ x.1) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B := by
    have := (a x hx).2 2 le_rfl
    rwa [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at this
  have d₁ (x : Plane) (hx : T ≤ x.1) : DifferentiableAt ℝ f x := (a x hx).1.differentiableAt (by simp)
  have d₂ (x : Plane) (hx : T ≤ x.1) : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((a x hx).1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have df : EndDecay.dec α 2 0 f := by
    refine ⟨dec₀_of_deriv le_rfl hα hα1 (C := B) (T := T) d₁ (fun x hx => by simpa using n₀ x hx) fun x hx => by simpa using n₁ x hx,⟨T,d₁⟩,
      dec₀_of_deriv le_rfl hα hα1 (C := B) (T := T) d₂ (fun x hx => by simpa using n₁ x hx) (fun x hx => by simpa using n₂ x hx),⟨T,d₂⟩,?_⟩
    refine ⟨2*B,max T 0,by positivity,le_max_right _ _,fun s hs x y hx hy => ?_⟩
    have hx' := (le_max_left _ _).trans (hs.trans hx)
    have hy' := (le_max_left _ _).trans (hs.trans hy)
    simp only [zero_mul,neg_zero,Real.exp_zero,mul_one]
    refine ⟨(n₂ x hx').trans (by linarith),?_⟩
    rcases le_total (dist x y) 1 with l | l
    · have key : ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) y‖ ≤ B*dist x y^α := by
        have c := b x y hx' hy' l
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
        have e : (fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) y) v u = (iteratedFDeriv ℝ 2 f x-iteratedFDeriv ℝ 2 f y) ![v,u] := by
          change _ = iteratedFDeriv ℝ 2 f x ![v,u]-iteratedFDeriv ℝ 2 f y ![v,u]
          rw [iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
          rfl
        rw [e]
        refine ((iteratedFDeriv ℝ 2 f x-iteratedFDeriv ℝ 2 f y).le_opNorm _).trans ?_
        rw [Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
        rw [← mul_assoc]
        gcongr
      exact key.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have p : 1 ≤ dist x y^α := Real.one_le_rpow l hα.le
      have := norm_sub_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) y)
      nlinarith [n₂ x hx',n₂ y hy']
  have m := (dec_exp hδ hα hα1 2).bilin df (ContinuousLinearMap.mul ℝ ℝ)
  rw [add_zero] at m
  refine m.congr (T := 0) fun x _ => ?_
  change Real.exp (-(δ*x.1))*(Real.exp (δ*x.1)*(g x-w₀)) = g x-w₀
  rw [← mul_assoc,← Real.exp_add]
  simp

/-- The end of the graph of `w` over the sheet of `u`, with growth `μ`: a graph over the complement of a disk, covered once. -/
def graphicalEnd (α δ μ c : ℝ) (u : HalfCylinder (Real.artanh c) → ℝ) (β : (E3 × E3) × ℝ → E3 × E3) (ν : E3 → E3) (w : E3 → ℝ) : Prop :=
  ∃ (F : ℂ → ℝ) (ζ T₂ : ℝ), logGraph α δ 2 μ ζ F ∧
    polarChart 2 (hor ∘ endMap c u β ν w) (fun x => endMap c u β ν w x 2) F ∧
    (∃ T₃, ∀ x : Plane, T₃ ≤ x.1 → ContDiffAt ℝ 2 (endMap c u β ν w) x) ∧
    ∀ T, T₂ ≤ T → ∃ R, 0 < R ∧ graphOverExterior (hor ∘ endMap c u β ν w) (fun x => endMap c u β ν w x 2) T R F

theorem _root_.SteklovLean.Realization.Flux.EndDecay.endForm.graphical {α δ μ ζ T c : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ)
    (hc : 0 < c) (hc1 : c < 1) {u : HalfCylinder (Real.artanh c) → ℝ} {β : (E3 × E3) × ℝ → E3 × E3} {ν : E3 → E3} {w : E3 → ℝ}
    {q : Plane → ℂ} {p : Plane → ℝ} (form : endForm α δ 2 (neckScale c/2) μ ζ (endMap c u β ν w) T q p) : graphicalEnd α δ μ c u β ν w := by
  obtain ⟨F,T₆,g⟩ := form.graph hα hα1 hδ (half_pos (neckScale_pos hc hc1))
  exact ⟨F,_,T₆,g.1,g.2.1,form.contDiffAt hα,g.2.2⟩

/-- The field of a sheet satisfies the hypotheses of `surface_form`. -/
theorem field_form {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {u : HalfCylinder (Real.artanh c) → ℝ} {f : Plane → ℝ} {T₁ : ℝ} (hT : Real.artanh c ≤ T₁) (hT0 : 0 ≤ T₁)
    (hf : ∀ x : Plane, T₁ ≤ x.1 → u (cylinderPoint (Real.artanh c) x) = f x) (cl : CylinderEnd.endClass 4 T₁ f) {L : ℝ}
    (slope : Tendsto (fun q => u q/(q.1 : ℝ)) (cylinderInfinity c) (𝓝 L))
    {M : Set E3} (hM : ∀ x : Plane, T₁ ≤ x.1 → outerSheet c u (cylinderPoint (Real.artanh c) x) ∈ M) {ν : E3 → E3} (hν : unitNormalOn M ν)
    {η : ℝ} {W : Set (E3 × E3)} {β : (E3 × E3) × ℝ → E3 × E3} (hW : normalPhases M W) (fl : auxiliaryFlow η W β)
    {w : E3 → ℝ} (hw : ∀ X ∈ M, |w X| < η ∧ |w X| < 1/32) {w₀ B T : ℝ}
    (dw : endHeight α δ B T w₀ fun x => w (outerSheet c u (cylinderPoint (Real.artanh c) x))) :
    ∃ (ζ T₂ : ℝ) (q : Plane → ℂ) (p : Plane → ℝ), endForm α δ 2 (neckScale c/2) (neckScale c+L) ζ (endMap c u β ν w) T₂ q p := by
  obtain ⟨B₀,C,df⟩ := CylinderEnd.smooth_expansion hα hα1 (k := 3) hT0 cl
  have e : B₀ = L := by
    refine CylinderEnd.expansion_slope (h := f) (df.le (Nat.zero_le _)) ?_
    have t : Tendsto (fun t : ℝ => cylinderPoint (Real.artanh c) (t,0)) atTop (cylinderInfinity c) := by
      refine tendsto_comap_iff.mpr ?_
      refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop (Real.artanh c)] with t ht
      exact (max_eq_right ht).symm
    refine (slope.comp t).congr' ?_
    filter_upwards [eventually_ge_atTop T₁] with t ht
    have m : max (Real.artanh c) t = t := max_eq_right (hT.trans ht)
    simp only [comp_apply]
    rw [hf (t,0) ht]
    change f (t,0)/max (Real.artanh c) t = _
    rw [m]
  obtain ⟨K,-,b⟩ := cl.grow 0 (Nat.zero_le _)
  subst e
  exact surface_form hα hα1 hδ hδ1 hc hc1 (k := 1) hT hf (fun x hx => by simpa using b x hx) cl.per df hM hν hW fl hw (dw.dec hα hα1 hδ.le)

theorem field_end {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {u : HalfCylinder (Real.artanh c) → ℝ} {f : Plane → ℝ} {T₁ : ℝ} (hT : Real.artanh c ≤ T₁) (hT0 : 0 ≤ T₁)
    (hf : ∀ x : Plane, T₁ ≤ x.1 → u (cylinderPoint (Real.artanh c) x) = f x) (cl : CylinderEnd.endClass 4 T₁ f) {L : ℝ}
    (slope : Tendsto (fun q => u q/(q.1 : ℝ)) (cylinderInfinity c) (𝓝 L))
    {M : Set E3} (hM : ∀ x : Plane, T₁ ≤ x.1 → outerSheet c u (cylinderPoint (Real.artanh c) x) ∈ M) {ν : E3 → E3} (hν : unitNormalOn M ν)
    {η : ℝ} {W : Set (E3 × E3)} {β : (E3 × E3) × ℝ → E3 × E3} (hW : normalPhases M W) (fl : auxiliaryFlow η W β)
    {w : E3 → ℝ} (hw : ∀ X ∈ M, |w X| < η ∧ |w X| < 1/32) {w₀ B T : ℝ}
    (dw : endHeight α δ B T w₀ fun x => w (outerSheet c u (cylinderPoint (Real.artanh c) x))) :
    graphicalEnd α δ (neckScale c+L) c u β ν w := by
  obtain ⟨_,_,_,_,form⟩ := field_form hα hα1 hδ hδ1 hc hc1 hT hT0 hf cl slope hM hν hW fl hw dw
  exact form.graphical hα hα1 hδ hc hc1

end SteklovLean.Realization.Flux.EndDecay
