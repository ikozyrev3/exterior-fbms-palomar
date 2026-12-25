module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.DoublingEnds
public import SteklovLean.Realization.Finite.EndGraphScale

@[expose] public section

/-!
# The ends of a doubling have bounded geometry

`doubling_end_scaled`: at the points of the sheets with `t ≥ T+2` there is a chart of the doubling with a universal constant at
the scale `R = λ(t)`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature AnnulusGraph InitialError FieldChord FreeBoundary
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- **The ends of a doubling.** -/
theorem doubling_end_scaled : ∃ C : ℝ, 0 < C ∧ ∀ {L δ₁ C₀ : ℝ}, 0 < L → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
    let c := realizationCriticalParameter d
    ∀ A : FiniteDoublingData c U V, mass A ≤ L →
    (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
    ∀ {τ : ℝ} {P : U ⊕ V → Set ExteriorAmbient} {R : ExteriorAmbient → ℝ}, 0 < τ → Real.sqrt τ ≤ 1/200000 →
    τ*d⁻¹ ≤ ε → doublingSetting A τ d P → nearCentres A τ d → doublingScaleEnds A τ δ₁ C₀ R →
    ∀ i, ∀ q ∈ verticalSheets A τ d i, realizationCriticalHeight d+2 ≤ (q.1 : ℝ) →
    ∃ Φ D y, surfaceChart (doublingSurface A τ d P) Φ D y ∧ Φ y = outerSheet c (doublingSheets τ d A i) q ∧
      chartScale Φ y (R (outerSheet c (doublingSheets τ d A i) q)) C := by
  obtain ⟨η,C,hη,hC,graph⟩ := end_graph_scale
  refine ⟨C,hC,?_⟩
  intro L δ₁ C₀ hL
  obtain ⟨M₀,hM₀,j₀⟩ := end_field_jets (U := U) (V := V) 0 hL
  obtain ⟨M₁,hM₁,j₁⟩ := end_field_jets (U := U) (V := V) 1 hL
  obtain ⟨M₂,hM₂,j₂⟩ := end_field_jets (U := U) (V := V) 2 hL
  obtain ⟨ε,_,hε,_,est⟩ := doubling_end_estimate (U := U) (V := V) (δ := 0) (α := 1/2) (by norm_num) (by norm_num)
    (by norm_num) hL
  let M := M₀+M₁+M₂
  have hM : 0 < M := by unfold M; positivity
  refine ⟨min ε (η/(8*M)),by positivity,?_⟩
  filter_upwards [j₀,j₁,j₂,est,far_radius.choose_spec.2,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d j₀ j₁ j₂ est far hd hd1
  change 0 < d at hd
  intro c A hm hp τ P R ht hρ hτ set N hR i q hq top
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  obtain ⟨_,hT,rad⟩ := far
  change Real.artanh c ≤ _ at hT
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg hc.1.le
  let a := sheetFactor τ i
  have fa : |a| = τ := sheetFactor_abs ht.le i
  obtain ⟨field,_⟩ := est A hp hm set.top a (by rw [fa]; exact hτ.trans (min_le_left _ _))
  let f := a • StripJacobi.translated d A
  let x : Plane := (q.1,Real.Angle.toReal q.2)
  have hx : x ∈ upperHalf (Real.artanh c) := q.1.2
  have topx : realizationCriticalHeight d+2 ≤ x.1 := top
  have ex : cylinderPoint (Real.artanh c) x = q := by
    rw [cylinderPoint_eq hx]
    exact Prod.ext rfl (Real.Angle.coe_toReal q.2)
  set l := annulusRadius c x.1
  have l4 : 4 ≤ l := rad x.1 (by linarith)
  have x0 : 0 ≤ x.1 := by linarith
  have grow : 1+x.1 ≤ 8*l := by
    have h₁ := cosh_square_lower x0
    have h₂ : (1+x.1)/2 ≤ Real.cosh x.1 := by linarith [sq_nonneg (x.1-1/2)]
    have h₃ := mul_le_mul hn h₂ (by positivity) (by linarith)
    change _ ≤ l at h₃
    linarith
  have smooth := (j₀ A hp hm set.top x (by linarith)).1
  have jet (j : ℕ) (hj : j ≤ 2) : ‖iteratedFDeriv ℝ j (StripJacobi.translated d A) x‖ ≤ M/d*(1+x.1) := by
    have up {m : ℝ} (hm : m ≤ M) (h : ‖iteratedFDeriv ℝ j (StripJacobi.translated d A) x‖ ≤ m/d*(1+x.1)) :
        ‖iteratedFDeriv ℝ j (StripJacobi.translated d A) x‖ ≤ M/d*(1+x.1) :=
      h.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm hd.le) (by linarith))
    interval_cases j
    · exact up (by unfold M; linarith) (j₀ A hp hm set.top x (by linarith)).2
    · exact up (by unfold M; linarith) (j₁ A hp hm set.top x (by linarith)).2
    · exact up (by unfold M; linarith) (j₂ A hp hm set.top x (by linarith)).2
  have hf : ContDiffAt ℝ 2 f x := (smooth.of_le (by simp)).const_smul a
  have jf (j : ℕ) (hj : j ≤ 2) : ‖iteratedFDeriv ℝ j f x‖ ≤ η*l := by
    rw [iteratedFDeriv_const_smul_apply (smooth.of_le (by simp)),norm_smul,Real.norm_eq_abs,fa]
    have h₁ := mul_le_mul_of_nonneg_left (jet j hj) ht.le
    have h₂ := mul_le_mul_of_nonneg_right (hτ.trans (min_le_right _ _)) (by positivity : 0 ≤ M*(1+x.1))
    have h₃ : η/(8*M)*(M*(1+x.1)) = η/8*(1+x.1) := by field_simp
    rw [h₃] at h₂
    have h₄ := mul_le_mul_of_nonneg_left grow (by positivity : 0 ≤ η/8)
    calc _ ≤ τ*(M/d*(1+x.1)) := h₁
      _ = τ*d⁻¹*(M*(1+x.1)) := by ring
      _ ≤ _ := by linarith
  have p4 : 4 ≤ ‖annulusPosition c x.1 x.2‖ := by
    refine l4.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
    rw [position_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have sc := graph hc.1 hc.2 hx (by linarith) p4 hf jf
  let E := outerSheet c (doublingSheets τ d A i)
  have ev : ∀ᶠ z in 𝓝[upperHalf (Real.artanh c)] x, auxSheet c f z = E (cylinderPoint (Real.artanh c) z) := by
    have hi : ∀ᶠ z : Plane in 𝓝 x, realizationCriticalHeight d+3/2 < z.1 :=
      continuous_fst.continuousAt.eventually_const_lt (show _ < x.1 by linarith)
    filter_upwards [hi.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hz'
    exact (outerSheet_lift _ _ hz' (by rw [doublingSheets_factor]; exact field z hz.le)).symm
  have nb := set.end_nhds N hc.1 hc.2 hn hρ i top
  have eR : R (E q) = l := (hR i q hq).1 top
  refine ⟨auxSheet c f,_,x,⟨sc.smooth,sc.inj (by linarith) hC,upperHalf_convex _,upperHalf_fat _,hx,
    sheet_nhds (sheet_closedEmbedding set.family i).isEmbedding hx (by rw [ex]; exact nb.1)
      (fun Y hY => .inl (mem_iUnion.mpr ⟨i,hY⟩)) (by rw [ex]; exact nb.2) ev⟩,?_,?_⟩
  · rw [ev.self_of_nhdsWithin hx,ex]
  · change chartScale _ x (R (E q)) C
    rw [eR]; exact sc

end SteklovLean.Realization.Finite.StackOuter
