module

public import SteklovLean.Realization.Finite.ArticleMixedConnected

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {U V : Type} [Fintype U] [Fintype V] {c τ d r : ℝ}
variable {A : FiniteDoublingData c U V}

theorem HalfInputs.exterior {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {c d r : ℝ} {A : FiniteDoublingData c U V}
      (a : collarAtlas A t d r) (D : HalfInputs V), D.valid a K →
      ∀ j, rectangleExterior (D.patch a j) := by
  filter_upwards [eventually_core_data K hK] with t H c d r A a D hv j
  obtain ⟨hc,he,hs,hn,hm,hdata⟩ := hv
  obtain ⟨ha,_,haw,hb,hB,hM,hz,_⟩ := hdata j
  obtain ⟨_,hk,hb',hr',hsmall⟩ := H D.χ hc he hs hn hm (D.a j) (D.b j) D.α (D.B j)
    ha haw hb hB hM hz
  have hex := extendedRectangle_exterior hc he hs hn hm ha hk hb' hr' hsmall
    (D.B j) (gapPlane (D.v j)) (a.outerData j)
  intro p
  simp only [HalfInputs.patch,collarAtlas.rectangle,Function.comp_apply,
    articleAnnulusHalfCenterFrame_norm]
  exact hex p

def mixedExterior (A : FiniteDoublingData c U V) (τ d : ℝ)
    (G : U → fullCylinder → ExteriorAmbient) (F : V → RectMap) :=
  (∀ i q, 1 < ‖G i q‖) ∧ (∀ j, rectangleExterior (F j)) ∧
  mixedSurface A τ d G F ⊆ {X | 1 ≤ ‖X‖} ∧
  mixedSurface A τ d G F ∩ {X | ‖X‖ = 1} =
    (⋃ i, rimMap A τ d i '' parameterRim A τ d i) ∪ ⋃ j, ⋃ s, range (rectangleSide (F j) s)

theorem sheetExterior.mixed {G : U → fullCylinder → ExteriorAmbient} {F : V → RectMap}
    (he : sheetExterior A τ d) (hg : ∀ i q, 1 < ‖G i q‖) (hf : ∀ j, rectangleExterior (F j)) :
    mixedExterior A τ d G F := by
  refine ⟨hg,hf,?_,?_⟩
  · rintro X (h|h)
    · exact he.slice.1 h
    obtain ⟨i,q,rfl⟩ := mem_iUnion.mp h
    cases i with
    | inl i => exact (hg i q).le
    | inr j => exact (hf j q).1
  · unfold mixedSurface
    rw [union_inter_distrib_right,he.slice.2,iUnion_inter]
    apply congrArg (_ ∪ ·)
    ext X
    constructor
    · intro h
      obtain ⟨i,hx⟩ := mem_iUnion.mp h
      cases i with
      | inl i =>
        obtain ⟨⟨q,rfl⟩,e⟩ := hx
        exact ((hg i q).ne' e).elim
      | inr j => exact mem_iUnion.mpr ⟨j,(hf j).slice ▸
          (show X ∈ range (F j) ∩ {Y | ‖Y‖ = 1} from hx)⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      rw [← (hf j).slice] at hj
      exact mem_iUnion.mpr ⟨.inr j,hj⟩

theorem fullGraphs.high_cylinders (K : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ {d : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U V},
    0 < d → d < 1/2 → 24 ≤ realizationCriticalHeight d → fullShellControl A t d (1/2) →
    ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
      (h : fullGraphs A t d), h.ordered →
    ∀ (i : U) (α : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A t d α K i B gap →
    |((A.fullPole i).val.1 : ℝ) - realizationCriticalHeight d| ≤ 1 →
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ q, 1 < ‖h.cylinder hu hu1 i B gap χ q‖ := by
  have lim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  filter_upwards [fullGraphs.cylinder_bound (U := U) (V := V) K hK,
    lim.eventually_lt_const (show (0:ℝ) < 1/10 by norm_num)] with t H hs
  intro d A hd hd1 hh hctl hu hu1 h hord i α B gap hdata hp χ hc he ht hn hm q
  have hb := H (critical_neck_lower hd hd1) hctl hu hu1 h hord i α B gap hdata χ hc he ht hn hm q
  have hhigh := (fullShell_high hd hd1 hh (A.fullPole i).val (A.fullPole i).val hp (by simp)).2
  have e := norm_sub_norm_le (annulusCylinderPosition _ (A.fullPole i).val) (h.cylinder hu hu1 i B gap χ q)
  rw [norm_sub_rev,← dist_eq_norm] at e
  linarith only [e,hb,hhigh,hs]
theorem matched_doubling_exterior (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r K L : ℝ, 0 < r ∧ 0 < K ∧ 0 < L ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        0 < d ∧ d < 1/2 ∧ ambientSeparation A τ ∧ IsClosedEmbedding (verticalFamily A τ d) ∧
        ∃ (h : fullGraphs A τ d) (a : collarAtlas A τ d r) (B gap : ZMod γ → ℝ × ℝ → ℝ)
          (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
          h.ordered ∧ (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) ∧
          (∀ j, forcedHalfData A τ d α L j (P j) (v j)) ∧
          ∀ (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1)
            (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
            tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
            let G := fun i => h.cylinder hu hu1 i (B i) (gap i) χ
            let D := forcedHalfInputs A τ d α P v χ
            D.valid a L ∧ (∀ i, h.attached hu hu1 i (G i)) ∧
            (∀ j, startEdge (D.patch a j) = a.arc 0 j ∧ endEdge (D.patch a j) = a.arc 1 j) ∧
            mixedAttachment A τ d G (D.patch a) ∧
            let M := mixedSurface A τ d G (D.patch a)
            IsClosed M ∧ IsPathConnected M ∧ Nat.card (SourceEnd ↥M) = 2 ∧
              mixedExterior A τ d G (D.patch a) := by
  obtain ⟨r,K,L,hr,hK,hL,H⟩ := matched_doubling_surface γ b hα hα1
  obtain ⟨_,_,_,rfl,_,_,_,Z⟩ := forceBall_boundaryWaist_log_scale γ b
  obtain ⟨_,_,rfl,_,_,P⟩ := matched_proper_cuts_weights γ b
  have hp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨r,K,L,hr,hK,hL,?_⟩
  filter_upwards [H,Z,P,matched_sheet_exterior γ b,
    matched_fullShellControl γ b (by norm_num : (0:ℝ) < 1/2),
    criticalHeight_atTop.eventually (eventually_ge_atTop 24),
    waist_eventually hp (HalfInputs.exterior (U := ZMod γ) (V := ZMod b) hL),
    waist_eventually hp (fullGraphs.high_cylinders (U := ZMod γ) (V := ZMod b) K hK)]
    with d H' Z' P' E C hh Y X F hF
  obtain ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,Q,v,ho,hdata,hfields,hglue⟩ := H' F hF
  obtain ⟨y,hy,_,_,_,hhigh,_⟩ := Z' F hF
  obtain ⟨w,hw,_,_,_,hvar,_⟩ := P' F hF
  obtain ⟨u,hu',_,hext⟩ := E F hF
  obtain ⟨s,hs',_,hctl⟩ := C F hF
  have ey : y = z := Subtype.ext (hy.trans hz.symm)
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  have eu : u = z := Subtype.ext (hu'.trans hz.symm)
  have es : s = z := Subtype.ext (hs'.trans hz.symm)
  subst y w u s
  refine ⟨z,hz,he,hd,hd1,hs,hemb,h,a,B,gap,Q,v,ho,hdata,hfields,?_⟩
  intro hu hu1 χ hc he' ht hn hm G D
  obtain ⟨hv,hg,hf,hatt,hclosed,hconn,hends⟩ := hglue hu hu1 χ hc he' ht hn hm
  refine ⟨hv,hg,hf,hatt,hclosed,hconn,hends,hext.mixed ?_ (Y _ hvar a D hv)⟩
  intro i
  exact X _ hvar hd hd1 hh hctl hu hu1 h ho i α (B i) (gap i) (hdata i) (hhigh i)
    χ hc he' ht hn hm

end SteklovLean.Realization.Finite.BridgeScale
