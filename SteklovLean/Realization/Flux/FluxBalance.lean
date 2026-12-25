module

public import SteklovLean.Realization.Flux.CurvatureCases
public import SteklovLean.Realization.Flux.EndAxial
public import SteklovLean.Realization.Flux.SheetSum

@[expose] public section

/-!
# The axial flux of a stacking

The last step of the proof of thm:existence for the stackings: the sum over all half bridges of the axial fluxes through their tails
vanishes (`stacking_balance`), hence if the sources of all half bridges but one are zero, the last one is zero as well.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
open _root_.SteklovLean.Realization.Flux.EndDecay
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "E3" => ExteriorAmbient

/-! ### The sum over the sheets -/

/-- The side of the bridge `j` on which the sheet `k` lies. -/
def markSide {N : ℕ → ℕ} {ell k : ℕ} (j : stackMarks ell N k) : ℝ := if k = j.1.val.val+1 then 1 else -1

theorem markSide_cases {N : ℕ → ℕ} {ell k : ℕ} (hk : 1 ≤ k) (j : stackMarks ell N k) :
    (markSide j = 1 ∧ k = j.1.val.val+1) ∨ (markSide j = -1 ∧ k = j.1.val.val) := by
  unfold markSide
  have h := j.1.property.2
  by_cases e : k = j.1.val.val+1
  · exact .inl ⟨ite_eq_left e,e⟩
  · exact .inr ⟨ite_eq_right e,by omega⟩

/-- Every bridge has one tail on each of its two sheets. -/
theorem sum_sheets {N : ℕ → ℕ} {ell : ℕ} (G : (i : ℕ) → Fin (N i) → ℝ → ℝ) :
    ∑ k ∈ Finset.Icc 1 ell, ∑ j : stackMarks ell N k, G j.1.val.val j.2 (markSide j) =
      ∑ i ∈ Finset.Ioo 0 ell, ∑ j, (G i j 1+G i j (-1)) := by
  let H : ℕ → ℕ → ℝ := fun k i => ∑ j, G i j (if k = i+1 then 1 else -1)
  have one (k : ℕ) : ∑ j : stackMarks ell N k, G j.1.val.val j.2 (markSide j) =
      ∑ i ∈ (Finset.Ioo 0 ell).filter (fun i => i = k-1 ∨ i = k), H k i := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_bij (fun i _ => i.val.val) (fun i _ => ?_) (fun i _ i' _ h => ?_) (fun i hi => ?_) (fun i _ => rfl)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨i.property.1,i.val.isLt⟩,i.property.2⟩
    · exact Subtype.ext (Fin.ext h)
    · obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
      exact ⟨⟨⟨i,(Finset.mem_Ioo.mp h₁).2⟩,(Finset.mem_Ioo.mp h₁).1,h₂⟩,Finset.mem_univ _,rfl⟩
  rw [Finset.sum_congr rfl fun k _ => one k]
  rw [Finset.sum_comm' (t' := Finset.Ioo 0 ell) (s' := fun i => {i,i+1}) (h := fun k i => by
    simp only [Finset.mem_Icc,Finset.mem_filter,Finset.mem_Ioo,Finset.mem_insert,Finset.mem_singleton]
    omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_pair (by omega),Finset.sum_add_distrib,add_comm]
  simp [H]

/-! ### The family -/

section family
variable {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle} {χ : ℝ → ℝ} {W : Plane → Plane}
  {q C d A A₁ r₀ β δ K : ℝ}

/-- **The balance of the axial fluxes**: for a small height with a source that vanishes on the sheets and on the tails, the sum of the
axial fluxes through curves on the tails of all half bridges is zero. -/
theorem stacking_balance {δ₀ : ℝ} (hW : marksInverse W δ₀)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A)
    (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1/8)
    {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1) (hδ : 0 < δ') (hδ1 : δ' < 1) {C₀ : ℝ} (N : ℕ) (hC₀ : 0 < C₀) :
    let n := stackingPhaseCountExcess gamma B
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y E O sc R, stackCase gamma B m v χ W q C d A A₁ r₀ β δ K τ y E O sc R →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let a := stackingPhysicalAngle n m v y
      let s := stackingPhysicalWaist n m v q τ y
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      let D := stackBridge n m v q τ y W χ E O
      let M := stackSurface a o p (m+2) ρ u D
      let Λ := |Real.log τ|
      stackingScaleEnds a o p (m+2) ρ δ K u R →
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {Z : Set Phase} {b : Phase × ℝ → Phase}, normalPhases M Z →
        auxiliaryFlow η Z b → ContDiffOn ℝ ∞ b (Z ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w →
        (∀ k ∈ Finset.Icc 1 (m+2), ∃ w₀ B' T, endHeight α' δ' B' T w₀
          (fun x => w (outerSheet (4/5) (u k) (cylinderPoint (Real.artanh (4/5)) x)))) →
      ∀ Q : E3 → ℝ, sourceEq M b ν R w Q →
        (∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackCut a o p (m+2) ρ k (u k), Q (outerSheet (4/5) (u k) x) = 0) →
        (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, ∀ e, e = 1 ∨ e = -1 → ∀ x ∈ halfPlane ∩ ring ρ (4*ρ),
          Q (0+stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ e x)) = 0) →
      ∀ c : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ,
        (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, ∀ e, e = 1 ∨ e = -1 → ContDiff ℝ 2 (c i j e) ∧
          ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2), c i j e φ ∈ Ioo ρ (4*ρ)) →
        let F := fun i j e => curveFlux (rotationField (4/5))
          (graphOver b ν w ∘ fun x => 0+stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ e x)) halfPlane (c i j e) (Real.pi/2)
        ∑ i ∈ Finset.Ioo 0 (m+2), ∑ j, (F i j 1+F i j (-1)) = 0 := by
  intro n
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨C₂,c₁,hC₂,hc₁,charts⟩ := stacking_data_charts n m (δ₁ := δ) (C₀ := K) (W := W) (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hδ₀ hδ₁
    hc he hs hn hm
  obtain ⟨c₂,hc₂,aux⟩ := stacking_data_auxiliary n m (δ₁ := δ) (C₀ := K) (W := W) (A₁ := A₁) hq hq1 hC hd hA hr₀ hβ hβ1 hδ₀ hδ₁ hW
    hc he hs hn hm
  obtain ⟨Nt,hNt,tails⟩ := stacking_tails gamma B m v (δ := δ) (A₁ := A₁) (C₀ := K) hq hq1 hC hd hA hr₀ hβ hβ1 hW hc he hs hn hm
  obtain ⟨S₂,ε₂,K₂,hS₂,hε₂,hK₂,rings⟩ := stacking_half_rings (A₁ := A₁) hA hr₀ hβ hβ1 hc he hs hn hm
  filter_upwards [charts,aux,tails,rings,stack_sheet_setting n m hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    stack_patches_disjoint n m hq hq1 hC hd hA,stacking_sheet_extends n m (C := C) (d := d) hq hq1,
    stack_mark_atlas n m (C := C) hq hq1 hd,
    stack_small (show 0 < min (min c₂ (c₂*c₁)) (1/64)/C₀ by positivity) N,hrt.eventually_le_const (show (0:ℝ) < 1/172032 by norm_num),
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with τ charts aux tails rings set disj exts atlas sm hρ hτ ht y E O sc R hcase α a s u o p ρ D M Λ hRe ν hν η Z b hZ fl hb hη w hw dw
      Q eq q0 q1 c hcv F
  have t0 : 0 < τ := ht
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr t0
  have ρ1 : 21*ρ ≤ 1/8192 := by change Real.sqrt τ ≤ _ at hρ; change 21*Real.sqrt τ ≤ _; linarith
  obtain ⟨-,th⟩ := tails y E O sc R hcase
  obtain ⟨⟨hY,sep,data⟩,V,T,P,s₁,s₂⟩ := hcase
  have V₁ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid ρ := fun i hi j => (V i hi j).1
  have V₂ : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) :=
    fun i hi j => (V i hi j).2.1
  have sets := set v y hY sep data D V₁ V₂ fun i hi j => (T i hi j).2
  have pd := disj v y hY sep data D V₂
  have low := (charts v y hY sep data E O V T sc R s₁ s₂ hRe).2
  have out : ∀ X ∈ M, 1 ≤ ‖X‖ := P.2.2.2.1
  have au : auxiliaryGraphs M τ c₂ := aux v y hY sep data E O V T sc R s₁ s₂ hRe out
  have μ₁ := height_le N hC₀ t0 sm.2
  have m₁ : C₀*Λ^N*τ^2 ≤ c₂*τ := μ₁.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) t0.le)
  have m₂ : C₀*Λ^N*τ^2 ≤ c₂*(c₁*τ) := (μ₁.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) t0.le)).trans_eq
    (mul_assoc _ _ _)
  have m₃ : C₀*Λ^N*τ^2 < 1/32 := by
    have := μ₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) t0.le)
    linarith
  have G : smallGraph M b ν R w := corrected_chart au t0 hc₂ hc₁ low hν hZ fl hb hw hη m₁ m₂
  have hR : ∀ X ∈ M, 0 < R X := fun X hX => lt_of_lt_of_le (by positivity) (low X hX)
  have key (k : ℕ) (hk : k ∈ Finset.Icc 1 (m+2)) :
      ∑ j : stackMarks (m+2) (stackingHeightSourceCount n) k, F j.1.val.val j.2 (markSide j) = 0 := by
    have H := sets k hk
    have cs (j : stackMarks (m+2) (stackingHeightSourceCount n) k) := markSide_cases (Finset.mem_Icc.mp hk).1 j
    have sd (j : stackMarks (m+2) (stackingHeightSourceCount n) k) : markSide j = 1 ∨ markSide j = -1 := by
      rcases cs j with h | h
      · exact .inl h.1
      · exact .inr h.1
    refine sheet_sum (ζ := 1/4) (C := Nt) (q := Q) (e := fun j => markSide j) (c := fun j => c j.1.val.val j.2 (markSide j))
      H le_rfl ρ0 ρ1 (atlas v y hY sep data k hk) (exts v y hY sep data o p k hk) G hR eq (q0 k hk) (fun j => ?_)
      (rotationField_killing _) (rotationField_tangent _) ?_
    · have hi := mark_mem j
      refine ⟨stack_seam_data ρ0 ρ1 sets pd V₁ (fun i hi j => (T i hi j).2) k hk j (markSide j) (cs j),?_,th _ hi j.2,
        q1 _ hi j.2 _ (sd j),(hcv _ hi j.2 _ (sd j)).1,(hcv _ hi j.2 _ (sd j)).2⟩
      exact (rings _ _ _ _ _ (T _ hi j.2).1.2.1 (T _ hi j.2).1.2.2 (V _ hi j.2).1 (V _ hi j.2).2.2).1
    · obtain ⟨w₀,B',T',e⟩ := dw k hk
      obtain ⟨ζ',T₂,q',p',form⟩ := stack_surface_form H le_rfl ρ0 (by linarith) hα hα1.le hδ hδ1 hν hZ fl
        (fun X hX => ⟨(hw.bound X hX).trans_lt hη,(hw.bound X hX).trans_lt m₃⟩) e
      exact form.axial_flux hα hδ (by linarith [stack_neck]) (4/5)
  rw [← sum_sheets F]
  exact Finset.sum_eq_zero key


end family


end SteklovLean.Realization.Flux
