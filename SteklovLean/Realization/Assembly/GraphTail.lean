module

public import SteklovLean.Realization.Assembly.SurfaceDerivative
public import SteklovLean.Realization.Flux.EndNormal

@[expose] public section

/-! # Surfaces which are finitely many graphs outside a compact set

Outside a compact set, the surface is the union of graphs over the exterior of a disk with logarithmic growths. If the growths are
distinct, then the graphs are disjoint near infinity, each of them is open in the surface, and their heights are smooth. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function
open scoped ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The graph of `F` over `|Z| > R`. -/
def graphTail (F : ℂ → ℝ) (R : ℝ) : Set E3 := {X | R < ‖hor X‖ ∧ X 2 = F (hor X)}

/-- The surface `S` is, outside a compact set, the union of the graphs of `F i`, with growths `μ i` and constants `ζ i`. -/
structure graphTails (S : Set E3) {ℓ : ℕ} (F : Fin ℓ → ℂ → ℝ) (μ ζ : Fin ℓ → ℝ) (A R₀ : ℝ) : Prop where
  constant : 0 ≤ A
  height : ∀ i Z, R₀ ≤ ‖Z‖ → |F i Z-(μ i*Real.log ‖Z‖+ζ i)| ≤ A/‖Z‖ ∧ ContDiffAt ℝ 2 (F i) Z ∧ ‖fderiv ℝ (F i) Z‖ ≤ A/‖Z‖
  sub : ∀ i, graphTail (F i) R₀ ⊆ S
  cover : ∃ K, IsCompact K ∧ S ⊆ K ∪ ⋃ i, graphTail (F i) R₀

def horMap : E3 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := hor
    map_add' := fun a b => Complex.ext rfl rfl
    map_smul' := fun a b => Complex.ext (by simp [hor]) (by simp [hor]) }

theorem hor_continuous : Continuous hor := horMap.continuous

theorem coord_continuous (i : Fin 3) : Continuous fun X : E3 => X i := (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous

theorem hor_norm_le (X : E3) : ‖hor X‖ ≤ ‖X‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg X)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change X 0*X 0+X 1*X 1 ≤ _
  linarith [sq_nonneg (X 2)]

variable {S : Set E3} {ℓ : ℕ} {F : Fin ℓ → ℂ → ℝ} {μ ζ : Fin ℓ → ℝ} {A R₀ : ℝ}

/-- For the radius `R`, the graphs are disjoint, they contain all points of `S` over `|Z| > R`, and the rest of `S` is compact. -/
structure splitTails (S : Set E3) {ℓ : ℕ} (F : Fin ℓ → ℂ → ℝ) (R : ℝ) : Prop where
  one : 1 ≤ R
  ne : ∀ i j Z, i ≠ j → R < ‖Z‖ → F i Z ≠ F j Z
  smooth : ∀ i Z, R < ‖Z‖ → ContDiffAt ℝ 2 (F i) Z
  sub : ∀ i, graphTail (F i) R ⊆ S
  cover : ∀ X ∈ S, R < ‖hor X‖ → ∃ i, X ∈ graphTail (F i) R
  core : IsCompact (S ∩ {X | ‖hor X‖ ≤ R})

/-- **Separation of the graphs.** -/
theorem graphTails.separate (h : graphTails S F μ ζ A R₀) (cl : IsClosed S) (inj : Injective μ) : ∃ R, R₀ ≤ R ∧ splitTails S F R := by
  obtain ⟨K,hK,cov⟩ := h.cover
  obtain ⟨B,hB⟩ := (hK.image hor_continuous).isBounded.exists_norm_le
  have sep : ∀ᶠ r : ℝ in atTop, ∀ i j, i ≠ j → |ζ i-ζ j|+2*A < |μ i-μ j| *Real.log r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rcases eq_or_ne i j with e | ne
    · exact Eventually.of_forall fun r k => absurd e k
    · have p : 0 < |μ i-μ j| := abs_pos.mpr (sub_ne_zero.mpr (inj.ne ne))
      filter_upwards [(Real.tendsto_log_atTop.const_mul_atTop p).eventually_gt_atTop (|ζ i-ζ j|+2*A)] with r hr _
      exact hr
  obtain ⟨R₁,hR₁⟩ := eventually_atTop.mp sep
  let R := max (max R₀ 1) (max B R₁)
  have r₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have r₁ : 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have r₂ : B ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have r₃ : R₁ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,r₀,r₁,fun i j Z ne hZ e => ?_,fun i Z hZ => (h.height i Z (r₀.trans hZ.le)).2.1,
    fun i X hX => h.sub i ⟨r₀.trans_lt hX.1,hX.2⟩,fun X hX hR => ?_,?_⟩
  · have a := (h.height i Z (r₀.trans hZ.le)).1
    have b := (h.height j Z (r₀.trans hZ.le)).1
    have z : A/‖Z‖ ≤ A := div_le_self h.constant (r₁.trans hZ.le)
    have s := hR₁ ‖Z‖ (r₃.trans hZ.le) i j ne
    have l : 0 ≤ Real.log ‖Z‖ := Real.log_nonneg (r₁.trans hZ.le)
    rw [e] at a
    have t : |(μ i-μ j)*Real.log ‖Z‖| ≤ |ζ i-ζ j|+2*A := by
      have eq : (μ i-μ j)*Real.log ‖Z‖ = (F j Z-(μ j*Real.log ‖Z‖+ζ j))-(F j Z-(μ i*Real.log ‖Z‖+ζ i))-(ζ i-ζ j) := by ring
      rw [eq]
      have := abs_sub ((F j Z-(μ j*Real.log ‖Z‖+ζ j))-(F j Z-(μ i*Real.log ‖Z‖+ζ i))) (ζ i-ζ j)
      have := abs_sub (F j Z-(μ j*Real.log ‖Z‖+ζ j)) (F j Z-(μ i*Real.log ‖Z‖+ζ i))
      linarith
    rw [abs_mul,abs_of_nonneg l] at t
    linarith
  · rcases cov hX with k | k
    · exact absurd (hB _ (mem_image_of_mem hor k)) (not_le.mpr (r₂.trans_lt hR))
    · obtain ⟨i,hi⟩ := mem_iUnion.mp k
      exact ⟨i,hR,hi.2⟩
  · have ann : IsCompact {Z : ℂ | R₀ ≤ ‖Z‖ ∧ ‖Z‖ ≤ R} := by
      have : {Z : ℂ | R₀ ≤ ‖Z‖ ∧ ‖Z‖ ≤ R} = closedBall 0 R ∩ {Z | R₀ ≤ ‖Z‖} := by
        ext Z; simp [and_comm]
      rw [this]
      exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
    have pc (i : Fin ℓ) : IsCompact ((fun Z => lift Z (F i Z)) '' {Z : ℂ | R₀ ≤ ‖Z‖ ∧ ‖Z‖ ≤ R}) := by
      refine ann.image_of_continuousOn fun Z hZ => ContinuousAt.continuousWithinAt ?_
      have c : ContinuousAt (F i) Z := (h.height i Z hZ.1).2.1.continuousAt
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun k => ?_)
      fin_cases k
      · exact Complex.continuous_re.continuousAt
      · exact Complex.continuous_im.continuousAt
      · exact c
    refine (hK.union (isCompact_iUnion pc)).of_isClosed_subset
      (cl.inter (isClosed_le hor_continuous.norm continuous_const)) ?_
    rintro X ⟨hX,hR⟩
    refine (cov hX).imp id fun k => ?_
    obtain ⟨i,hi⟩ := mem_iUnion.mp k
    refine mem_iUnion.mpr ⟨i,hor X,⟨hi.1.le,hR⟩,?_⟩
    change lift (hor X) (F i (hor X)) = X
    rw [← hi.2,lift_hor]

/-- Each graph is open in the surface. -/
theorem splitTails.nhds {R : ℝ} (h : splitTails S F R) {i : Fin ℓ} {X : E3} (hX : X ∈ graphTail (F i) R) :
    ∀ᶠ Y in 𝓝[S] X, Y ∈ graphTail (F i) R := by
  have far : ∀ᶠ Y in 𝓝 X, R < ‖hor Y‖ := hor_continuous.norm.continuousAt.eventually_const_lt hX.1
  have off : ∀ᶠ Y in 𝓝 X, ∀ j, j ≠ i → Y 2 ≠ F j (hor Y) := by
    refine eventually_all.mpr fun j => ?_
    rcases eq_or_ne j i with e | ne
    · exact Eventually.of_forall fun Y k => absurd e k
    · have c : ContinuousAt (fun Y => F j (hor Y)) X :=
        ContinuousAt.comp (f := hor) (g := F j) (h.smooth j _ hX.1).continuousAt hor_continuous.continuousAt
      have n : X 2 ≠ F j (hor X) := by rw [hX.2]; exact h.ne i j _ ne.symm hX.1
      filter_upwards [((coord_continuous 2).continuousAt.ne_iff_eventually_ne c).mp n] with Y hY _
      exact hY
  filter_upwards [mem_nhdsWithin_of_mem_nhds far,mem_nhdsWithin_of_mem_nhds off,self_mem_nhdsWithin] with Y h₁ h₂ h₃
  obtain ⟨j,hj⟩ := h.cover Y h₃ h₁
  by_cases e : j = i
  · exact e ▸ hj
  · exact absurd hj.2 (h₂ j e)

/-- **The height of each graph is smooth**, if the surface is. -/
theorem splitTails.smooth_height {R : ℝ} (h : splitTails S F R) (P : (X : ↥S) → SmoothPatch S X) (i : Fin ℓ) {Z : ℂ} (hZ : R < ‖Z‖) :
    ContDiffAt ℝ ∞ (F i) Z := by
  let X := lift Z (F i Z)
  have eh : hor X = Z := hor_lift _ _
  have hX : X ∈ graphTail (F i) R := ⟨by rw [eh]; exact hZ,by rw [eh]; exact lift_two _ _⟩
  have XS := h.sub i hX
  let Q := P ⟨X,XS⟩
  obtain ⟨yO,y₀,yX⟩ := Q.back X ⟨XS,Q.mem⟩
  have pos : 0 < Q.G X 0 := by
    refine lt_of_le_of_ne y₀ fun e => ?_
    have n := (Q.rim _ yO y₀).mp e.symm
    rw [yX] at n
    have := hor_norm_le X
    rw [eh] at this
    linarith [h.one]
  have sF : ContDiffAt ℝ ∞ Q.F (Q.G X) := Q.smoothAt yO
  -- the points of the patch lie on the graph
  have gr : ∀ᶠ x in 𝓝 (Q.G X), Q.F x 2 = F i (hor (Q.F x)) := by
    have t : Tendsto Q.F (𝓝 (Q.G X)) (𝓝[S] X) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have := sF.continuousAt.tendsto
        rwa [yX] at this
      · filter_upwards [Q.openO.mem_nhds yO,(EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.continuousAt.eventually_const_lt pos]
          with x hx hx₀
        exact (Q.maps x hx hx₀.le).1
    exact (t.eventually (h.nhds hX)).mono fun x hx => hx.2
  have dF := (sF.differentiableAt (by simp)).hasFDerivAt
  have dH : HasFDerivAt (hor ∘ Q.F) (horMap.comp (fderiv ℝ Q.F (Q.G X))) (Q.G X) := horMap.hasFDerivAt.comp _ dF
  have dFi : HasFDerivAt (F i) (fderiv ℝ (F i) Z) (hor (Q.F (Q.G X))) := by
    rw [yX,eh]
    exact ((h.smooth i Z hZ).differentiableAt (by norm_num)).hasFDerivAt
  have rel (v : E2) : (fderiv ℝ Q.F (Q.G X) v) 2 = fderiv ℝ (F i) Z (hor (fderiv ℝ Q.F (Q.G X) v)) := by
    have a : HasFDerivAt (fun x => Q.F x 2) ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp (fderiv ℝ Q.F (Q.G X))) (Q.G X) :=
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp _ dF
    exact congrArg (fun L : E2 →L[ℝ] ℝ => L v) ((a.congr_of_eventuallyEq (gr.mono fun x hx => hx.symm)).unique (HasFDerivAt.comp (g := F i) (f := hor ∘ Q.F) (Q.G X) dFi dH))
  have inj : Injective (horMap.comp (fderiv ℝ Q.F (Q.G X))) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => Q.injective_fderiv XS ?_
    have hv' : hor (fderiv ℝ Q.F (Q.G X) v) = 0 := hv
    refine (ext_hor ?_ ?_).trans (map_zero _).symm
    · rw [hv']; exact (map_zero horMap).symm
    · rw [rel,hv',map_zero]; rfl
  let L : E2 ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveOfFinrankEq (horMap.comp (fderiv ℝ Q.F (Q.G X))).toLinearMap inj
    (by rw [finrank_euclideanSpace,Fintype.card_fin,Complex.finrank_real_complex])).toContinuousLinearEquiv
  obtain ⟨J,J₀,-,J₁,J₂⟩ := smooth_local_inverse (H := hor ∘ Q.F) Q.openO (horMap.contDiff.comp_contDiffOn Q.smoothF) yO (L := L)
    (dH.fderiv.trans (ContinuousLinearMap.ext fun v => rfl))
  have eZ : (hor ∘ Q.F) (Q.G X) = Z := by change hor (Q.F (Q.G X)) = Z; rw [yX,eh]
  rw [eZ] at J₀ J₁ J₂
  have sJ : ContDiffAt ℝ ∞ J Z := J₂.self_of_nhds
  have tJ : Tendsto J (𝓝 Z) (𝓝 (Q.G X)) := by have := sJ.continuousAt.tendsto; rwa [J₀] at this
  have c : ContDiffAt ℝ ∞ (fun W => Q.F (J W) 2) Z := by
    refine (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contDiffAt.comp Z (ContDiffAt.comp Z ?_ sJ)
    rw [J₀]
    exact sF
  refine c.congr_of_eventuallyEq ?_
  filter_upwards [J₁,tJ.eventually gr] with W h₁ h₂
  rw [h₂]
  exact congrArg (F i) h₁.symm


end SteklovLean.Realization.Assembly
