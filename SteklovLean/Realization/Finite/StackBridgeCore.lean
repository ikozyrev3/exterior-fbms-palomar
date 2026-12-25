module

public import SteklovLean.Realization.Finite.InitialBridgeData
public import SteklovLean.Realization.Finite.StackSheetSetting

@[expose] public section

/-!
# The initial error on the core of a half bridge

The core of a half bridge is read in its parameters `(σ,φ)`, `|φ| ≤ π/2`. The parameter map is a chart of the
surface, since the bridge rectangle is embedded and a neighbourhood of its inner points.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- Jets and their traces are invariant under isometries. -/
theorem jet_isometry (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (n : ExteriorAmbient)
    (Y : Plane → ExteriorAmbient) (x : Plane) :
    detJet (jet (L n) (fun y => L (Y y)) x.1 x.2 1) = detJet (jet n Y x.1 x.2 1) ∧
    oriented (jet (L n) (fun y => L (Y y)) x.1 x.2 1) = L (oriented (jet n Y x.1 x.2 1)) ∧
    jetTrace (jet (L n) (fun y => L (Y y)) x.1 x.2 1) = jetTrace (jet n Y x.1 x.2 1) := by
  have d (f : ℝ → ExteriorAmbient) : deriv (fun s => L (f s)) = fun s => L (deriv f s) := by
    funext s
    have h := L.toContinuousLinearEquiv.comp_fderiv (f := f) (x := s)
    have h' := congrArg (fun A : ℝ →L[ℝ] ExteriorAmbient => A 1) h
    exact h'
  have e : jet (L n) (fun y => L (Y y)) x.1 x.2 1 =
      (L n,L (jet n Y x.1 x.2 1).2.1,L (jet n Y x.1 x.2 1).2.2.1,L (jet n Y x.1 x.2 1).2.2.2.1,
        L (jet n Y x.1 x.2 1).2.2.2.2.1,L (jet n Y x.1 x.2 1).2.2.2.2.2) := by
    simp only [jet,surfaceJet,d,map_smul]
  have e₀ : (jet n Y x.1 x.2 1).1 = n := rfl
  rw [e]
  generalize jet n Y x.1 x.2 1 = z at e₀ ⊢
  obtain ⟨n',u,v,p,q,r⟩ := z
  obtain rfl : n' = n := e₀
  have h₁ : detJet (L n',L u,L v,L p,L q,L r) = detJet (n',u,v,p,q,r) := by
    simp only [detJet,L.inner_map_map]
  have h₂ : AnnulusGraph.projected (L n',L u,L v,L p,L q,L r) =
      L (AnnulusGraph.projected (n',u,v,p,q,r)) := by
    simp only [AnnulusGraph.projected,h₁,L.inner_map_map,map_sub,map_smul]
  have h₃ : oriented (L n',L u,L v,L p,L q,L r) = L (oriented (n',u,v,p,q,r)) := by
    simp only [oriented,h₂,L.norm_map,map_smul]
  refine ⟨h₁,h₃,?_⟩
  simp only [jetTrace,h₃,L.inner_map_map]

theorem nor_continuous : Continuous fun y : Plane => nor y.1 y.2 := by
  have th : Continuous fun y : Plane => Real.tanh y.1 := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp continuous_fst).div (Real.continuous_cosh.comp continuous_fst)
      fun y => (Real.cosh_pos _).ne'
  have ci : Continuous fun y : Plane => (Real.cosh y.1)⁻¹ :=
    (Real.continuous_cosh.comp continuous_fst).inv₀ fun y => (Real.cosh_pos _).ne'
  unfold nor vec
  fun_prop

/-- The parameter strip of a half bridge. -/
def halfStrip : Set Plane := {y | |y.2| ≤ Real.pi/2}

theorem halfStrip_closed : IsClosed halfStrip :=
  isClosed_le (continuous_abs.comp continuous_snd) continuous_const

theorem halfStrip_convex : Convex ℝ halfStrip := by
  have e : halfStrip = Prod.snd ⁻¹' Icc (-(Real.pi/2)) (Real.pi/2) := by ext y; exact abs_le (a := y.2)
  rw [e]
  exact (convex_Icc _ _).linear_preimage (LinearMap.snd ℝ ℝ ℝ)

theorem halfStrip_fat : (interior halfStrip).Nonempty := by
  refine ⟨(0,0),mem_interior.mpr ⟨{y | |y.2| < Real.pi/2},fun y h => (show |y.2| < Real.pi/2 from h).le,
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const,?_⟩⟩
  change |(0:ℝ)| < Real.pi/2
  rw [abs_zero]
  exact Real.pi_div_two_pos

/-- The chart of the core of a half bridge, before the frame of the mark. -/
def coreChart (D : StackHalfBridge) (x : Plane) : ExteriorAmbient :=
  sphereChart (forcedHalf D.χ D.a D.k D.c D.B x.1 x.2)

theorem append_middle (P Q W : RectMap) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h : 4*t-1 ∈ Ioo (0:ℝ) 1)
    (φ : coreAngles) : appendRect (appendRect P Q) W (⟨t,ht⟩,φ) = Q (⟨4*t-1,Ioo_subset_Icc_self h⟩,φ) := by
  unfold appendRect
  rw [ite_eq_left (show 2*t ≤ 1 by linarith [h.2])]
  have e : min (2*t) 1 = 2*t := min_eq_left (by linarith [h.2])
  refine (ite_eq_right (show ¬ 2*min (2*t) 1 ≤ 1 by rw [e]; linarith [h.1])).trans ?_
  refine congrArg Q (Prod.ext (Subtype.ext ?_) rfl)
  change max (2*min (2*t) 1-1) 0 = 4*t-1
  rw [e,max_eq_left (by linarith [h.1])]
  ring

/-- Inner points of the core have the rectangle as a chart. -/
theorem core_nhds {D : StackHalfBridge} {ρ : ℝ} (hv : D.valid ρ) {y : Plane} (hy : y ∈ halfStrip)
    (hr : forcedFactor D.χ D.a D.k D.c y.1 y.2 < ρ) (hc : ContinuousAt (coreChart D) y) :
    map (coreChart D) (𝓝[halfStrip] y) = 𝓝[range (D.rectangle ρ)] (coreChart D y) := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,emb⟩ := hv
  let Q := rectangleMap D.χ D.a D.k D.c ρ D.B
  have fc : Continuous fun z : Plane => forcedFactor D.χ D.a D.k D.c z.1 z.2 :=
    (forced_radius_smooth c1 true D.a D.k 0 D.c).continuous
  let g : coreRectangle → Plane := fun t =>
    (straighten c1 c2 c3 c4 c5 d1 d2 d3 d4 (projIcc 0 1 zero_le_one (4*t.1.val-1),t.2)).val
  have gc : Continuous g := by
    refine continuous_subtype_val.comp ((straighten_embedding c1 c2 c3 c4 c5 d1 d2 d3 d4).continuous.comp ?_)
    exact (continuous_projIcc.comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd
  have gm (t : coreRectangle) : g t ∈ halfStrip :=
    (straighten c1 c2 c3 c4 c5 d1 d2 d3 d4 (projIcc 0 1 zero_le_one (4*t.1.val-1),t.2)).property.1
  have rect (t : coreRectangle) (h : 4*t.1.val-1 ∈ Ioo (0:ℝ) 1) :
      D.rectangle ρ t = coreChart D (g t) := by
    have e₁ := append_middle (collarRectangle ρ true (interpolant D.χ D.a D.k D.c ρ D.B D.gap D.outer (-1))) Q
      (collarRectangle ρ false (interpolant D.χ D.a D.k D.c ρ D.B D.gap D.outer 1)) t.1.property h t.2
    refine Eq.trans e₁ ?_
    have e₂ : projIcc 0 1 zero_le_one (4*t.1.val-1) = ⟨4*t.1.val-1,Ioo_subset_Icc_self h⟩ :=
      projIcc_of_mem _ (Ioo_subset_Icc_self h)
    change Q _ = Q (projIcc 0 1 zero_le_one (4*t.1.val-1),t.2)
    rw [e₂]
  -- the parameter of an inner point
  have point (z : Plane) (hz : z ∈ halfStrip) (h : forcedFactor D.χ D.a D.k D.c z.1 z.2 < ρ) :
      ∃ t : coreRectangle, 4*t.1.val-1 ∈ Ioo (0:ℝ) 1 ∧ g t = z := by
    obtain ⟨⟨s,φ⟩,hs⟩ := (straighten_bijective c1 c2 c3 c4 c5 d1 d2 d3 d4).2 ⟨z,hz,h.le⟩
    have hs' : (longitudinal D.χ D.a D.k D.c ρ (s,φ),φ.val) = z := congrArg Subtype.val hs
    have hφ : φ.val = z.2 := congrArg Prod.snd hs'
    have hσ : longitudinal D.χ D.a D.k D.c ρ (s,φ) = z.1 := congrArg Prod.fst hs'
    obtain ⟨lt,iv⟩ := core_interval c1 c2 c3 c4 c5 d1 d2 d3 d4 φ
    have ev : ∀ᶠ e : ℝ in 𝓝 0, forcedFactor D.χ D.a D.k D.c (z.1+e) z.2 < ρ := by
      have : Continuous fun e : ℝ => forcedFactor D.χ D.a D.k D.c (z.1+e) z.2 :=
        fc.comp ((continuous_const.add continuous_id).prodMk continuous_const)
      exact this.continuousAt.eventually_lt_const (by simpa using h)
    obtain ⟨e,he,ball⟩ := Metric.eventually_nhds_iff.mp ev
    have a₁ := ball (y := e/2) (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (by positivity)]; linarith)
    have a₂ := ball (y := -(e/2)) (by
      rw [dist_zero_right,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity)]; linarith)
    rw [← hφ] at a₁ a₂
    have b₁ := ((iv _).mp a₁.le).2
    have b₂ := ((iv _).mp a₂.le).1
    have eσ : cut D.χ D.a D.k D.c ρ (-1) φ+s.val*(cut D.χ D.a D.k D.c ρ 1 φ-
        cut D.χ D.a D.k D.c ρ (-1) φ) = z.1 := hσ
    have w := sub_pos.mpr lt
    have s0 : 0 < s.val := by
      by_contra! h
      have : s.val*(cut D.χ D.a D.k D.c ρ 1 φ-cut D.χ D.a D.k D.c ρ (-1) φ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h w.le
      linarith
    have s1 : s.val < 1 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_right h w.le
      linarith
    have e₄ : 4*((s.val+1)/4)-1 = s.val := by ring
    refine ⟨(⟨(s.val+1)/4,by constructor <;> linarith⟩,φ),?_,?_⟩
    · change 4*((s.val+1)/4)-1 ∈ _
      rw [e₄]
      exact ⟨s0,s1⟩
    · change (straighten c1 c2 c3 c4 c5 d1 d2 d3 d4
        (projIcc 0 1 zero_le_one (4*((s.val+1)/4)-1),φ)).val = z
      rw [e₄,projIcc_val,hs]
  apply le_antisymm
  · refine tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (fc.continuousAt.eventually_lt_const hr).filter_mono nhdsWithin_le_nhds] with z h₁ h₂
    obtain ⟨t,ht,e⟩ := point z h₁ h₂
    exact ⟨t,by rw [rect t ht,e]⟩
  · obtain ⟨t,ht,e⟩ := point y hy hr
    have h₁ := emb.isEmbedding.isInducing.map_nhds_eq t
    have ev : ∀ᶠ t' in 𝓝 t, D.rectangle ρ t' = coreChart D (g t') := by
      have ct : Continuous fun t : coreRectangle => 4*t.1.val-1 :=
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const
      exact (ct.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)).mono fun t' h => rect t' h
    rw [rect t ht,e] at h₁
    rw [← h₁,map_congr ev,show (fun t => coreChart D (g t)) = coreChart D ∘ g from rfl,← map_map]
    refine map_mono (tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall gm⟩)
    have := gc.tendsto t
    rwa [e] at this

/-- **The source on a parameter patch of a bridge.** Let `Y` be close to a catenoid of waist `a` on the unit ball around
`x`, with the bound `E` for its normalized mean curvature, and let a moved copy `p + L Y` be a chart of `M` near `x` with
the parameter domain `K`. Then the normalized curvature `Ω s² H`, `s = a cosh σ`, is bounded in the scaled `C^{0,α}` norm
by a multiple of `E`. -/
theorem catenoid_patch_source {α S : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ {Y : Plane → ExteriorAmbient} {a E : ℝ} {K : Set Plane} {p : ExteriorAmbient}
      {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {M : Set ExteriorAmbient}
      {ν : ExteriorAmbient → ExteriorAmbient} {H R : ExteriorAmbient → ℝ},
      IsClosed K → Convex ℝ K → (interior K).Nonempty → 0 < a → 4*(a*Real.cosh (S+1)) ≤ 1 → 0 ≤ E →
      ∀ x ∈ K, |x.1| ≤ S → nearCatenoid Y a x →
      (∀ y ∈ ball x 1, 0 < patchGram Y y ∧ |(a*Real.cosh x.1)^2*meanTrace Y y| ≤ E) →
      (∀ y ∈ ball x 1, ∀ z ∈ ball x 1,
        |(a*Real.cosh x.1)^2*meanTrace Y y-(a*Real.cosh x.1)^2*meanTrace Y z| ≤ E*dist y z^α) →
      (∀ y ∈ K ∩ closedBall x (1/2), map (fun y => p+L (Y y)) (𝓝[K] y) = 𝓝[M] (p+L (Y y)) ∧
        R (p+L (Y y)) = a*Real.cosh y.1) →
      unitNormalOn M ν → (∀ X ∈ M, curvatureAt M (ν X) X (H X)) →
        sourceBoundAt M (a*Real.cosh x.1) α κ (C*E) (fun X => Ω X*R X^2*H X) (p+L (Y x)) := by
  obtain ⟨LΩ,hLΩ,lipΩ⟩ := omega_lipschitz
  obtain ⟨K₀,hK₀,cmp⟩ := omega_comparison
  let q := Real.cosh S
  have q1 : 1 ≤ q := Real.one_le_cosh _
  refine ⟨1/(32*q),16*q*(3*2^2*(3*LΩ+K₀)),by positivity,by positivity,?_⟩
  intro Y a E K p L M ν H R cK vK fK d1 hS hE x hx hxS cat e₁ e₂ near hν hH
  let Φ : Plane → ExteriorAmbient := fun y => p+L (Y y)
  let n : Plane → ExteriorAmbient := fun y => L (nor y.1 y.2)
  let T := K ∩ closedBall x (1/2)
  have inb {y : Plane} (hy : y ∈ T) : y ∈ ball x 1 :=
    (mem_closedBall.mp hy.2).trans_lt (by norm_num)
  have S1 {y : Plane} (hy : y ∈ T) : |y.1| ≤ S+1 := by
    have h₁ : |y.1-x.1| ≤ dist y x := by rw [← Real.dist_eq]; exact le_max_left _ _
    linarith [abs_sub_abs_le_abs_sub y.1 x.1,mem_closedBall.mp hy.2]
  have S0 : 0 ≤ S := (abs_nonneg _).trans hxS
  have chS {y : Plane} (h : |y.1| ≤ S+1) : Real.cosh y.1 ≤ Real.cosh (S+1) := by
    rw [Real.cosh_le_cosh,abs_of_pos (show 0 < S+1 by linarith)]; exact h
  have hxT : x ∈ T := ⟨hx,mem_closedBall_self (by norm_num)⟩
  have hY (y : Plane) (hy : y ∈ T) : ContDiffAt ℝ 2 Y y := (cat y (inb hy)).1
  have hΦ (y : Plane) (hy : y ∈ T) : ContDiffAt ℝ 2 Φ y :=
    contDiffAt_const.add (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y (hY y hy))
  have jets (y : Plane) : jet (n y) Φ y.1 y.2 1 = jet (L (nor y.1 y.2)) (fun y => L (Y y)) y.1 y.2 1 := by
    simp only [jet,surfaceJet,Φ,n,deriv_const_add,deriv_const_add']
  have cosh2 {y : Plane} (hy : y ∈ T) : Real.cosh y.1 ≤ 2*Real.cosh x.1 ∧
      |Real.cosh x.1-Real.cosh y.1| ≤ 4*Real.cosh x.1*dist x y := by
    have d₁ : |y.1-x.1| ≤ dist x y := by rw [← Real.dist_eq,dist_comm x y]; exact le_max_left _ _
    have d₂ : dist x y ≤ 1/2 := mem_closedBall'.mp hy.2
    have bound (z : ℝ) (hz : |z-x.1| ≤ 1/2) : Real.cosh z ≤ 2*Real.cosh x.1 := by
      have e : Real.cosh z ≤ Real.cosh x.1*Real.exp |z-x.1| := by
        rw [Real.cosh_eq,Real.cosh_eq]
        have a₁ : Real.exp z ≤ Real.exp x.1*Real.exp |z-x.1| := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_abs_self (z-x.1)])
        have a₂ : Real.exp (-z) ≤ Real.exp (-x.1)*Real.exp |z-x.1| := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [neg_le_abs (z-x.1)])
        linarith
      have h₁ : Real.exp |z-x.1| ≤ 2 := by
        have h₂ := Real.exp_le_exp.mpr hz
        have h₃ := Real.one_sub_le_exp_neg (1/2)
        rw [Real.exp_neg] at h₃
        have p := Real.exp_pos (1/2)
        have h₄ := mul_le_mul_of_nonneg_right h₃ p.le
        rw [inv_mul_cancel₀ p.ne'] at h₄
        linarith
      have := mul_le_mul_of_nonneg_left h₁ (Real.cosh_pos x.1).le
      linarith
    refine ⟨bound y.1 (d₁.trans d₂),?_⟩
    have cv : Convex ℝ (closedBall x.1 (1/2)) := convex_closedBall _ _
    have m := cv.norm_image_sub_le_of_norm_deriv_le (f := Real.cosh) (C := 2*Real.cosh x.1)
      (fun z _ => Real.differentiable_cosh z) (fun z hz => by
        rw [Real.deriv_cosh,Real.norm_eq_abs]
        have : |Real.sinh z| ≤ Real.cosh z := by
          rw [Real.abs_sinh,← Real.cosh_abs z]; exact (Real.sinh_lt_cosh _).le
        exact this.trans (bound z (by rw [← Real.dist_eq]; exact mem_closedBall.mp hz)))
      (x := y.1) (y := x.1) (by rw [mem_closedBall,Real.dist_eq]; exact d₁.trans d₂)
      (mem_closedBall_self (by norm_num))
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm x.1 y.1] at m
    have h₁ := mul_le_mul_of_nonneg_left d₁ (by positivity : 0 ≤ 2*Real.cosh x.1)
    have : 0 ≤ 2*Real.cosh x.1*dist x y := by positivity
    linarith
  have ap : 0 < a*Real.cosh x.1 := mul_pos d1 (Real.cosh_pos _)
  have chx : Real.cosh x.1 ≤ q := by
    rw [Real.cosh_le_cosh]; exact hxS.trans (le_abs_self S)
  have RΦ (y : Plane) (hy : y ∈ T) : R (Φ y) = a*Real.cosh y.1 := (near y hy).2
  rw [← RΦ x hxT]
  have res := chart_source_bound (M := M) (ν := ν) (H := H) (wt := articleSectionTwoAuxiliaryAmbientOmega)
    (R := R) hν hH (Φ := Φ) (n := n) (D := K) (x := x) (r := 1/2) (r₁ := a*Real.cosh x.1)
    (m := a/4) (K := 2) (L := 16*q) (α := α) (κ := 1/(32*q)) (B := (3*LΩ+K₀)*E)
    cK vK fK hx (by norm_num) ap (by positivity) (by linarith)
    (by
      have := mul_le_mul_of_nonneg_left chx d1.le
      linarith)
    (by rw [show 1/(32*q)*(16*q) = 1/2 by field_simp; norm_num]; norm_num) (by positivity) ha ha1
    (by positivity) ?_ ?_ ?_ ?_ (by rw [RΦ x hxT]; exact ap) ?_ ?_
  · rw [show 16*q*(3*2^2*(3*LΩ+K₀))*E = 16*q*(3*2^2*((3*LΩ+K₀)*E)) by ring]
    exact res
  · exact (L.continuous.comp nor_continuous).continuousOn
  · intro y hy
    obtain ⟨j₁,j₂,_⟩ := jet_isometry L (nor y.1 y.2) Y y
    have dp : 0 < detJet (jet (n y) Φ y.1 y.2 1) := by
      rw [jets y,j₁]
      exact (e₁ y (inb hy)).1
    refine ⟨hΦ y hy,injective_of_detJet (hΦ y hy) dp,dp,?_⟩
    rw [jets y,j₂]
    refine (lt_of_lt_of_eq ?_ (L.inner_map_map _ _).symm)
    exact cat.oriented d1 (inb hy)
  · intro y hy
    exact (near y hy).1
  · intro y hy
    have h := (cat.chord d1 (mem_ball_self one_pos) (inb hy)).1
    change a/4*dist x y ≤ ‖(p+L (Y x))-(p+L (Y y))‖
    rw [add_sub_add_left_eq_sub,← map_sub,L.norm_map]
    exact h
  · intro y hy
    obtain ⟨h₁,h₂⟩ := cosh2 hy
    rw [RΦ y hy,RΦ x hxT]
    constructor
    · rw [abs_of_pos (mul_pos d1 (Real.cosh_pos _))]
      have := mul_le_mul_of_nonneg_left h₁ d1.le
      linarith
    · rw [← mul_sub,abs_mul,abs_of_pos d1]
      have := mul_le_mul_of_nonneg_left h₂ d1.le
      linarith
  · intro F y hy
    have val (z : Plane) : F z = Ω (Φ z)*((a*Real.cosh x.1)^2*meanTrace (Y) z) := by
      have := (jet_isometry L (nor z.1 z.2) Y z).2.2
      change Ω (Φ z)*(a*Real.cosh x.1)^2*jetTrace (jet (n z) Φ z.1 z.2 1) = _
      rw [jets z,this]
      unfold meanTrace
      ring
    have b₁ := (e₁ y (inb hy)).2
    have b₂ := (e₁ x (mem_ball_self one_pos)).2
    have b₃ := e₂ x (mem_ball_self one_pos) y (inb hy)
    change |(a*Real.cosh x.1)^2*meanTrace (Y) y| ≤ E at b₁
    change |(a*Real.cosh x.1)^2*meanTrace (Y) x| ≤ E at b₂
    change |(a*Real.cosh x.1)^2*meanTrace (Y) x-
      (a*Real.cosh x.1)^2*meanTrace (Y) y| ≤ E*dist x y^α at b₃
    rw [val y,val x]
    generalize (a*Real.cosh x.1)^2*meanTrace (Y) y = Py at *
    generalize (a*Real.cosh x.1)^2*meanTrace (Y) x = Px at *
    have o₁ (X : ExteriorAmbient) : |Ω X| ≤ K₀ := by
      rw [abs_of_pos (articleSectionTwoAuxiliaryAmbientOmega_pos _)]
      exact (cmp X X).1
    have d0 : 0 ≤ dist x y := dist_nonneg
    have d₂ : dist x y ≤ 1/2 := mem_closedBall'.mp hy.2
    constructor
    · rw [abs_mul]
      calc |Ω (Φ y)| *|Py| ≤ K₀*E := mul_le_mul (o₁ _) b₁ (abs_nonneg _) (by linarith)
        _ ≤ (3*LΩ+K₀)*E := mul_le_mul_of_nonneg_right (by linarith) hE
    · have dd : dist x y ≤ dist x y^α := by
        calc dist x y = dist x y^(1:ℝ) := (Real.rpow_one _).symm
          _ ≤ dist x y^α := Real.rpow_le_rpow_of_exponent_ge' d0 (by linarith) ha.le ha1.le
      have w₁ : |Ω (Φ x)-Ω (Φ y)| ≤ 3*LΩ*dist x y^α := by
        have h := (cat.chord d1 (mem_ball_self one_pos) (inb hy)).2
        have h₁ : ‖Φ x-Φ y‖ = ‖Y x-Y y‖ := by
          change ‖(p+L _)-(p+L _)‖ = _
          rw [add_sub_add_left_eq_sub,← map_sub,L.norm_map]
        have h₂ : a*(3*Real.cosh (|x.1|+1)) ≤ 3 := by
          have := mul_le_mul_of_nonneg_left (chS (y := (|x.1|+1,0)) (by
            change |(|x.1|+1)| ≤ S+1
            rw [abs_of_pos (by positivity)]
            linarith)) d1.le
          change a*Real.cosh (|x.1|+1) ≤ _ at this
          linarith
        have h₃ : ‖Φ x-Φ y‖ ≤ 3*dist x y^α := by
          rw [h₁]
          exact h.trans (mul_le_mul h₂ dd d0 (by norm_num))
        calc _ ≤ LΩ*‖Φ x-Φ y‖ := lipΩ _ _
          _ ≤ LΩ*(3*dist x y^α) := mul_le_mul_of_nonneg_left h₃ hLΩ
          _ = _ := by ring
      have e : Ω (Φ x)*Px-Ω (Φ y)*Py = (Ω (Φ x)-Ω (Φ y))*Px+Ω (Φ y)*(Px-Py) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      have p0 : 0 ≤ dist x y^α := Real.rpow_nonneg d0 α
      have u₁ := mul_le_mul w₁ b₂ (abs_nonneg _) (by positivity)
      have u₂ := mul_le_mul (o₁ (Φ y)) b₃ (abs_nonneg _) (by linarith : 0 ≤ K₀)
      have u₃ : dist x y^α ≤ (dist x y/(1/2))^α :=
        Real.rpow_le_rpow d0 (by linarith) ha.le
      have u₄ := mul_le_mul_of_nonneg_left u₃ (by positivity : 0 ≤ (3*LΩ+K₀)*E)
      linarith

/-- **The source on the core of a half bridge.** At the points with `|σ| ≤ S` of a surface `M` of which the
bridge patch is a neighbourhood, the normalized curvature `Ω s² H`, `s = a cosh σ`, is bounded in the scaled
`C^{0,α}` norm by a multiple of the bound `E` for the parameter patches. -/
theorem bridge_core_source {α S : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ {D : StackHalfBridge} {ρ τ ε E : ℝ}
      {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {M : Set ExteriorAmbient}
      {ν : ExteriorAmbient → ExteriorAmbient} {H R : ExteriorAmbient → ℝ},
      D.valid ρ → 4*ρ < 1 → 4*(D.a*Real.cosh (S+1)) ≤ ρ → 0 ≤ E →
      bridgeError true D.χ D.a D.k 0 D.c α τ S ε E (Function.uncurry D.B) →
      (∀ y ∈ halfStrip, |y.1| ≤ S+1 → L '' range (D.rectangle ρ) ∈ 𝓝[M] (L (coreChart D y))) →
      L '' range (D.rectangle ρ) ⊆ M →
      (∀ y ∈ halfStrip, |y.1| ≤ S+1 → R (L (coreChart D y)) = D.a*Real.cosh y.1) →
      unitNormalOn M ν → (∀ X ∈ M, curvatureAt M (ν X) X (H X)) →
      ∀ x ∈ halfStrip, |x.1| ≤ S →
        sourceBoundAt M (D.a*Real.cosh x.1) α κ (C*E) (fun X => Ω X*R X^2*H X) (L (coreChart D x)) := by
  obtain ⟨κ,C,hκ,hC,main⟩ := catenoid_patch_source (S := S) ha ha1
  refine ⟨κ,C,hκ,hC,?_⟩
  intro D ρ τ ε E L M ν H R hv hρ hS hE err near sub hR hν hH x hx hxS
  have valid := hv
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,emb⟩ := valid
  have pi4 : Real.pi/2 ≤ 4 := by linarith [Real.pi_le_four]
  obtain ⟨cat,e₁,e₂⟩ := err.1 x hxS ((show |x.2| ≤ Real.pi/2 from hx).trans pi4)
  have S0 : 0 ≤ S := (abs_nonneg _).trans hxS
  have res := main (Y := coreChart D) (p := 0) (L := L) (M := M) (R := R) halfStrip_closed halfStrip_convex
    halfStrip_fat d1 (by linarith) hE x hx hxS cat e₁ e₂ (fun y hy => ?_) hν hH
  · simp only [zero_add] at res
    exact res
  simp only [zero_add]
  have hyS : |y.1| ≤ S+1 := by
    have h₁ : |y.1-x.1| ≤ dist y x := by rw [← Real.dist_eq]; exact le_max_left _ _
    linarith [abs_sub_abs_le_abs_sub y.1 x.1,mem_closedBall.mp hy.2]
  refine ⟨?_,hR y hy.1 hyS⟩
  have factor : forcedFactor D.χ D.a D.k D.c y.1 y.2 < ρ := by
    have h₁ := (forced_factor_bounds c1 c2 c3 c4 c5 d1 (σ := y.1) (k := D.k) (c := D.c) (φ := y.2) (by
      have : 0 ≤ D.a*(4+|D.k|/2) := by positivity
      linarith) (by linarith) hy.1).2
    have h₂ : D.a*Real.cosh y.1 ≤ D.a*Real.cosh (S+1) := by
      refine mul_le_mul_of_nonneg_left ?_ d1.le
      rw [Real.cosh_le_cosh,abs_of_pos (show 0 < S+1 by linarith)]; exact hyS
    have h₃ : 0 < D.a*Real.cosh y.1 := mul_pos d1 (Real.cosh_pos _)
    linarith
  have cd : ContinuousAt (coreChart D) y :=
    (cat y ((mem_closedBall.mp hy.2).trans_lt (by norm_num))).1.continuousAt
  have h₁ := core_nhds hv hy.1 factor cd
  have h₂ : 𝓝[M] (L (coreChart D y)) = 𝓝[L '' range (D.rectangle ρ)] (L (coreChart D y)) :=
    le_antisymm (nhdsWithin_le_iff.mpr (near y hy.1 hyS)) (nhdsWithin_mono _ sub)
  rw [h₂,show (fun y => L (coreChart D y)) = L ∘ coreChart D from rfl,← map_map,h₁]
  exact L.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
  {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ ζ : ℝ} {u : ℕ → stackCylinder → ℝ}
  {D : (i : ℕ) → Fin (N i) → StackHalfBridge}

/-- Points of a bridge patch inside the seam have the patch as a neighbourhood in the surface. -/
theorem stack_patch_nhds (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/120)
    (H : ∀ k ∈ Finset.Icc 1 ell, sheetSetting a o p ell ρ ζ u D k)
    (pd : Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
      Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
        ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    {i : ℕ} (hi : i ∈ Finset.Ioo 0 ell) (j : Fin (N i)) {X : ExteriorAmbient}
    (hX : X ∈ (D i j).patch ρ (a i j) (o i j) (p i j))
    (hr : stackRadius (a i j) (o i j) (p i j) X ≠ 4*ρ) :
    (D i j).patch ρ (a i j) (o i j) (p i j) ∈ 𝓝[stackSurface a o p ell ρ u D] X := by
  classical
  let W := Σ i : Finset.Ioo 0 ell, Fin (N i)
  let A : Finset.Icc 1 ell ⊕ W → Set ExteriorAmbient := Sum.elim
    (fun k => outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k))
    (fun e => (D e.1 e.2).patch ρ (a e.1 e.2) (o e.1 e.2) (p e.1 e.2))
  have io := Finset.mem_Ioo.mp hi
  have mem : ell ∈ Finset.Icc 1 ell := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  let e₀ : W := ⟨⟨i,hi⟩,j⟩
  refine piece_nhds (A := A) (k := Sum.inr e₀) ?_ ?_ ?_
  · rintro (k | e)
    · exact (H k k.property).closed k k.property
    · exact (H ell mem).patch_closed e.1 e.1.property e.2
  · rintro Y (hY | hY)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hY
      exact mem_iUnion.mpr ⟨Sum.inl k,hk⟩
    · obtain ⟨i',hY⟩ := mem_iUnion.mp hY
      obtain ⟨j',hY⟩ := mem_iUnion.mp hY
      exact mem_iUnion.mpr ⟨Sum.inr ⟨i',j'⟩,hY⟩
  · rintro (⟨k,hk⟩ | e) hne hmem
    · obtain ⟨c1,c2,c3⟩ := (H k hk).contact i hi j
      have arc (t : ℝ) (ht : t = 1 ∨ t = -1)
          (hm : X ∈ range ((D i j).arc ρ (a i j) (o i j) (p i j) t)) : False := by
        obtain ⟨φ,rfl⟩ := hm
        exact hr (stack_arc_radius hρ hρ1 (a i j) (o i j) (p i j) t ((H k hk).outer i hi j t ht) φ).1
      by_cases e1 : k = i
      · subst e1
        exact arc (-1) (.inr rfl) (c1 ▸ ⟨hX,hmem⟩)
      by_cases e2 : k = i+1
      · subst e2
        exact arc 1 (.inl rfl) (c2 ▸ ⟨hX,hmem⟩)
      exact disjoint_left.mp (c3 k hk e1 e2) hX hmem
    · exact disjoint_left.mp (pd fun h : e = e₀ => hne (congrArg Sum.inr h)) hmem hX

/-- **The bridge cores of the constructed stacking.** At every point with `|σ| ≤ S` of every half bridge the
normalized curvature `Ω R² H`, `R = a cosh σ`, is bounded in the scaled Hölder norm by a multiple of the bound
`E` of the bridge estimate. -/
theorem stacking_core_points (N : ℕ → ℕ) (M : ℕ) {q C d A α S : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (ha : 0 < α) (ha1 : α < 1) :
    ∃ κ C₁ : ℝ, 0 < κ ∧ 0 < C₁ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) β
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount N i) → StackHalfBridge,
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).valid ρ) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j,
          (D i j).patchHeights ρ (stackingHalfGapHeight β i + A*τ)) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
            ((D i j).outer (-1)) ∧
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
            ((D i j).outer 1)) →
        ∀ (sc : (i : ℕ) → Fin (stackingHeightSourceCount N i) → ExteriorAmbient → ℝ)
          (R : ExteriorAmbient → ℝ) (δ : ℝ),
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).placedScale ρ (a i j) (o i j) (p i j) (sc i j)) →
        stackingScale a o p (M+2) ρ δ u D sc R →
        let W := stackSurface a o p (M+2) ρ u D
        ∀ (ν : ExteriorAmbient → ExteriorAmbient) (H : ExteriorAmbient → ℝ), unitNormalOn W ν →
          (∀ X ∈ W, curvatureAt W (ν X) X (H X)) →
        ∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∀ ε E : ℝ, 0 ≤ E → (D i j).a ≤ A*τ →
          bridgeError true (D i j).χ (D i j).a (D i j).k 0 (D i j).c α τ S ε E
            (Function.uncurry (D i j).B) →
          ∀ x ∈ halfStrip, |x.1| ≤ S →
            let X := stackFrame (a i j) (o i j) (p i j) (coreChart (D i j) x)
            X ∈ W ∧ R X = (D i j).a*Real.cosh x.1 ∧
              sourceBoundAt W (R X) α κ (C₁*E) (fun X => Ω X*R X^2*H X) X := by
  obtain ⟨κ,C₁,hκ,hC₁,core⟩ := bridge_core_source (S := S) ha ha1
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have c1 := Real.one_le_cosh (S+1)
  refine ⟨κ,C₁,hκ,hC₁,?_⟩
  filter_upwards [stack_sheet_setting N M hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    stack_patches_disjoint N M hq hq1 hC hd hA,self_mem_nhdsWithin,
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/400),
    hr.eventually_lt_const (show 0 < 1/(4*(A*Real.cosh (S+1))) by positivity)]
    with τ set disj ht hρ hρ'
  change 0 < τ at ht
  intro w z hz sep data β a u o p ρ D V T G sc R δ hsc hR W ν H hν hH i hi j ε E hE hat err x hx hxS
  have set := set w z hz sep data D V T G
  have pd := disj w z hz sep data D T
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < 1/400 at hρ
  let L := stackFrame (a i j) (o i j) (p i j)
  have ap : 0 < (D i j).a := (V i hi j).2.1.1
  have small : 4*((D i j).a*Real.cosh (S+1)) ≤ ρ := by
    have h₁ := (lt_div_iff₀ (by positivity : 0 < 4*(A*Real.cosh (S+1)))).mp hρ'
    have h₂ := mul_le_mul_of_nonneg_right hat (by positivity : 0 ≤ Real.cosh (S+1))
    have h₃ : ρ*ρ = τ := Real.mul_self_sqrt ht.le
    have h₄ := mul_le_mul_of_nonneg_right h₁.le hρ0.le
    change ρ*(4*(A*Real.cosh (S+1)))*ρ ≤ 1*ρ at h₄
    have h₅ : ρ*(4*(A*Real.cosh (S+1)))*ρ = 4*(A*τ*Real.cosh (S+1)) := by rw [← h₃]; ring
    linarith
  obtain ⟨⟨c1',c2',c3',c4',c5'⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := V i hi j
  obtain ⟨_,s₂,s₃,_⟩ := hsc i hi j
  have pt (y : Plane) (hy : y ∈ halfStrip) (h : |y.1| ≤ S+1) :
      L (coreChart (D i j) y) ∈ (D i j).patch ρ (a i j) (o i j) (p i j) ∧
        sc i j (L (coreChart (D i j) y)) = (D i j).a*Real.cosh y.1 ∧
        (D i j).a*Real.cosh y.1 ≤ ρ/4 := by
    have ch : Real.cosh y.1 ≤ Real.cosh (S+1) := by
      rw [Real.cosh_le_cosh]; exact h.trans (le_abs_self _)
    have h₂ := mul_le_mul_of_nonneg_left ch d1.le
    have h₁ := (forced_factor_bounds c1' c2' c3' c4' c5' d1 (σ := y.1) (k := (D i j).k) (c := (D i j).c)
      (φ := y.2) (by
        have : 0 ≤ (D i j).a*(4+|(D i j).k|/2) := by positivity
        linarith) (by linarith) hy).2
    have h₃ := s₃ y ⟨hy,by linarith⟩
    exact ⟨h₃.1,h₃.2,by linarith⟩
  have scale (y : Plane) (hy : y ∈ halfStrip) (h : |y.1| ≤ S+1) :
      R (L (coreChart (D i j) y)) = (D i j).a*Real.cosh y.1 := by
    obtain ⟨m₁,m₂,_⟩ := pt y hy h
    rw [hR.2.1 i hi j _ m₁,m₂]
  have sub : (D i j).patch ρ (a i j) (o i j) (p i j) ⊆ W := fun X hX =>
    .inr (mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨j,hX⟩⟩)
  have near (y : Plane) (hy : y ∈ halfStrip) (h : |y.1| ≤ S+1) :
      L '' range ((D i j).rectangle ρ) ∈ 𝓝[W] (L (coreChart (D i j) y)) := by
    obtain ⟨m₁,m₂,m₃⟩ := pt y hy h
    refine stack_patch_nhds hρ0 (by linarith) set pd hi j m₁ fun e => ?_
    have := s₂ _ m₁ (by rw [e]; linarith)
    rw [m₂,e] at this
    linarith
  have xS : |x.1| ≤ S+1 := by linarith
  refine ⟨sub (pt x hx xS).1,scale x hx xS,?_⟩
  change sourceBoundAt W (R (L (coreChart (D i j) x))) α κ (C₁*E) _ (L (coreChart (D i j) x))
  rw [scale x hx xS]
  exact core (V i hi j) (by linarith) small hE err near sub scale hν hH x hx hxS

end SteklovLean.Realization.Finite.StackOuter
