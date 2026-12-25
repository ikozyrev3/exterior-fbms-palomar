module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.GraphScale
public import SteklovLean.Realization.Finite.WallGraphScale

@[expose] public section

/-!
# The sheets of a stacking have bounded geometry

`stack_sheet_scaled`: at the points of the sheets outside the seams there is a chart of the stacking with a constant which
does not depend on `τ`, at the scale `R`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder StripJacobi BridgeScale InitialError FreeBoundary StackHalfBridge
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)
variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
  {ρ δ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}

/-- The scale at every retained point of the compact part. -/
theorem sheetSetting.scale_cut {s : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ}
    {ζ : ℝ} (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hR : stackingScale a o p ell ρ δ u D s R)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (hρδ : 40*ρ ≤ δ) {q : stackCylinder}
    (mem : q ∈ stackCut a o p ell ρ k (u k)) (h4 : ‖annulusCylinderPosition (4/5) q‖ ≤ 4) :
    ρ/3 ≤ R (outerSheet (4/5) (u k) q) ∧ R (outerSheet (4/5) (u k) q) ≤ 5 ∧
      ∀ j : stackMarks ell N k, R (outerSheet (4/5) (u k) q) ≤ 10/δ*centreDistance (stackCentre a j) q := by
  obtain ⟨g₁,_,g₃,_⟩ := hR.2.2 k H.mem q mem
  set X := outerSheet (4/5) (u k) q with hX
  have rad := (position_radius q).1.trans h4
  have dst (i : ℕ) (hi : i ∈ Finset.Ioo 0 ell) (hik : i = k-1 ∨ i = k) (j : Fin (N i)) :
      ρ ≤ centreDistance (boundaryCylinderPoint (4/5) (a i j)) q ∧
      2/3*ρ ≤ ‖X-stackPoint (a i j) (o i j) (p i j)‖ ∧ ‖X-stackPoint (a i j) (o i j) (p i j)‖ ≤
        2*centreDistance (boundaryCylinderPoint (4/5) (a i j)) q := by
    have hi' := Finset.mem_Ioo.mp hi
    have h₁ := mem.1 ⟨⟨⟨i,hi'.2⟩,hi'.1,hik⟩,j⟩
    have h₂ := abs_le.mp (H.distance hζ hρ mem.1 h4 hi j)
    change ρ ≤ centreDistance (boundaryCylinderPoint (4/5) (a i j)) q at h₁
    exact ⟨h₁,by linarith [h₂.1],by linarith [h₂.2]⟩
  have bounds : ρ/3 ≤ R X ∧ R X ≤ 5 := by
    by_cases ex : ∃ i ∈ Finset.Ioo 0 ell, (i = k-1 ∨ i = k) ∧ ∃ j,
        ‖X-stackPoint (a i j) (o i j) (p i j)‖ ≤ δ
    · obtain ⟨i,hi,hik,j,hj⟩ := ex
      obtain ⟨_,e₁,e₂⟩ := g₁ i hi hik j hj
      have := (dst i hi hik j).2.1
      exact ⟨le_trans (by linarith) e₁,e₂.trans (by linarith)⟩
    · obtain ⟨e₁,e₂⟩ := g₃ fun i hi hik j => by
        by_contra! hlt
        exact ex ⟨i,hi,hik,j,hlt.le⟩
      exact ⟨le_trans (by linarith) e₁,e₂.trans (by linarith)⟩
  refine ⟨bounds.1,bounds.2,?_⟩
  rintro ⟨⟨⟨i,hi₂⟩,hi₁,hik⟩,j⟩
  have hi : i ∈ Finset.Ioo 0 ell := Finset.mem_Ioo.mpr ⟨hi₁,hi₂⟩
  change R X ≤ 10/δ*centreDistance (boundaryCylinderPoint (4/5) (a i j)) q
  obtain ⟨_,_,d₂⟩ := dst i hi hik j
  have c0 : 0 ≤ centreDistance (boundaryCylinderPoint (4/5) (a i j)) q := dist_nonneg
  have big : 80 ≤ 10/δ := by rw [le_div_iff₀ hδ]; linarith
  by_cases hj : ‖X-stackPoint (a i j) (o i j) (p i j)‖ ≤ δ
  · have e₂ := (g₁ i hi hik j hj).2.2
    have := mul_le_mul_of_nonneg_right big c0
    refine (e₂.trans ?_).trans this
    linarith
  · have : δ ≤ 2*centreDistance (boundaryCylinderPoint (4/5) (a i j)) q := by linarith [not_le.mp hj]
    refine bounds.2.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    linarith

/-- Patches of size `r` around a point at distance at least `27r` from the centres stay at distance `r` from the marks. -/
theorem ball_wallRegion {q : stackCylinder} (h4 : ‖annulusCylinderPosition (4/5) q‖ ≤ 4) {r : ℝ}
    (h : ∀ j : stackMarks ell N k, 27*r ≤ centreDistance (stackCentre a j) q) :
    upperHalf T₀ ∩ closedBall ((q.1 : ℝ),Real.Angle.toReal q.2) r ⊆ wallRegion (markAngle (ell := ell) (k := k) a) r := by
  let x : Plane := (q.1,Real.Angle.toReal q.2)
  intro y hy
  refine ⟨hy.1,fun j => ?_⟩
  have d : dist x y ≤ r := mem_closedBall'.mp hy.2
  have h₁ := (h j).trans (centre_separation _ q h4)
  have h₂ := angleChord_lift_lipschitz (-markAngle a j+x.2) (-markAngle a j+y.2)
  have e : ((-markAngle a j+x.2 : ℝ) : Real.Angle) =
      ((HSub.hSub (α := AddCircle (2*Real.pi)) (β := AddCircle (2*Real.pi)) q.2 (a j.1.val.val j.2)) : Real.Angle) := by
    rw [Real.Angle.coe_add,Real.Angle.coe_neg]
    change -((Real.Angle.toReal (a j.1.val.val j.2) : ℝ) : Real.Angle)+
      ((Real.Angle.toReal q.2 : ℝ) : Real.Angle) = _
    rw [Real.Angle.coe_toReal,Real.Angle.coe_toReal]
    exact neg_add_eq_sub (α := AddCircle (2*Real.pi)) _ _
  have h₃ : |x.1-y.1| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_left _ _
  have h₄ : |x.2-y.2| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_right _ _
  rw [e,add_sub_add_left_eq_sub] at h₂
  have h₅ := (abs_le.mp h₂).2
  have h₆ := (abs_le.mp h₃).2
  change 27*r ≤ 9*(x.1-T₀+_) at h₁
  linarith

/-- **Charts of bounded geometry on the sheets of a stacking**, outside the seams. -/
theorem stack_sheet_scaled {L : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
        {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}
        {s : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ} {δ₁ C₀ : ℝ},
        sheetSetting a o p ell (Real.sqrt τ) (1/4) u D k → stackingScale a o p ell (Real.sqrt τ) δ u D s R →
        stackingScaleEnds a o p ell (Real.sqrt τ) δ₁ C₀ u R →
        ∀ {b : ℝ} {w : stackMarks ell N k → ℝ}, |b| ≤ L*(τ*|Real.log τ|) → ∑ j, |w j| ≤ L*τ →
          (∀ r : ℝ, 0 < r → ∀ (x : Plane) (hx : x ∈ wallRegion (markAngle (ell := ell) (k := k) a) r),
            u k (⟨x.1,hx.1⟩,(x.2 : AddCircle (2*Real.pi))) =
              wallField b (markAngle (ell := ell) (k := k) a) w x) →
        ∀ q ∈ stackCut a o p ell (Real.sqrt τ) k (u k), stackCut a o p ell (Real.sqrt τ) k (u k) ∈ 𝓝 q →
          outerSheet (4/5) (u k) '' stackCut a o p ell (Real.sqrt τ) k (u k) ∈
            𝓝[stackSurface a o p ell (Real.sqrt τ) u D] (outerSheet (4/5) (u k) q) →
          Real.sqrt τ/3 ≤ R (outerSheet (4/5) (u k) q) ∧
          ∃ Φ T y, surfaceChart (stackSurface a o p ell (Real.sqrt τ) u D) Φ T y ∧ Φ y = outerSheet (4/5) (u k) q ∧
            chartScale Φ y (R (outerSheet (4/5) (u k) q)) C := by
  let κ₁ := δ/270
  have hκ₁ : 0 < κ₁ := by unfold κ₁; positivity
  have hκ₂ : κ₁ ≤ 1 := by unfold κ₁; linarith
  obtain ⟨r₀,K,hr₀,hK,main⟩ := wall_graph_jets (κ := (κ₁/3)^2) hL (by positivity)
    (pow_le_one₀ (by positivity) (by linarith))
  obtain ⟨C₁,hC₁,ends⟩ := wall_end_scale
  let K₁ := 1/κ₁+5/r₀
  have hK₁ : 0 < K₁ := by unfold K₁; positivity
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨32+K*K₁+C₁,by positivity,?_⟩
  filter_upwards [main,ends hL,self_mem_nhdsWithin,hr.eventually_lt_const (show 0 < min (δ/40) r₀ by positivity)]
    with τ main ends ht hρ1
  change 0 < τ at ht
  intro N a o p ell u D k s R δ₁ C₀ set hR hRe b w hb hw val q qmem n₁ n₂
  set ρ := Real.sqrt τ with eρ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ^2 = τ := Real.sq_sqrt ht.le
  have e₁ : 40*ρ ≤ δ := by linarith [hρ1.trans_le (min_le_left _ _)]
  have e₂ : ρ ≤ r₀ := (hρ1.trans_le (min_le_right _ _)).le
  let v := markAngle (ell := ell) (k := k) a
  let Ψ := auxSheet (4/5) (wallField b v w)
  set X := outerSheet (4/5) (u k) q with hX
  -- the lifted point
  let x : Plane := (q.1,Real.Angle.toReal q.2)
  have hx : x ∈ upperHalf T₀ := q.1.2
  have hx' : T₀ ≤ x.1 := hx
  have ex : cylinderPoint T₀ x = q := by
    rw [cylinderPoint_eq hx]
    exact Prod.ext rfl (Real.Angle.coe_toReal q.2)
  have px : annulusCylinderPosition (4/5) q = annulusPosition (4/5) x.1 x.2 := by
    conv_lhs => rw [← ex,cylinderPoint_eq hx]
    exact annulusCylinderPosition_coe _ _ _
  have planar {r : ℝ} (hr : 0 < r) (z : Plane) (hz : z ∈ wallRegion v r) :
      Ψ z = outerSheet (4/5) (u k) (cylinderPoint T₀ z) := by
    rw [cylinderPoint_eq hz.1]
    exact (outerSheet_planar (u k) _ z hz.1 (val r hr z hz)).symm
  have chart (sm : ContDiffAt ℝ 2 Ψ x) (inj : Injective (fderiv ℝ Ψ x))
      (ev : ∀ᶠ z in 𝓝[upperHalf T₀] x, Ψ z = outerSheet (4/5) (u k) (cylinderPoint T₀ z)) :
      surfaceChart (stackSurface a o p ell ρ u D) Ψ (upperHalf T₀) x ∧ Ψ x = X :=
    ⟨⟨sm,inj,upperHalf_convex _,upperHalf_fat _,hx,
      sheet_nhds set.embedding hx (by rw [ex]; exact n₁)
        (fun Y hY => .inl (mem_iUnion.mpr ⟨⟨k,set.mem⟩,hY⟩)) (by rw [ex]; exact n₂) ev⟩,
      by rw [ev.self_of_nhdsWithin hx,ex]⟩
  rcases le_or_gt 4 ‖annulusPosition (4/5) x.1 x.2‖ with far | near
  · -- the ends
    have top : T₀+5/4 ≤ x.1 := level_high hx' far
    have eR : R X = annulusRadius (4/5) x.1 := (hRe k set.mem q qmem).1 (by
      change T₀+1 ≤ x.1
      linarith)
    have l1 : 4/5 ≤ annulusRadius (4/5) x.1 := annulusRadius_ge_boundary_radius (by norm_num) (by norm_num) hx'
    have l0 : 0 < annulusRadius (4/5) x.1 := by linarith
    have sc := ends b v w hb hw x (by linarith) far
    have ev : ∀ᶠ z in 𝓝[upperHalf T₀] x, Ψ z = outerSheet (4/5) (u k) (cylinderPoint T₀ z) := by
      have hi : ∀ᶠ z : Plane in 𝓝 x, T₀+1 < z.1 := continuous_fst.continuousAt.eventually_const_lt (by linarith)
      filter_upwards [hi.filter_mono nhdsWithin_le_nhds] with z hz
      refine planar one_pos z ⟨by linarith,fun j => ?_⟩
      have : 0 ≤ angleChord ((-v j+z.2 : ℝ) : Real.Angle) := norm_nonneg _
      linarith
    obtain ⟨c₁,c₂⟩ := chart sc.smooth (sc.inj l0 hC₁) ev
    have le : C₁ ≤ 32+K*K₁+C₁ := by linarith [show 0 < K*K₁ by positivity]
    rw [eR]
    exact ⟨by linarith,Ψ,_,x,c₁,c₂,sc.mono l0 hC₁ l0 (by positivity) (mul_le_mul_of_nonneg_right le l0.le)
      (mul_le_mul_of_nonneg_right le l0.le)⟩
  -- the compact part
  have h4 : ‖annulusCylinderPosition (4/5) q‖ ≤ 4 := by rw [px]; exact near.le
  obtain ⟨R₁,R₂,R₃⟩ := set.scale_cut le_rfl hR hρ hδ hδ1 e₁ qmem h4
  rw [← hX] at R₁ R₂ R₃
  have R0 : 0 < R X := by linarith
  let r := min (κ₁*R X) r₀
  have hr : 0 < r := by unfold r; positivity
  have r₁ : r ≤ κ₁*R X := min_le_left _ _
  have r₂ : r ≤ r₀ := min_le_right _ _
  have r₃ : (κ₁/3)^2*τ ≤ r^2 := by
    rw [← ρ2,← mul_pow]
    refine pow_le_pow_left₀ (by positivity) (le_min ?_ ?_) 2
    · have := mul_le_mul_of_nonneg_left R₁ hκ₁.le
      linarith
    · exact (mul_le_of_le_one_left hρ.le (by linarith)).trans e₂
  have r₄ : R X ≤ K₁*r := by
    rcases min_choice (κ₁*R X) r₀ with e | e
    · have e' : r = κ₁*R X := e
      calc R X = 1/κ₁*r := by rw [e']; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold K₁; linarith [show 0 < 5/r₀ by positivity]) hr.le
    · have e' : r = r₀ := e
      calc R X ≤ 5/r₀*r := by rw [e',div_mul_cancel₀ _ hr₀.ne']; exact R₂
        _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold K₁; linarith [show 0 < 1/κ₁ by positivity]) hr.le
  have reg : upperHalf T₀ ∩ closedBall x r ⊆ wallRegion v r := by
    refine ball_wallRegion h4 fun j => ?_
    have h := r₁.trans (mul_le_mul_of_nonneg_left (R₃ j) hκ₁.le)
    have e : κ₁*(10/δ*centreDistance (stackCentre a j) q) = centreDistance (stackCentre a j) q/27 := by
      have h : κ₁*(10/δ) = 1/27 := by
        unfold κ₁
        rw [div_mul_div_comm,div_eq_div_iff (by positivity) (by norm_num)]
        ring
      rw [← mul_assoc,h]
      ring
    rw [e] at h
    linarith
  obtain ⟨sm,one,two⟩ := main b v w hb hw r hr r₂ r₃ x hx reg near
  have ev : ∀ᶠ z in 𝓝[upperHalf T₀] x, Ψ z = outerSheet (4/5) (u k) (cylinderPoint T₀ z) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (closedBall_mem_nhds x hr)] with z h₁ h₂
    exact planar hr z (reg ⟨h₁,h₂⟩)
  have inj : Injective (fderiv ℝ Ψ x) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h := (one y).1
    rw [hy,norm_zero] at h
    exact norm_le_zero_iff.mp (by linarith)
  obtain ⟨c₁,c₂⟩ := chart sm inj ev
  obtain ⟨j₀,j₁,j₂⟩ := rescaled_jet (R X) sm
  have P0 : 0 < K*K₁ := by positivity
  refine ⟨R₁,_,_,0,c₁.rescale R0,?_,j₀,fun y => ?_,fun y => ?_,fun y z => ?_⟩
  · change Ψ (x+R X • (0:Plane)) = X
    rw [smul_zero,add_zero,c₂]
  · rw [j₁,norm_smul,Real.norm_eq_abs,abs_of_pos R0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (one y).1 R0.le)
    have h : R X/(32+K*K₁+C₁) ≤ R X/32 := div_le_div_of_nonneg_left R0.le (by norm_num) (by linarith)
    refine (mul_le_mul_of_nonneg_right h (norm_nonneg y)).trans (le_of_eq ?_)
    ring
  · rw [j₁,norm_smul,Real.norm_eq_abs,abs_of_pos R0]
    refine (mul_le_mul_of_nonneg_left (one y).2 R0.le).trans ?_
    have h : 13*(R X*‖y‖) ≤ (32+K*K₁+C₁)*(R X*‖y‖) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · rw [j₂,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos R0]
    have h₀ : ‖fderiv ℝ (fderiv ℝ Ψ) x y z‖ ≤ K/r*(‖y‖*‖z‖) := by
      have h := ((fderiv ℝ (fderiv ℝ Ψ) x).le_opNorm₂ y z)
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right two (by positivity))
    have h₁ : R X*(K/r) ≤ K*K₁ := by
      rw [mul_div_assoc',div_le_iff₀ hr]
      linarith [mul_le_mul_of_nonneg_left r₄ hK.le]
    calc R X*(R X*‖fderiv ℝ (fderiv ℝ Ψ) x y z‖) ≤ R X*(R X*(K/r*(‖y‖*‖z‖))) := by gcongr
      _ = R X*(K/r)*(R X*(‖y‖*‖z‖)) := by ring
      _ ≤ (32+K*K₁+C₁)*(R X*(‖y‖*‖z‖)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

end SteklovLean.Realization.Finite.StackOuter
