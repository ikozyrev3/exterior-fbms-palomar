module

public import SteklovLean.Realization.Finite.AnnulusLogDistanceGrowth
public import SteklovLean.Realization.Nonlinear.CanonicalCollar
public import SteklovLean.Realization.Nonlinear.MirrorNeck

@[expose] public section

/-! **The collar charts at mirrored half centres are mirror images**: `Z' (conj y) = mirror (Z y)` (`CanonicalCollar.mirror`), since the charts are determined by the surface (`CanonicalCollar`). -/
noncomputable section
open Set Metric Filter Topology Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.StackOuter
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Circ" => AddCircle (2 * Real.pi)
local notation "cj" => (starRingEnd ℂ)

theorem centreGraph_mirror (c : ℝ) {ω θ θ' : Real.Angle} (h : θ' = ω - θ) {f f' : Pl → ℝ} {x : ℂ} (hf : f' (x.re, -x.im) = f (x.re, x.im)) : centreGraph c θ' f' (cj x) = planeMirror ω (centreGraph c θ f x) := by
  have e : articlePregluingVerticalGraphPoint f' ((cj x).re, (cj x).im) = SteklovLean.Realization.Flux.mirror (articlePregluingVerticalGraphPoint f (x.re, x.im)) := by
    rw [Complex.conj_re, Complex.conj_im]
    ext i
    fin_cases i <;> simp [articlePregluingVerticalGraphPoint, SteklovLean.Realization.Flux.mirror, SteklovLean.Realization.Flux.vec3, hf]
  unfold centreGraph
  rw [e, SteklovLean.Realization.Flux.mirror_chart, ← planeMirror_halfFrame c h, mirrorIso_apply]

theorem cylinderPoint_mark {c : ℝ} {ω θ θ' : Circ} (h : θ' = ω - θ) (y : ℂ) :
    StackOuter.cylinderPoint (Real.artanh c) (markPoint c (Real.Angle.toReal θ') (cj y)) = cylinderMirror ω (StackOuter.cylinderPoint (Real.artanh c) (markPoint c (Real.Angle.toReal θ) y)) := by
  have t (z : Circ) : ((Real.Angle.toReal z : ℝ) : Circ) = z := Real.Angle.coe_toReal z
  refine Prod.ext ?_ ?_
  · change (⟨max _ (Real.artanh c + (cj y).re / c), _⟩ : Ici (Real.artanh c)) = ⟨max _ (Real.artanh c + y.re / c), _⟩
    simp only [Complex.conj_re]
  · change (((Real.Angle.toReal θ') + (cj y).im / c : ℝ) : Circ) = ω - (((Real.Angle.toReal θ) + y.im / c : ℝ) : Circ)
    rw [Complex.conj_im, neg_div, AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_neg, t, t, h]
    abel

theorem halfLength_mirror {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ θ' : ℝ) (y : ℂ) : halfLength c θ' (cj y) = halfLength c θ y := by
  change ‖annulusPosition c (Real.artanh c + (cj y).re / c) _‖ = ‖annulusPosition c (Real.artanh c + y.re / c) _‖
  rw [Complex.conj_re]
  exact annulusPosition_norm_angle_independent hc hc1 _ _ _

/-- **The tubes at mirrored half centres.** -/
theorem centreTube_mirror : ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ}, 0 < c → c < 1 → ∀ {ω θ θ' : Real.Angle}, θ' = ω - θ → ∀ y ∈ side true, ∀ s : ℝ, |s| ≤ ε → centreTube c θ' (cj y) s = planeMirror ω (centreTube c θ y s) := by
  obtain ⟨ε, hε, uniq⟩ := endpoint_relative
  refine ⟨ε, hε, fun {c} hc hc1 {ω θ θ'} h y hy s hs => ?_⟩
  have y0 : 0 ≤ y.re := hy
  have hy' : (cj y) ∈ side true := by change 0 ≤ (cj y).re; rwa [Complex.conj_re]
  have phase (φ : Real.Angle) (z : ℂ) (hz : z ∈ side true) : normalPhase c (markPoint c φ.toReal z) =
      (annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) (markPoint c φ.toReal z)), articleAnnulusCylinderNormal c (StackOuter.cylinderPoint (Real.artanh c) (markPoint c φ.toReal z))) := by
    have hz' : Real.artanh c ≤ (markPoint c φ.toReal z).1 := le_add_of_nonneg_right (div_nonneg hz hc.le)
    rw [cylinderPoint_eq hz', annulusCylinderPosition_coe, articleAnnulusCylinderNormal_coe]
    rfl
  have tube (φ : Real.Angle) (z : ℂ) (hz : z ∈ side true) : centreTube c φ z s = endpoint (normalPhase c (markPoint c φ.toReal z), s * halfLength c φ.toReal z) := by
    have l := zero_lt_one.trans_le (halfLength_one hc hc1 φ.toReal hz)
    have := endpoint_length (normalPhase c (markPoint c φ.toReal z)).1 (normalPhase c (markPoint c φ.toReal z)).2 l (s * halfLength c φ.toReal z)
    rw [mul_div_cancel_right₀ _ l.ne'] at this
    exact this
  rw [tube _ _ hy', tube _ _ hy, halfLength_mirror hc hc1 θ.toReal, phase _ _ hy', phase _ _ hy, cylinderPoint_mark h, position_mirror, normal_mirror]
  refine endpoint_map _ fun z => ?_
  have l1 := halfLength_one hc hc1 θ.toReal hy
  have e1 : halfLength c θ.toReal y = ‖annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) (markPoint c θ.toReal y))‖ := by
    unfold halfLength; rw [phase _ _ hy]
  have n1 : ‖articleAnnulusCylinderNormal c (StackOuter.cylinderPoint (Real.artanh c) (markPoint c θ.toReal y))‖ = 1 := by
    have e := congrArg Prod.snd (phase θ y hy)
    dsimp only at e
    rw [← e]
    have h := annulusNormal_unit (markPoint c θ.toReal y).1 (markPoint c θ.toReal y).2
    rw [real_inner_self_eq_norm_sq] at h
    change ‖annulusNormal _ _‖ = 1
    nlinarith [norm_nonneg (annulusNormal (markPoint c θ.toReal y).1 (markPoint c θ.toReal y).2)]
  refine (uniq _ _ _ (by rw [← e1]; exact l1) n1 ?_).2.1 z
  rw [← e1, abs_mul, abs_of_pos (zero_lt_one.trans_le l1)]
  exact mul_le_mul_of_nonneg_right hs (zero_le_one.trans l1)

/-- **The collar charts at mirrored half centres are mirror images.** -/
theorem CanonicalCollar.mirror : ∃ ε : ℝ, 0 < ε ∧ ∀ {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} {ω : Circ} {ς : Equiv.Perm W}, 0 < realizationCriticalParameter d →
    realizationCriticalParameter d < 1 → 0 < τ → 7 * Real.sqrt τ ≤ ε → DoublingMirror A ω ς → ∀ (h : collarAtlas A τ d r₃) (i : W) {B B' : ℝ → ℝ → ℝ} {gap gap' : ℂ → ℝ} {sign : ℝ} {χ : ℝ → ℝ} {Z Z' : ℂ → E3} {Φ Φ' ξ ξ' : ℂ → ℂ}
      {f f' : Pl → ℝ} {H H' : ℂ → ℝ}, CanonicalCollar h i B gap sign χ Z Φ ξ f H → CanonicalCollar h (ς i) B' gap' sign χ Z' Φ' ξ' f' H' →
      (∀ x : Pl, x.1 ^ 2 + x.2 ^ 2 ≤ (4 * Real.sqrt τ) ^ 2 → uncurry B' (flp x) = uncurry B x) → (∀ x ∈ halfCollar (Real.sqrt τ), gapPlane gap' (flp x) = gapPlane gap x) →
      (∀ s, ∀ x ∈ BridgeScale.halfAnnulus (Real.sqrt τ), h.outerData (ς i) s (flp x) = h.outerData i s x) →
      ∀ y ∈ side true, 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖y‖ → ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) → Z' (cj y) = planeMirror ω (Z y) := by
  obtain ⟨ε, hε, tube⟩ := centreTube_mirror
  refine ⟨ε, hε, ?_⟩
  intro U W _ _ d τ r₃ A ω ς hc hc1 hτ hs hm h i B B' gap gap' sign χ Z Z' Φ Φ' ξ ξ' f f' H H' C C' hB hg ho
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  set ρ := Real.sqrt τ with eρ
  have ang := hm.angle i
  have cs {x : ℂ} (hx : x ∈ side true) : cj x ∈ side true := by change 0 ≤ (cj x).re; rw [Complex.conj_re]; exact hx
  have cn (x : ℂ) : ‖cj x‖ = ‖x‖ := Complex.norm_conj x
  have cc (x : ℂ) : cj (cj x) = x := Complex.conj_conj x
  have T (y : ℂ) (hy : y ∈ side true) (s : ℝ) (h7 : |s| ≤ 7 * ρ) : centreTube (realizationCriticalParameter d) (A.boundaryAngle (ς i)) (cj y) s = planeMirror ω (centreTube (realizationCriticalParameter d) (A.boundaryAngle i) y s) :=
    tube hc hc1 ang y hy s (h7.trans hs)
  -- the vertical graphs
  have F (x : ℂ) (hx : x ∈ side true) (x1 : 5 / 4 * ρ < ‖x‖) (x2 : ‖x‖ < 4 * ρ) : f' (x.re, -x.im) = f (x.re, x.im) := by
    have sq : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have r4 : x.re ^ 2 + x.im ^ 2 ≤ (4 * ρ) ^ 2 := by rw [sq]; exact pow_le_pow_left₀ (norm_nonneg _) x2.le 2
    have r1 : ρ ^ 2 ≤ x.re ^ 2 + x.im ^ 2 := by rw [sq]; exact pow_le_pow_left₀ hρ.le (by linarith) 2
    rcases le_or_gt ‖x‖ (3 * ρ) with q | q
    · have a := C.plateau x hx x1 q
      have b := C'.plateau (cj x) (cs hx) (by rw [cn]; exact x1) (by rw [cn]; exact q)
      rw [Complex.conj_re, Complex.conj_im] at b
      rw [← a, ← b]
      unfold articlePregluingPlateauGraph
      exact congrArg₂ (· + ·) (hB (x.re, x.im) r4) (congrArg (sign * ·) (hg (x.re, x.im) ⟨hx, r1, r4⟩))
    · have sm : SmallHalf (min (ρ / 2) (1 / 10)) 0 ρ := by
        have p : 0 < min (ρ / 2) (1 / 10) := by positivity
        refine ⟨p, by linarith [min_le_left (ρ / 2) (1 / 10 : ℝ)], ?_⟩
        have := min_le_right (ρ / 2) (1 / 10 : ℝ)
        rw [abs_zero]
        nlinarith
      have a := C.inter x hx (by linarith) x2 (fun _ => 0) (min (ρ / 2) (1 / 10)) 0 0
      have b := C'.inter (cj x) (cs hx) (by rw [cn]; linarith) (by rw [cn]; exact x2) (fun _ => 0) (min (ρ / 2) (1 / 10)) 0 0
      rw [Complex.conj_re, Complex.conj_im] at b
      rw [← a, ← b]
      exact interpolant_mirror sm hB hg ho sign (x := (x.re, x.im)) hx r4
  -- the normal heights
  have K (y : ℂ) (hy : y ∈ side true) (y1 : 13 / 20 * (5 / 2 * ρ) < ‖y‖) (y2 : ‖y‖ < 37 / 20 * (5 / 2 * ρ)) : H' (cj y) = H y := by
    obtain ⟨p1, p2, p3, p4⟩ := C.place y hy y1 y2
    obtain ⟨q1, q2, q3, q4⟩ := C'.place (cj y) (cs hy) (by rw [cn]; exact y1) (by rw [cn]; exact y2)
    have low {z w : ℂ} (hz : 13 / 20 * (5 / 2 * ρ) < ‖z‖) (hw : ‖w‖ ≤ 5 / 2 * ρ / 10) : 5 / 4 * ρ < ‖z + w‖ := by
      have := norm_sub_norm_le z (-w)
      rw [norm_neg, sub_neg_eq_add] at this
      linarith
    rcases lt_or_ge ‖y + ξ y‖ (4 * ρ) with a | a
    · refine (C'.unique (cj y) (cs hy) (by rw [cn]; exact y1) (by rw [cn]; exact y2) (cj (y + ξ y)) (cs p1) ?_ (H y) p3 ?_).symm
      · rw [← map_sub, cn, add_sub_cancel_left]; exact p2
      · rw [centreGraph_mirror _ ang (F _ p1 (low y1 p2) a), p4, T y hy _ p3]
    rcases lt_or_ge ‖cj y + ξ' (cj y)‖ (4 * ρ) with b | b
    · set x := cj (cj y + ξ' (cj y)) with ex
      have hx : x ∈ side true := cs q1
      have cx : cj x = cj y + ξ' (cj y) := cc _
      refine C.unique y hy y1 y2 x hx ?_ (H' (cj y)) q3 ?_
      · have : x - y = cj (ξ' (cj y)) := by rw [ex, map_add, cc]; ring
        rw [this, cn]; exact q2
      · refine (planeMirror ω).injective ?_
        have nx : ‖x‖ = ‖cj y + ξ' (cj y)‖ := cn _
        rw [← centreGraph_mirror _ ang (F x hx (by rw [nx]; exact low (by rw [cn]; exact y1) q2) (by rw [nx]; exact b)), cx, q4, T y hy _ q3]
    · rw [C.sheet y hy y1 y2 a, C'.sheet (cj y) (cs hy) (by rw [cn]; exact y1) (by rw [cn]; exact y2) b, halfLength_mirror hc hc1 (Real.Angle.toReal (A.boundaryAngle i)), cylinderPoint_mark ang, hm.sheets]
  -- the positions
  have mid (y : ℂ) (hy : y ∈ side true) (y1 : 3 / 4 * (5 / 2 * ρ) < ‖y‖) (y2 : ‖y‖ < 7 / 4 * (5 / 2 * ρ)) : 13 / 20 * (5 / 2 * ρ) < ‖Φ y‖ ∧ ‖Φ y‖ < 37 / 20 * (5 / 2 * ρ) := by
    have n := C.near y hy
    have t1 := norm_sub_norm_le (Φ y) y
    have t2 := norm_sub_norm_le y (Φ y)
    rw [norm_sub_rev] at t2
    constructor <;> linarith
  have mid' (y : ℂ) (hy : y ∈ side true) (y1 : 3 / 4 * (5 / 2 * ρ) < ‖y‖) (y2 : ‖y‖ < 7 / 4 * (5 / 2 * ρ)) : 13 / 20 * (5 / 2 * ρ) < ‖Φ' y‖ ∧ ‖Φ' y‖ < 37 / 20 * (5 / 2 * ρ) := by
    have n := C'.near y hy
    have t1 := norm_sub_norm_le (Φ' y) y
    have t2 := norm_sub_norm_le y (Φ' y)
    rw [norm_sub_rev] at t2
    constructor <;> linarith
  have P (x : ℂ) (hx : x ∈ side true) (nx : ‖x‖ = 5 / 2 * ρ) : Φ' (cj x) = cj (Φ x) := by
    obtain ⟨m1, m2⟩ := mid x hx (by linarith) (by linarith)
    obtain ⟨m3, m4⟩ := mid' (cj x) (cs hx) (by rw [cn]; linarith) (by rw [cn]; linarith)
    have h1 := C.maps hx
    have h2 := C'.maps (cs hx)
    have a := C.cut x hx nx
    have b := C'.cut (cj x) (cs hx) (by rw [cn]; exact nx)
    rw [centreGraph_mirror _ ang (F x hx (by linarith) (by linarith)), a, ← T _ h1 _ (C.place _ h1 m1 m2).2.2.1] at b
    exact (C'.inj _ (cs h1) _ h2 (by rw [cn]; linarith) (by linarith) _ _ (C.place _ h1 m1 m2).2.2.1 (C'.place _ h2 m3 m4).2.2.1 b).symm
  intro y hy y1 y2
  have y0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hR : 0 < 5 / 2 * ρ := by positivity
  have Q : Φ' (cj y) = cj (Φ y) := by
    have dn : ‖(5 / 2 * ρ) • dir y‖ = 5 / 2 * ρ := by rw [norm_smul, norm_dir y0, mul_one, Real.norm_of_nonneg hR.le]
    have ds : (5 / 2 * ρ) • dir y ∈ side true := by
      change 0 ≤ ((5 / 2 * ρ) • ‖y‖⁻¹ • y).re
      rw [Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
      exact mul_nonneg hR.le (mul_nonneg (by positivity) hy)
    have sr (t : ℝ) (z : ℂ) : cj (t • z) = t • cj z := by rw [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.real_smul]
    have dc : (5 / 2 * ρ) • dir (cj y) = cj ((5 / 2 * ρ) • dir y) := by
      rw [sr, dir, dir, sr, cn]
    rw [C'.radial _ ((map_ne_zero _).mpr y0), C.radial y y0, dc, P _ ds dn, cn, map_add, sr (χ _), map_sub]
  obtain ⟨m1, m2⟩ := mid y hy y1 y2
  have h1 := C.maps hy
  rw [C'.chart _ (cs hy), C.chart y hy, Q, K _ h1 m1 m2, T _ h1 _ (C.place _ h1 m1 m2).2.2.1]


end Steklov.Realization.Nonlinear
