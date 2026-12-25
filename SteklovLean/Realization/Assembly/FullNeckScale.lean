module

public import SteklovLean.Realization.Nonlinear.CollarMembership
public import SteklovLean.Realization.Nonlinear.NeckScale

@[expose] public section

/-! **The scale of a full bridge in the chart of the neck**, the analogue of `half_neck_ratio` for the full centres. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_8c17abff_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- The conditions of `fullBridgeScale` in the coordinates of the model of the bridge. -/
structure FullScale (D : FullBridge) (ρ : ℝ) (s : ExteriorAmbient → ℝ) : Prop where
  regular : ∀ X ∈ D.patch ρ, surfaceRegularAt ∞ (D.patch ρ) s X
  core : ∀ q ∈ fullDomain D.χ D.a D.k D.b D.c ρ, s (fullPoint D.χ D.a D.k D.b D.c D.B q) = D.a * Real.cosh q.1
  collar : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∀ x ∈ tailAnnulus D.a ρ, s (flatGraph (D.f e) x) = tailScale D.χ D.a D.k D.b D.c ρ e x
  compare : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∀ x ∈ tailAnnulus D.a ρ, flatRadius x / 2 ≤ s (flatGraph (D.f e) x) ∧ s (flatGraph (D.f e) x) ≤ 2 * flatRadius x

theorem flatGraph_chord (h : Pl → ℝ) (x y : Pl) : dist x y ≤ ‖flatGraph h x - flatGraph h y‖ := by
  have c (z : ExteriorAmbient) (i : Fin 3) : |z i| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z i
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · simpa [flatGraph, articlePregluingVerticalGraphPoint, Real.dist_eq] using c (flatGraph h x - flatGraph h y) 0
  · simpa [flatGraph, articlePregluingVerticalGraphPoint, Real.dist_eq] using c (flatGraph h x - flatGraph h y) 1

/-- Beyond the core the full neck is the graph of the collar. -/
theorem fullPiece_tail {D : FullBridge} {ρ S : ℝ} (hp : 0 < D.a) (ha : D.a * 16 ≤ ρ) (ψ : ℝ → ℝ) {x : Pl} (q : S - 1 < |x.1|)
    (ring : ρ / 2 ≤ ‖ringC D.a (x + endShift false D.χ ψ S D.a D.k D.b D.c x)‖ ∧ ‖ringC D.a (x + endShift false D.χ ψ S D.a D.k D.b D.c x)‖ ≤ 3 * ρ) :
    ∃ p ∈ tailAnnulus D.a ρ, ρ / 2 ≤ flatRadius p ∧ flatRadius p ≤ 3 * ρ ∧
      neckPiece false D.χ ψ S D.a D.k D.b D.c (Function.uncurry D.B) (fun sign z => D.f sign (z.re, z.im)) x = flatGraph (D.f (SignType.sign x.1)) p := by
  obtain ⟨r1, r2⟩ := ring
  unfold neckPiece
  rw [ite_eq_right (not_le.mpr q)]
  set z := ringC D.a (x + endShift false D.χ ψ S D.a D.k D.b D.c x) with hz
  have fr : flatRadius (z.re, z.im) = ‖z‖ := flatRadius_complex z
  have c1' : Real.cosh 1 ≤ 3 := by
    rw [Real.cosh_eq]
    have h₁ := Real.exp_one_lt_d9
    have h₂ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have ρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) ha
  refine ⟨(z.re, z.im), ⟨by rw [fr]; nlinarith, by rw [fr]; linarith⟩, by rw [fr]; exact r1, by rw [fr]; exact r2, ?_⟩
  refine (graphPoint_ext ?_ ?_ ?_).symm <;> simp [BridgeCurvature.vec, hz, ringSurface]

/-- **The ratio of the two scales on a full neck.** -/
theorem full_neck_ratio {L : ℝ} (hL : 0 ≤ L) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ {D : FullBridge} {ρ S : ℝ} {s : ExteriorAmbient → ℝ} (ψ : ℝ → ℝ), D.valid ρ → FullScale D ρ s → 0 < ρ → 4 ≤ S → D.a * Real.cosh S = 5 / 2 * ρ → D.a * 16 ≤ ρ →
    let X := neckPiece false D.χ ψ S D.a D.k D.b D.c (Function.uncurry D.B) (fun sign z => D.f sign (z.re, z.im))
    (∀ x ∈ neckInterior false S, S - 1 < |x.1| → ρ / 2 ≤ ‖ringC D.a (x + endShift false D.χ ψ S D.a D.k D.b D.c x)‖ ∧ ‖ringC D.a (x + endShift false D.χ ψ S D.a D.k D.b D.c x)‖ ≤ 3 * ρ) →
    (∀ x ∈ neckInterior false S, ContinuousAt X x ∧ X x ∈ D.patch ρ) →
    (∀ x ∈ neckInterior false S, ∀ y ∈ neckInterior false S, dist x y ≤ 1 / 64 → ‖X x - X y‖ ≤ L * (D.a * Real.cosh x.1) * dist x y) →
    (∀ x ∈ neckInterior false S, 0 < s (X x) ∧ D.a * Real.cosh x.1 ≤ 10 * s (X x) ∧ s (X x) ≤ 10 * (D.a * Real.cosh x.1)) ∧
    ∀ x ∈ neckInterior false S, ∀ y ∈ neckInterior false S, dist x y ≤ 1 / 64 → |D.a * Real.cosh x.1 / s (X x) - D.a * Real.cosh y.1 / s (X y)| ≤ Λ * dist x y := by
  obtain ⟨Lt, hLt, tl⟩ := tailScale_lipschitz
  refine ⟨(5 / 2 * (Lt * (L * (5 / 2))) + 6 * (5 / 2)) * 16, by positivity, ?_⟩
  intro D ρ S s ψ hv hs hρ hS hcut a16 X ring fac lipX
  have hv' := hv
  obtain ⟨⟨c1, c2, c3, c4, c5⟩, ⟨d1, d2, d3, d4⟩, _⟩ := hv'
  have up (x : Pl) (hx : x ∈ neckInterior false S) : D.a * Real.cosh x.1 ≤ 5 / 2 * ρ := by
    rw [← hcut]
    exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith : 0 < S)]; exact hx.1.le)) d1.le
  have core (x : Pl) (hx : x ∈ neckInterior false S) (q : |x.1| ≤ S - 1) : s (X x) = D.a * Real.cosh x.1 := by
    have m : ((x.1, (x.2 : Real.Angle)) : ℝ × Real.Angle) ∈ fullDomain D.χ D.a D.k D.b D.c ρ := by
      change fullRadius D.χ D.a D.k D.b D.c (x.1, (x.2 : Real.Angle)) ≤ ρ
      rw [fullRadius_coe]
      have dev := (abs_le.mp (full_deviation c1 c2 c3 c4 c5 d1 d2 d3 x.1 x.2)).2
      have := mul_le_mul_of_nonneg_left (cosh_before_cut hS q) d1.le
      nlinarith
    have e : X x = fullPoint D.χ D.a D.k D.b D.c D.B (x.1, (x.2 : Real.Angle)) := by
      change (if |x.1| ≤ S - 1 then _ else _) = _
      rw [ite_eq_left q]
      exact (congrFun D.core_eq x).symm
    rw [e]
    exact hs.core _ m
  have sgn (x : Pl) (q : S - 1 < |x.1|) : ((SignType.sign x.1 : SignType) : ℝ) = 1 ∨ ((SignType.sign x.1 : SignType) : ℝ) = -1 := by
    have x0 : x.1 ≠ 0 := fun h => by rw [h, abs_zero] at q; linarith
    rcases lt_or_gt_of_ne x0 with h | h
    · right; simp [sign_neg h]
    · left; simp [sign_pos h]
  have tail (x : Pl) (hx : x ∈ neckInterior false S) (q : S - 1 < |x.1|) := fullPiece_tail (D := D) d1 a16 ψ q (ring x hx q)
  have size (x : Pl) (hx : x ∈ neckInterior false S) (q : S - 1 < |x.1|) : ρ / 4 ≤ s (X x) ∧ s (X x) ≤ 6 * ρ := by
    obtain ⟨p, hp, p1, p2, e⟩ := tail x hx q
    have b := hs.compare _ (sgn x q) p hp
    change X x = _ at e
    rw [← e] at b
    constructor <;> linarith [b.1, b.2]
  have low (x : Pl) (q : S - 1 < |x.1|) : 5 / 6 * ρ ≤ D.a * Real.cosh x.1 := by
    have h1 : Real.cosh S ≤ 3 * Real.cosh x.1 := by
      have a1 : Real.cosh S ≤ Real.exp S / 2 + 1 / 2 := by
        rw [Real.cosh_eq]
        have : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      have a2 : Real.exp S = Real.exp (S - 1) * Real.exp 1 := by rw [← Real.exp_add]; congr 1; ring
      have a3 : Real.exp (S - 1) ≤ Real.exp |x.1| := Real.exp_le_exp.mpr q.le
      have a4 : Real.exp |x.1| / 2 ≤ Real.cosh x.1 := by rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|x.1|)]
      have a5 := Real.exp_one_lt_d9
      have a6 : 4 ≤ Real.exp (S - 1) := by have := Real.add_one_le_exp (S - 1); linarith
      nlinarith [Real.exp_pos 1]
    have := mul_le_mul_of_nonneg_left h1 d1.le
    linarith
  have pos (x : Pl) (hx : x ∈ neckInterior false S) : 0 < s (X x) := by
    rcases le_or_gt |x.1| (S - 1) with q | q
    · rw [core x hx q]; exact mul_pos d1 (Real.cosh_pos _)
    · linarith [(size x hx q).1]
  refine ⟨fun x hx => ⟨pos x hx, ?_⟩, ?_⟩
  · rcases le_or_gt |x.1| (S - 1) with q | q
    · rw [core x hx q]
      have := mul_pos d1 (Real.cosh_pos x.1)
      constructor <;> linarith
    · obtain ⟨b1, b2⟩ := size x hx q
      constructor <;> linarith [up x hx, low x q]
  · refine glue_tail (g := fun x => D.a * Real.cosh x.1 / s (X x)) (neckInterior_open false S).2 (c := S - 1) (κ := 1 / 64) (by linarith) (by norm_num) (by positivity) ?_ ?_ ?_
    · intro x hx
      obtain ⟨G, G1, G2⟩ := hs.regular _ (fac x hx).2
      have c : ContinuousWithinAt (fun x => s (X x)) (neckInterior false S) x := by
        have h1 : ContinuousWithinAt s (D.patch ρ) (X x) := (G1.continuousAt.continuousWithinAt).congr_of_eventuallyEq G2 (G2.eq_of_nhdsWithin (fac x hx).2)
        exact h1.comp (fac x hx).1.continuousWithinAt fun y hy => (fac y hy).2
      exact ContinuousWithinAt.div (by fun_prop) c (pos x hx).ne'
    · intro x hx q
      change D.a * Real.cosh x.1 / s (X x) = 1
      rw [core x hx q, div_self (mul_pos d1 (Real.cosh_pos _)).ne']
    · intro x hx y hy q1 q2 sg d
      change |D.a * Real.cosh x.1 / s (X x) - D.a * Real.cosh y.1 / s (X y)| ≤ _
      obtain ⟨p, hp, p1, p2, e⟩ := tail x hx q1
      obtain ⟨p', hp', p1', p2', e'⟩ := tail y hy q2
      change X x = _ at e
      change X y = _ at e'
      rw [← sg] at e'
      have ch := flatGraph_chord (D.f (SignType.sign x.1)) p p'
      have sd := lipX x hx y hy d
      rw [e, e'] at sd
      have d0 : 0 ≤ dist x y := dist_nonneg
      have dp : dist p p' ≤ L * (5 / 2 * ρ) * dist x y := by
        exact ch.trans (sd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (up x hx) hL) d0))
      have ds : |s (X x) - s (X y)| ≤ Lt * (L * (5 / 2)) * ρ * dist x y := by
        rw [e, e', hs.collar _ (sgn x q1) _ hp, hs.collar _ (sgn x q1) _ hp']
        refine (tl c1 c2 c3 c4 c5 d1 d2 d3 d4 (by rcases sgn x q1 with h | h <;> rw [h] <;> norm_num) p hp p' hp').trans ?_
        rw [← dist_eq_norm]
        exact (mul_le_mul_of_nonneg_left dp hLt.le).trans_eq (by ring)
      have dr : |D.a * Real.cosh x.1 - D.a * Real.cosh y.1| ≤ 5 / 2 * ρ * dist x y := by
        have cv : Convex ℝ (Icc (-S) S) := convex_Icc _ _
        have := cv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => D.a * Real.cosh t) (f' := fun t => D.a * Real.sinh t) (C := 5 / 2 * ρ) (fun t _ => ((Real.hasDerivAt_cosh t).const_mul D.a).hasDerivWithinAt)
          (fun t ht => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos d1, ← hcut]
            refine mul_le_mul_of_nonneg_left ?_ d1.le
            have : Real.cosh t ≤ Real.cosh S := Real.cosh_le_cosh.mpr (by rw [abs_of_pos (by linarith : 0 < S)]; exact abs_le.mpr ht)
            exact (abs_le.mpr ⟨by have := Real.sinh_lt_cosh (-t); rw [Real.sinh_neg, Real.cosh_neg] at this; linarith, (Real.sinh_lt_cosh t).le⟩).trans this) (abs_le.mp hy.1.le) (abs_le.mp hx.1.le)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
        refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← Real.dist_eq]; exact le_max_left _ _
      obtain ⟨b1, b2⟩ := size x hx q1
      obtain ⟨b1', b2'⟩ := size y hy q2
      have P := pos x hx
      have P' := pos y hy
      have ux := up x hx
      have rx : 0 < D.a * Real.cosh x.1 := mul_pos d1 (Real.cosh_pos _)
      generalize D.a * Real.cosh x.1 = r at *
      generalize D.a * Real.cosh y.1 = r' at *
      generalize s (X x) = u at *
      generalize s (X y) = u' at *
      have id : r / u - r' / u' = (u * (r - r') - r * (u - u')) / (u * u') := by field_simp; ring
      have num : |u * (r - r') - r * (u - u')| ≤ (5 / 2 * (Lt * (L * (5 / 2))) + 6 * (5 / 2)) * ρ ^ 2 * dist x y := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos P, abs_of_pos rx]
        have k1 := mul_le_mul b2 dr (abs_nonneg _) (by positivity)
        have k2 := mul_le_mul ux ds (abs_nonneg _) (by positivity)
        refine (add_le_add k1 k2).trans_eq (by ring)
      have denl : ρ ^ 2 / 16 ≤ u * u' := by nlinarith
      rw [id, abs_div, abs_of_pos (mul_pos P P'), div_le_iff₀ (mul_pos P P')]
      refine num.trans ?_
      have T0 : 0 ≤ (5 / 2 * (Lt * (L * (5 / 2))) + 6 * (5 / 2)) * 16 * dist x y := by positivity
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left denl T0)

/-- The conditions depend only on the values of the scale on the patch. -/
theorem FullScale.congr {D : FullBridge} {ρ : ℝ} {s s' : ExteriorAmbient → ℝ} (h : FullScale D ρ s) (hv : D.valid ρ) (ht : D.tailed ρ) (e : ∀ X ∈ D.patch ρ, s' X = s X) : FullScale D ρ s' := by
  have mem (e : ℝ) (he : e = 1 ∨ e = -1) (x : Pl) (hx : x ∈ tailAnnulus D.a ρ) : flatGraph (D.f e) x ∈ D.patch ρ :=
    (full_collar_graph hv ht (by rcases he with rfl | rfl <;> norm_num)).2.1 x hx
  refine ⟨fun X hX => ?_, fun q hq => (e _ (.inl (.inl ⟨⟨q, hq⟩, rfl⟩))).trans (h.core q hq), fun k hk x hx => (e _ (mem k hk x hx)).trans (h.collar k hk x hx), fun k hk x hx => ?_⟩
  · obtain ⟨G, G1, G2⟩ := h.regular X hX
    refine ⟨G, G1, ?_⟩
    filter_upwards [G2, self_mem_nhdsWithin] with Y h1 h2
    rw [e Y h2]; exact h1
  · rw [e _ (mem k hk x hx)]; exact h.compare k hk x hx

/-- The scale of a full bridge of a doubling, in the coordinates of the model. -/
theorem fullScale_of_placed {u τ d : ℝ} {U V : Type} [Fintype U] [Fintype V] {A : FiniteDoublingData u U V} {h : fullGraphs A τ d} {hu : 0 < u} {hu1 : u < 1} {i : U} {B gap : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} {P : Set ExteriorAmbient}
    {s : ExteriorAmbient → ℝ} (hs : fullBridgeScale h hu hu1 i B gap χ P s) (hv : (fullModel h hu hu1 i B gap χ).valid (Real.sqrt τ)) (hP : fullPlace hu hu1 (A.fullPole i).val '' (fullModel h hu hu1 i B gap χ).patch (Real.sqrt τ) = P) :
    FullScale (fullModel h hu hu1 i B gap χ) (Real.sqrt τ) (s ∘ fullPlace hu hu1 (A.fullPole i).val) := by
  have mem (e : ℝ) (he : e = 1 ∨ e = -1) (x : Pl) (hx : x ∈ tailAnnulus (fullModel h hu hu1 i B gap χ).a (Real.sqrt τ)) : flatGraph ((fullModel h hu hu1 i B gap χ).f e) x ∈ (fullModel h hu hu1 i B gap χ).patch (Real.sqrt τ) :=
    (full_collar_graph hv (full_model_tailed h hu hu1 i B gap χ hv) (by rcases he with rfl | rfl <;> norm_num)).2.1 x hx
  refine ⟨fun X hX => ?_, fun q hq => (hs.2.2.1 q hq).2, fun e he x hx => fullBridgeScale_collar hs hv he hx, fun e he x hx => ?_⟩
  · obtain ⟨G, G1, G2⟩ := (hs.1 _ (hP ▸ mem_image_of_mem _ hX)).1
    have sm : ContDiff ℝ ∞ (fullPlace hu hu1 (A.fullPole i).val) := contDiff_const.add (fullFrame hu hu1 _ _).toContinuousLinearEquiv.contDiff
    refine ⟨G ∘ fullPlace hu hu1 (A.fullPole i).val, G1.comp X sm.contDiffAt, ?_⟩
    have t : Tendsto (fullPlace hu hu1 (A.fullPole i).val) (𝓝[(fullModel h hu hu1 i B gap χ).patch (Real.sqrt τ)] X) (𝓝[P] (fullPlace hu hu1 (A.fullPole i).val X)) :=
      tendsto_nhdsWithin_iff.mpr ⟨sm.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with Y hY using hP ▸ mem_image_of_mem _ hY⟩
    exact t.eventually G2
  · obtain ⟨-, -, b1, b2⟩ := hs.1 _ (hP ▸ mem_image_of_mem _ (mem e he x hx))
    have r : fullHorizontalRadius (A.fullPole i).val (fullPlace hu hu1 (A.fullPole i).val (flatGraph ((fullModel h hu hu1 i B gap χ).f e) x)) = flatRadius x := full_centreRadius A hu hu1 i _ x
    rw [r] at b1 b2
    exact ⟨b1, b2⟩


end Steklov.Realization.Nonlinear
