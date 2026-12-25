module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Analytic.AnnulusSheetOperator

@[expose] public section

/-! **Graphs over the critical catenoid through order four**, for lem:nonlinear on the sheets. These are `sheet_displacement`, `annulus_bounds`, `patch_geometry` and the lemmas they rest on, which are stated there through order three, with the same proofs. The quadratic estimate needs the increments of the third derivatives of the chart. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
set_option backward.isDefEq.respectTransparency false

theorem comp_jet_four {X G H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : G → H} {f : X → G} {x : X} (hg : ContDiffAt ℝ 4 g (f x)) (hf : ContDiffAt ℝ 4 f x) {A B : ℝ} (hB : 1 ≤ B)
    (gb : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ A) (fb : ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ContDiffAt ℝ 4 (g ∘ f) x ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ 24 * A * B ^ 4 := by
  refine ⟨hg.comp x hf, fun j hj => ?_⟩
  have A0 : 0 ≤ A := (norm_nonneg _).trans (gb 0 (by norm_num))
  obtain ⟨V, hV, cV⟩ := hg.contDiffOn (m := 4) le_rfl (by simp)
  obtain ⟨V', hV', oV', mV'⟩ := _root_.mem_nhds_iff.mp (by simpa using hV : V ∈ 𝓝 (f x))
  obtain ⟨U, hU, cU⟩ := hf.contDiffOn (m := 4) le_rfl (by simp)
  have hU' : U ∩ f ⁻¹' V' ∈ 𝓝 x := inter_mem (by simpa using hU) (hf.continuousAt (oV'.mem_nhds mV'))
  obtain ⟨U', hU', oU', mU'⟩ := _root_.mem_nhds_iff.mp hU'
  have j3 : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
  have h := norm_iteratedFDerivWithin_comp_le (n := j) (N := 4) (cV.mono hV') (cU.mono fun y hy => (hU' hy).1) j3 oV'.uniqueDiffOn oU'.uniqueDiffOn
    (fun y hy => (hU' hy).2) mU' (C := A) (D := B)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i oV' mV']; exact gb i (hi.trans hj))
    (fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i oU' mU']; exact (fb i h1 (hi.trans hj)).trans (le_self_pow₀ hB (by omega)))
  rw [iteratedFDerivWithin_of_isOpen j oU' mU'] at h
  refine h.trans ?_
  have f6 : (j.factorial : ℝ) ≤ 24 := by exact_mod_cast (Nat.factorial_le hj).trans (by decide)
  exact mul_le_mul (mul_le_mul_of_nonneg_right f6 A0) (pow_le_pow_right₀ hB hj) (by positivity) (by positivity)

theorem vanishing_comp_at_four {X G H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : G × ℝ → H} {W : Set (G × ℝ)} (hW : IsOpen W) (hP : ContDiffOn ℝ ∞ P W) (h0 : ∀ q, P (q, 0) = 0) {K : Set G} (hK : IsCompact K)
    (hKW : ∀ q ∈ K, (q, (0 : ℝ)) ∈ W) {B : ℝ} (hB : 1 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ (q : X → G) (h : X → ℝ) (x : X) (κ : ℝ), 0 < κ → κ ≤ η → q x ∈ K → ContDiffAt ℝ 4 q x → ContDiffAt ℝ 4 h x →
      (∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j q x‖ ≤ B) → (∀ j ≤ 4, ‖iteratedFDeriv ℝ j h x‖ ≤ κ) →
      (q x, h x) ∈ W ∧ ContDiffAt ℝ 4 (fun y => P (q y, h y)) x ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun y => P (q y, h y)) x‖ ≤ C * κ := by
  obtain ⟨V, I, hV, hI, KV, I0, VI⟩ := generalized_tube_lemma hK (isCompact_singleton (x := (0 : ℝ))) hW (by
    rintro ⟨q, s⟩ ⟨hq, hs⟩
    obtain rfl : s = 0 := hs
    exact hKW q hq)
  obtain ⟨ρ', hρ', bI⟩ := Metric.isOpen_iff.mp hI 0 (I0 rfl)
  let ρ := ρ' / 2
  have r0 : 0 < ρ := by positivity
  let L : ℝ × (G × ℝ) → G × ℝ := fun z => (z.2.1, ρ * (z.1 * z.2.2))
  have cL : ContDiff ℝ ∞ L := by fun_prop
  have inW (q) (hq : q ∈ K) (s : ℝ) (hs : |s| ≤ ρ) : (q, s) ∈ W :=
    VI ⟨KV hq, bI (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; simp only [ρ] at hs; linarith)⟩
  obtain ⟨C, hC, main⟩ := vanishing_family (Ψ := P ∘ L) (hW.preimage cL.continuous) (hP.comp cL.contDiffOn fun _ h => h) (fun z => by simp [L, h0])
    (hK.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) (by
      rintro ⟨t, q, s⟩ ⟨ht, hq, hs⟩
      refine inW q hq _ ?_
      have h1 : |t * s| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) (abs_le.mpr hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [abs_mul, abs_of_pos r0]
      exact mul_le_of_le_one_right r0.le h1) 4
  refine ⟨ρ, 24 * (C * ρ⁻¹) * B ^ 4, r0, by positivity, ?_⟩
  intro q h x κ hκ hκη hq cq ch bq bh
  have hx : |h x| ≤ κ := by simpa using bh 0 (by norm_num)
  have m1 : κ / ρ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one r0).mpr hκη⟩
  have m2 : κ⁻¹ • h x ∈ Icc (-1 : ℝ) 1 := by
    refine abs_le.mp ?_
    rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hκ), inv_mul_le_iff₀ hκ, mul_one]; exact hx
  let f : X → G × ℝ := fun y => (q y, κ⁻¹ • h y)
  have cf : ContDiffAt ℝ 4 f x := cq.prodMk (ch.const_smul _)
  obtain ⟨s1, s2⟩ := main (κ / ρ) m1 (f x) ⟨hq, m2⟩
  have eq : (fun z : G × ℝ => (P ∘ L) (κ / ρ, z)) ∘ f = fun y => P (q y, h y) := by
    funext y
    simp only [Function.comp, L, f, smul_eq_mul]
    congr 2
    field_simp
  obtain ⟨c1, c2⟩ := comp_jet_four (g := fun z : G × ℝ => (P ∘ L) (κ / ρ, z)) (f := f) (x := x) (s1.of_le (by simp)) cf hB s2 (fun j h1 hj => by
    have cj : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    have e : iteratedFDeriv ℝ j f x = _ := iteratedFDeriv_prodMk (cq.of_le cj) ((ch.const_smul κ⁻¹).of_le cj) le_rfl
    rw [e, ContinuousMultilinearMap.opNorm_prod]
    refine max_le (bq j h1 hj) ?_
    have e' : iteratedFDeriv ℝ j (fun y => κ⁻¹ • h y) x = _ := iteratedFDeriv_const_smul_apply (a := κ⁻¹) (ch.of_le cj)
    rw [e', norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hκ]
    exact (bh j hj).trans (le_mul_of_one_le_right hκ.le hB))
  rw [eq] at c1 c2
  exact ⟨inW _ hq _ (hx.trans hκη), c1, fun j hj => (c2 j hj).trans (le_of_eq (by field_simp))⟩

theorem displacement_near_four {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : ℝ} (hB : 1 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ (q : X → ExteriorAmbient × ExteriorAmbient) (h : X → ℝ) (x : X) (κ : ℝ), 0 < κ → κ ≤ η → ‖(q x).2‖ = 1 → 1 ≤ ‖(q x).1‖ →
      ‖(q x).1‖ ≤ 5 → ContDiffAt ℝ 4 q x → ContDiffAt ℝ 4 h x → (∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j q x‖ ≤ B) → (∀ j ≤ 4, ‖iteratedFDeriv ℝ j h x‖ ≤ κ) →
      let F := fun y => (endpoint (q y, h y) - (q y).1, articleAuxiliaryRadialOmegaAmbient (endpoint (q y, h y)) - articleAuxiliaryRadialOmegaAmbient (q y).1)
      ContDiffAt ℝ 4 F x ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j F x‖ ≤ C * κ := by
  classical
  obtain ⟨η₀, hη₀, V, hV, hSV, β, hβ, β0, -, hβe⟩ := compact_flow
  let O := articleAuxiliaryRadialOmegaAmbient
  let W₀ : Set ((ExteriorAmbient × ExteriorAmbient) × ℝ) := V ×ˢ ball 0 η₀
  have oW₀ : IsOpen W₀ := hV.prod isOpen_ball
  have cβ : ContDiffOn ℝ ∞ (fun z => (β z).1) W₀ := contDiff_fst.comp_contDiffOn hβ
  let W := (W₀ ∩ (fun z => (β z).1) ⁻¹' {0}ᶜ) ∩ (fun z => z.1.1) ⁻¹' {0}ᶜ
  have oW : IsOpen W := (cβ.continuousOn.isOpen_inter_preimage oW₀ isOpen_compl_singleton).inter
    (isOpen_compl_singleton.preimage (continuous_fst.comp continuous_fst))
  let P : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ℝ := fun z => if z.1 ∈ V then ((β z).1 - z.1.1, O (β z).1 - O z.1.1) else 0
  have cO (X : ExteriorAmbient) (hX : X ≠ 0) : ContDiffAt ℝ ∞ O X := articleAuxiliaryRadialOmegaAmbient_contDiffAt X hX
  have sP : ContDiffOn ℝ ∞ P W := by
    have c1 : ContDiffOn ℝ ∞ (fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => z.1.1) W := (contDiff_fst.comp contDiff_fst).contDiffOn
    have c2 : ContDiffOn ℝ ∞ (fun z => (β z).1) W := cβ.mono fun z hz => hz.1.1
    have c3 : ContDiffOn ℝ ∞ (fun z => O (β z).1) W := fun z hz =>
      ContDiffAt.comp_contDiffWithinAt (g := O) (f := fun z => (β z).1) z (cO _ hz.1.2) (c2 z hz)
    have c4 : ContDiffOn ℝ ∞ (fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => O z.1.1) W := fun z hz =>
      ContDiffAt.comp_contDiffWithinAt (g := O) (f := fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => z.1.1) z (cO _ hz.2) (c1 z hz)
    exact ((c2.sub c1).prodMk (c3.sub c4)).congr fun z hz => if_pos hz.1.1.1
  let K : Set (ExteriorAmbient × ExteriorAmbient) := (closedBall 0 5 ∩ (ball 0 (1 / 2))ᶜ) ×ˢ closedBall 0 5
  have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl).prod (isCompact_closedBall _ _)
  have KV : K ⊆ V := hSV
  have nz (z) (hz : z ∈ K) : z.1 ≠ 0 := fun e => hz.1.2 (by rw [e]; exact mem_ball_self (by norm_num))
  obtain ⟨η₁, C, hη₁, hC, main⟩ := vanishing_comp_at_four (X := X) oW sP (fun q => by
      by_cases hq : q ∈ V
      · simp only [P, hq, ite_true, β0 q hq, sub_self]; rfl
      · simp only [P, hq, ite_false]) hK (fun q hq => ⟨⟨⟨KV hq, mem_ball_self hη₀⟩, by
        change (β (q, 0)).1 ≠ 0
        rw [β0 q (KV hq)]; exact nz q hq⟩, nz q hq⟩) hB
  refine ⟨min η₁ (η₀ / 4), C, by positivity, hC, ?_⟩
  intro q h x κ hκ hκη n1 p1 p5 cq ch bq bh F
  obtain ⟨k1, k2⟩ := le_min_iff.mp hκη
  have qK : q x ∈ K := ⟨⟨mem_closedBall_zero_iff.mpr p5, fun hh => by linarith [mem_ball_zero_iff.mp hh]⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩
  obtain ⟨-, m1, m2⟩ := main q h x κ hκ k1 qK cq ch bq bh
  have hx : |h x| < η₀ / 2 := by
    have : |h x| ≤ κ := by simpa using bh 0 (by norm_num)
    linarith
  have ev : F =ᶠ[𝓝 x] fun y => P (q y, h y) := by
    filter_upwards [cq.continuousAt.preimage_mem_nhds (hV.mem_nhds (KV qK)), ch.continuousAt.abs.eventually (gt_mem_nhds hx)] with y y1 y2
    have e := (hβe (q y) y1 (h y) y2).1
    have y1' : q y ∈ V := y1
    simp only [F, P, y1', ite_true, e, O]
  exact ⟨m1.congr_of_eventuallyEq ev, fun j hj => by rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]; exact m2 j hj⟩

theorem displacement_far_four {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : ℝ} (hB : 1 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ (q : X → ExteriorAmbient × ExteriorAmbient) (h : X → ℝ) (x : X) (κ : ℝ), 0 < κ → κ ≤ η → (∀ y, ‖(q y).2‖ = 1) → 4 < ‖(q x).1‖ →
      ContDiffAt ℝ 4 q x → ContDiffAt ℝ 4 h x → (∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j (fun y => (q y).2) x‖ ≤ B) → (∀ j ≤ 4, ‖iteratedFDeriv ℝ j h x‖ ≤ κ) →
      let F := fun y => (endpoint (q y, h y) - (q y).1, articleAuxiliaryRadialOmegaAmbient (endpoint (q y, h y)) - articleAuxiliaryRadialOmegaAmbient (q y).1)
      ContDiffAt ℝ 4 F x ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j F x‖ ≤ C * κ := by
  let P : ExteriorAmbient × ℝ → ExteriorAmbient × ℝ := fun z => (z.2 • z.1, 0)
  have sP : ContDiff ℝ ∞ P := (contDiff_snd.smul contDiff_fst).prodMk contDiff_const
  obtain ⟨η, C, hη, hC, main⟩ := vanishing_comp_at_four (X := X) isOpen_univ sP.contDiffOn (fun q => by simp [P]) (isCompact_closedBall (0 : ExteriorAmbient) 1) (fun _ _ => mem_univ _) hB
  refine ⟨min η (1 / 4), C, by positivity, hC, ?_⟩
  intro q h x κ hκ hκη n1 p4 cq ch bq bh F
  obtain ⟨k1, k2⟩ := le_min_iff.mp hκη
  obtain ⟨-, m1, m2⟩ := main (fun y => (q y).2) h x κ hκ k1 (mem_closedBall_zero_iff.mpr (n1 x).le) (contDiffAt_snd.comp x cq) ch bq bh
  have hx : |h x| < 1 / 2 := by
    have : |h x| ≤ κ := by simpa using bh 0 (by norm_num)
    linarith
  have ev : F =ᶠ[𝓝 x] fun y => P ((q y).2, h y) := by
    filter_upwards [cq.continuousAt.fst.norm.eventually (lt_mem_nhds p4), ch.continuousAt.abs.eventually (gt_mem_nhds hx)] with y y1 y2
    have e : endpoint (q y, h y) = (q y).1 + h y • (q y).2 := endpoint_flat (p := (q y).1) (N := (q y).2) y1.le (n1 y) y2.le
    have l : 3 ≤ ‖(q y).1 + h y • (q y).2‖ := by
      have h1 : ‖h y • (q y).2‖ < 1 / 2 := by rw [norm_smul, n1, mul_one]; exact y2
      have h2 := norm_sub_le ((q y).1 + h y • (q y).2) (h y • (q y).2)
      rw [add_sub_cancel_right] at h2
      linarith
    simp only [F, P, e, add_sub_cancel_left, omega_eq_one l, omega_eq_one (by linarith : (3 : ℝ) ≤ ‖(q y).1‖), sub_self]
  exact ⟨m1.congr_of_eventuallyEq ev, fun j hj => by rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]; exact m2 j hj⟩

theorem sheet_displacement_four {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : ℝ} (hB : 1 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ (q : X → ExteriorAmbient × ExteriorAmbient) (h : X → ℝ) (x : X) (κ : ℝ), 0 < κ → κ ≤ η → (∀ y, ‖(q y).2‖ = 1) → 1 ≤ ‖(q x).1‖ →
      ContDiffAt ℝ 4 q x → ContDiffAt ℝ 4 h x → (∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j (fun y => (q y).2) x‖ ≤ B) →
      (‖(q x).1‖ ≤ 5 → ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j (fun y => (q y).1) x‖ ≤ B) → (∀ j ≤ 4, ‖iteratedFDeriv ℝ j h x‖ ≤ κ) →
      let F := fun y => (endpoint (q y, h y) - (q y).1, articleAuxiliaryRadialOmegaAmbient (endpoint (q y, h y)) - articleAuxiliaryRadialOmegaAmbient (q y).1)
      ContDiffAt ℝ 4 F x ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j F x‖ ≤ C * κ := by
  obtain ⟨η₁, C₁, h1, c1, near⟩ := displacement_near_four (X := X) hB
  obtain ⟨η₂, C₂, h2, c2, far⟩ := displacement_far_four (X := X) hB
  refine ⟨min η₁ η₂, max C₁ C₂, lt_min h1 h2, c1.trans (le_max_left _ _), ?_⟩
  intro q h x κ hκ hκη n1 p1 cq ch bn bp bh F
  obtain ⟨k1, k2⟩ := le_min_iff.mp hκη
  rcases le_or_gt ‖(q x).1‖ 5 with p5 | p5
  · obtain ⟨a1, a2⟩ := near q h x κ hκ k1 (n1 x) p1 p5 cq ch (fun j j1 j3 => by
      have cj : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast j3
      have e : iteratedFDeriv ℝ j (fun y => ((q y).1, (q y).2)) x = _ :=
        iteratedFDeriv_prodMk ((contDiffAt_fst.comp x cq).of_le cj) ((contDiffAt_snd.comp x cq).of_le cj) le_rfl
      change ‖iteratedFDeriv ℝ j (fun y => ((q y).1, (q y).2)) x‖ ≤ B
      rw [e, ContinuousMultilinearMap.opNorm_prod]
      exact max_le (bp p5 j j1 j3) (bn j j1 j3)) bh
    exact ⟨a1, fun j hj => (a2 j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hκ.le)⟩
  · obtain ⟨a1, a2⟩ := far q h x κ hκ k2 n1 (by linarith) cq ch bn bh
    exact ⟨a1, fun j hj => (a2 j hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hκ.le)⟩

theorem family_bound_four {P X H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Φ : P × X → H} {W : Set (P × X)} (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W) {K : Set (P × X)} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p x, (p, x) ∈ K → ContDiffAt ℝ 4 (fun y => Φ (p, y)) x ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun y => Φ (p, y)) x‖ ≤ C := by
  obtain ⟨C, hC, main⟩ := vanishing_family (Ψ := fun z : ℝ × (P × X) => z.1 • Φ z.2) (W := Prod.snd ⁻¹' W) (hW.preimage continuous_snd)
    (contDiff_fst.contDiffOn.smul (hΦ.comp contDiff_snd.contDiffOn fun _ h => h)) (fun _ => zero_smul _ _) hK (fun z hz => hKW hz.2) 4
  refine ⟨24 * C * 1 ^ 4, by positivity, fun p x hx => ?_⟩
  obtain ⟨s1, s2⟩ := main 1 ⟨zero_le_one, le_rfl⟩ (p, x) hx
  simp only [one_smul, mul_one] at s1 s2
  refine comp_jet_four (g := Φ) (f := fun y => (p, y)) (s1.of_le (by simp)) (contDiffAt_const.prodMk contDiffAt_id) le_rfl s2 fun j h1 hj => ?_
  have e : iteratedFDeriv ℝ j (fun y : X => (p, y)) x = _ := iteratedFDeriv_prodMk (contDiffAt_const (c := p)) (contDiffAt_id (𝕜 := ℝ) (n := j)) le_rfl
  rw [e, ContinuousMultilinearMap.opNorm_prod, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
  refine max_le zero_le_one ?_
  have h := (LinearIsometry.id (R := ℝ) (E := X)).norm_iteratedFDeriv_comp_left (f := fun y : X => y) (x := x) (n := j) contDiffAt_id (i := j) le_rfl
  rcases Nat.lt_or_ge j 2 with h2 | h2
  · obtain rfl : j = 1 := by omega
    rw [norm_iteratedFDeriv_one]
    change ‖fderiv ℝ id x‖ ≤ 1
    rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (id : X → X) = fun _ => ContinuousLinearMap.id ℝ X := funext fun _ => fderiv_id
    rw [e, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact zero_le_one

theorem annulus_bounds_four : ∃ K : ℝ, 1 ≤ K ∧ ∀ (c t θ : ℝ), 0 < c → c < 1 → ∀ x ∈ closedBall (0 : ℝ × ℝ) 1,
    (ContDiffAt ℝ 4 (fun y : ℝ × ℝ => annulusPosition c (t + y.1) (θ + y.2)) x ∧
      ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun y : ℝ × ℝ => (annulusRadius c t)⁻¹ • (annulusPosition c (t + y.1) (θ + y.2) - WithLp.toLp 2 ![0, 0, annulusHeight c t])) x‖ ≤ K) ∧
    ContDiffAt ℝ 4 (fun y : ℝ × ℝ => annulusNormal (t + y.1) (θ + y.2)) x ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun y : ℝ × ℝ => annulusNormal (t + y.1) (θ + y.2)) x‖ ≤ K := by
  let S : Set ((ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ)) := closedBall 0 1 ×ˢ closedBall 0 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let W : Set ((ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ)) := {z | Real.cosh z.2.1 + z.1.1 * Real.sinh z.2.1 ≠ 0}
  have cg : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => Real.cosh z.2.1 + z.1.1 * Real.sinh z.2.1 := by fun_prop
  have oW : IsOpen W := isOpen_ne_fun cg.continuous continuous_const
  have SW : S ⊆ W := fun z hz => by
    have h1 : |z.1.1| ≤ 1 := (norm_fst_le z.1).trans (mem_closedBall_zero_iff.mp hz.1)
    have h2 : |z.1.1 * Real.sinh z.2.1| ≤ |Real.sinh z.2.1| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1
    have h3 : |Real.sinh z.2.1| < Real.cosh z.2.1 := by
      rw [Real.abs_sinh, ← Real.cosh_abs]; exact Real.sinh_lt_cosh _
    exact (by linarith [neg_abs_le (z.1.1 * Real.sinh z.2.1)] : 0 < Real.cosh z.2.1 + z.1.1 * Real.sinh z.2.1).ne'
  have sP : ContDiff ℝ ∞ patchPos := by
    refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have sN : ContDiffOn ℝ ∞ patchNor W := by
    refine (PiLp.contDiff_toLp (p := 2)).comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    have ci : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => (Real.cosh z.2.1 + z.1.1 * Real.sinh z.2.1)⁻¹) W := cg.contDiffOn.inv fun z hz => hz
    fin_cases i
    · exact (((by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => z.1.2.1).contDiffOn.mul ci).neg).mul (by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => z.1.2.2.1 * Real.cos z.2.2 - z.1.2.2.2 * Real.sin z.2.2).contDiffOn
    · exact (((by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => z.1.2.1).contDiffOn.mul ci).neg).mul (by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => z.1.2.2.2 * Real.cos z.2.2 + z.1.2.2.1 * Real.sin z.2.2).contDiffOn
    · exact (by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ) => Real.sinh z.2.1 + z.1.1 * Real.cosh z.2.1).contDiffOn.mul ci
  obtain ⟨C₁, h1, b1⟩ := family_bound_four isOpen_univ sP.contDiffOn hS (subset_univ _)
  obtain ⟨C₂, h2, b2⟩ := family_bound_four oW sN hS SW
  refine ⟨1 + C₁ + C₂, by linarith, fun c t θ hc hc1 x hx => ?_⟩
  have mem : (patchPar t θ, x) ∈ S := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, hx⟩
    refine max_le (Real.abs_tanh_lt_one t).le (max_le ?_ (max_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)))
    change ‖(Real.cosh t)⁻¹‖ ≤ 1
    rw [Real.norm_of_nonneg (inv_pos.mpr (Real.cosh_pos t)).le]; exact inv_le_one_of_one_le₀ (Real.one_le_cosh t)
  have l0 := annulusRadius_pos hc hc1 t
  obtain ⟨a1, a2⟩ := b1 _ x mem
  obtain ⟨a3, a4⟩ := b2 _ x mem
  have e1 : (fun y : ℝ × ℝ => (annulusRadius c t)⁻¹ • (annulusPosition c (t + y.1) (θ + y.2) - WithLp.toLp 2 ![0, 0, annulusHeight c t])) = fun y => patchPos (patchPar t θ, y) :=
    funext fun y => by rw [annulus_patch hc hc1, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ l0.ne', one_smul]
  have e2 : (fun y : ℝ × ℝ => annulusNormal (t + y.1) (θ + y.2)) = fun y => patchNor (patchPar t θ, y) := funext fun y => normal_patch t θ y
  have e3 : (fun y : ℝ × ℝ => annulusPosition c (t + y.1) (θ + y.2)) = fun y => annulusRadius c t • patchPos (patchPar t θ, y) + WithLp.toLp 2 ![0, 0, annulusHeight c t] :=
    funext fun y => annulus_patch hc hc1 t θ y
  rw [e1, e2, e3]
  exact ⟨⟨(a1.const_smul _).add contDiffAt_const, fun j hj => (a2 j hj).trans (by linarith)⟩, a3, fun j hj => (a4 j hj).trans (by linarith)⟩

theorem dilate_jet_four {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H] {g : X → H} {r A : ℝ} {v : X} (hr : 0 < r)
    (hg : ContDiffAt ℝ 4 g (r • v)) (gb : ∀ j ≤ 4, ‖iteratedFDeriv ℝ j g (r • v)‖ ≤ A) :
    ContDiffAt ℝ 4 (fun v => g (r • v)) v ∧ ∀ j ≤ 4, ‖iteratedFDeriv ℝ j (fun v => g (r • v)) v‖ ≤ r ^ j * A :=
  ⟨hg.comp v (contDiffAt_id.const_smul r), fun j hj => (dilate_jet_apply g v hr j).trans (mul_le_mul_of_nonneg_left (gb j hj) (by positivity))⟩

theorem patch_geometry_four : ∃ K : ℝ, 1 ≤ K ∧ ∀ (c t θ r : ℝ), 0 < c → c < 1 → 0 < r → r ≤ 1 → ∀ v ∈ ball (0 : ℝ × ℝ) 1,
    ContDiffAt ℝ 4 (patchPhase c t θ r) v ∧ (∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j (fun v => (patchPhase c t θ r v).2) v‖ ≤ K) ∧
    (∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j (fun v => (patchPhase c t θ r v).1) v‖ ≤ K * (annulusRadius c t * r)) ∧
    (‖(patchPhase c t θ r v).1‖ ≤ 5 → ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j (fun v => (patchPhase c t θ r v).1) v‖ ≤ K) := by
  obtain ⟨K, hK, main⟩ := annulus_bounds_four
  refine ⟨15 * K, by linarith, fun c t θ r hc hc1 hr hr1 v hv => ?_⟩
  have hv1 := mem_ball_zero_iff.mp hv
  have rv : r • v ∈ closedBall (0 : ℝ × ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]; exact mul_le_one₀ hr1 (norm_nonneg _) hv1.le
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := main c t θ hc hc1 _ rv
  have l0 := annulusRadius_pos hc hc1 t
  let G := fun y : ℝ × ℝ => (annulusRadius c t)⁻¹ • (annulusPosition c (t + y.1) (θ + y.2) - WithLp.toLp 2 ![0, 0, annulusHeight c t])
  have cG : ContDiffAt ℝ 4 G (r • v) := (a1.sub contDiffAt_const).const_smul _
  obtain ⟨g1, g2⟩ := dilate_jet_four hr cG a2
  obtain ⟨n1, n2⟩ := dilate_jet_four hr a3 a4
  have rj (j : ℕ) (hj : 1 ≤ j) : r ^ j ≤ r := pow_le_of_le_one hr.le hr1 (by omega)
  have pos (j) (h1 : 1 ≤ j) (hj : j ≤ 4) : ‖iteratedFDeriv ℝ j (fun v => (patchPhase c t θ r v).1) v‖ ≤ K * (annulusRadius c t * r) := by
    have e : (fun v => (patchPhase c t θ r v).1) = fun v => annulusRadius c t • G (r • v) + WithLp.toLp 2 ![0, 0, annulusHeight c t] := by
      funext v
      simp only [G, smul_smul, mul_inv_cancel₀ l0.ne', one_smul, sub_add_cancel]; rfl
    have cj : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hj
    have e1 : iteratedFDeriv ℝ j (fun v => annulusRadius c t • G (r • v) + WithLp.toLp 2 ![0, 0, annulusHeight c t]) v = _ :=
      iteratedFDeriv_add_apply ((g1.of_le cj).const_smul (annulusRadius c t)) contDiffAt_const
    have e2 : iteratedFDeriv ℝ j (fun v => annulusRadius c t • G (r • v)) v = _ := iteratedFDeriv_const_smul_apply (a := annulusRadius c t) (g1.of_le cj)
    rw [e, e1, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero, e2, norm_smul, Real.norm_of_nonneg l0.le]
    calc annulusRadius c t * _ ≤ annulusRadius c t * (r ^ j * K) := mul_le_mul_of_nonneg_left (g2 j hj) l0.le
      _ ≤ annulusRadius c t * (r * K) := by gcongr; exact rj j h1
      _ = _ := by ring
  refine ⟨(((g1.const_smul (annulusRadius c t)).add (contDiffAt_const (c := WithLp.toLp 2 ![0, 0, annulusHeight c t]))).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).prodMk n1, fun j h1 hj => ?_, fun j h1 hj => ?_,
    fun h5 j h1 hj => ?_⟩
  · change annulusPosition c (t + r * v.1) (θ + r * v.2) = annulusRadius c t • G (r • v) + WithLp.toLp 2 ![0, 0, annulusHeight c t]
    simp only [G, smul_smul, mul_inv_cancel₀ l0.ne', one_smul, sub_add_cancel]; rfl
  · refine (n2 j hj).trans ((mul_le_of_le_one_left (by linarith) ((rj j h1).trans hr1)).trans (by linarith))
  · refine (pos j h1 hj).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have s1 : |r * v.1| ≤ 1 := (norm_fst_le (r • v)).trans (mem_closedBall_zero_iff.mp rv)
    have l15 : annulusRadius c t ≤ 15 := by
      have h1 := radius_ratio hc hc1 (t := t) s1
      have h2 : annulusRadius c (t + r * v.1) ≤ 5 := (radius_le_norm c _ (θ + r * v.2)).trans h5
      linarith
    refine (pos j h1 hj).trans ?_
    have := mul_le_mul l15 hr1 hr.le (by norm_num)
    nlinarith


end Steklov.Realization.Nonlinear
