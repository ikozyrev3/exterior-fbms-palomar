module

public import SteklovLean.Realization.Analytic.CollarSheetOperator
public import SteklovLean.Realization.Analytic.CutDisplacement
public import SteklovLean.Realization.Analytic.EdgeSmooth

@[expose] public section

/-! **prop:operator, heights over the base near a cut.** The plateau and the interpolated graphs are given over the tangent plane of a centre. The tube coordinates turn such a graph
into a normal graph over the base: `jet_difference` bounds the height by the distance of the graph from the base, `ring_inverse` inverts the change of the base point on the ring, up to
the edge for a half centre, and `tube_ring_height` gives the height as a function of the base point with three derivatives. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite
namespace Steklov.Realization.Analytic.Jets
open Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- **The difference of a map with bounded derivatives along a small displacement.** Only the bound `M` for four derivatives of `S` enters. -/
theorem jet_difference {X Y H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {M B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (O : Set Y) (S : Y → H) (y δ : X → Y) (x : X) (κ : ℝ), IsOpen O → Convex ℝ O → O ⊆ ball 0 1 → ContDiffOn ℝ 4 S O →
      (∀ j ≤ 4, ∀ p ∈ O, ‖iteratedFDeriv ℝ j S p‖ ≤ M) → 0 < κ → κ ≤ 1 → y x ∈ O → y x + δ x ∈ O → ContDiffAt ℝ 3 y x → ContDiffAt ℝ 3 δ x →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j y x‖ ≤ B) → (∀ j ≤ 3, ‖iteratedFDeriv ℝ j δ x‖ ≤ κ) →
      ContDiffAt ℝ 3 (fun p => S (y p + δ p) - S (y p)) x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun p => S (y p + δ p) - S (y p)) x‖ ≤ C * κ := by
  haveI : ProperSpace Y := FiniteDimensional.proper ℝ Y
  let Λ : ℝ × (Y × Y) → Y := fun z => z.2.1 + z.1 • z.2.2
  have sΛ : ContDiff ℝ ∞ Λ := by fun_prop
  have bΛ (j : ℕ) : ∃ D : ℝ, ∀ z ∈ closedBall (0 : ℝ × (Y × Y)) 1, ‖iteratedFDeriv ℝ j Λ z‖ ≤ D :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn (sΛ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose D hD using bΛ
  let D' := 1 + ∑ j ∈ Finset.range 5, |D j|
  have hD1 : 1 ≤ D' := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hD' (j : ℕ) (hj : j ≤ 4) (z) (hz : z ∈ closedBall (0 : ℝ × (Y × Y)) 1) : ‖iteratedFDeriv ℝ j Λ z‖ ≤ D' := by
    have := Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < 5))
    simp only [D']; linarith [hD j z hz, le_abs_self (D j)]
  let K := 24 * M * D' ^ 4
  have hK : 0 ≤ K := by positivity
  refine ⟨6 * K * B ^ 3, by positivity, ?_⟩
  intro O S y δ x κ hO cO bO sS bS hκ hκ1 m0 m1 cy cδ by' bδ
  let F := S ∘ Λ
  let W : Set (ℝ × (Y × Y)) := Λ ⁻¹' O
  have hW : IsOpen W := hO.preimage sΛ.continuous
  have sF : ContDiffOn ℝ 4 F W := sS.comp (contDiff_infty.mp sΛ 4).contDiffOn fun _ h => h
  have bF (j : ℕ) (hj : j ≤ 4) (z) (hz : z ∈ W) (hz1 : z ∈ closedBall (0 : ℝ × (Y × Y)) 1) : ‖iteratedFDeriv ℝ j F z‖ ≤ K := by
    have h := norm_iteratedFDerivWithin_comp_le (n := j) (N := 4) sS (contDiff_infty.mp sΛ 4).contDiffOn (by exact_mod_cast hj) hO.uniqueDiffOn hW.uniqueDiffOn (fun _ h => h : MapsTo Λ W O) hz (C := M) (D := D')
      (fun a ha => by rw [iteratedFDerivWithin_of_isOpen a hO hz]; exact bS a (ha.trans hj) _ hz)
      (fun a h1 ha => by rw [iteratedFDerivWithin_of_isOpen a hW hz]; exact (hD' a (ha.trans hj) z hz1).trans (le_self_pow₀ hD1 (by omega)))
    rw [iteratedFDerivWithin_of_isOpen j hW hz] at h
    refine h.trans ?_
    have f : (j.factorial : ℝ) ≤ 24 := by exact_mod_cast (Nat.factorial_le hj).trans (by decide)
    exact mul_le_mul (mul_le_mul_of_nonneg_right f hM) (pow_le_pow_right₀ hD1 hj) (by positivity) (by positivity)
  -- the point and the segment
  let q : Y × Y := (y x, κ⁻¹ • δ x)
  have nδ : ‖κ⁻¹ • δ x‖ ≤ 1 := by
    have := bδ 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at this
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hκ, mul_one]; exact this
  have seg (s : ℝ) (hs : s ∈ Icc 0 κ) : (s, q) ∈ W ∧ (s, q) ∈ closedBall (0 : ℝ × (Y × Y)) 1 := by
    refine ⟨?_, ?_⟩
    · have h := cO m0 m1 (a := 1 - s / κ) (b := s / κ) (by have := (div_le_one hκ).mpr hs.2; linarith) (div_nonneg hs.1 hκ.le) (by ring)
      have e : (1 - s / κ) • y x + (s / κ) • (y x + δ x) = Λ (s, q) := by
        change _ = y x + s • κ⁻¹ • δ x
        rw [smul_smul, ← div_eq_mul_inv, smul_add, sub_smul, one_smul]; abel
      rw [e] at h; exact h
    · rw [mem_closedBall_zero_iff]
      refine max_le ?_ (max_le (mem_ball_zero_iff.mp (bO m0)).le nδ)
      rw [Real.norm_of_nonneg hs.1]; exact hs.2.trans hκ1
  let f : Y × Y → H := fun z => F (κ, z) - F (0, z)
  have mκ := seg κ ⟨hκ.le, le_rfl⟩
  have mz := seg 0 ⟨le_rfl, hκ.le⟩
  have cF (z) (hz : z ∈ W) : ContDiffAt ℝ 4 F z := sF.contDiffAt (hW.mem_nhds hz)
  have cf : ContDiffAt ℝ 3 f q :=
    (((cF _ mκ.1).of_le (by norm_num)).comp q (contDiffAt_const.prodMk contDiffAt_id)).sub (((cF _ mz.1).of_le (by norm_num)).comp q (contDiffAt_const.prodMk contDiffAt_id))
  have bf (j : ℕ) (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j f q‖ ≤ K * κ := by
    have cj : (j : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (by omega : j ≤ 4)
    let a : ℝ × (Y × Y) := (κ, 0)
    let g : ℝ × (Y × Y) → H := fun z => F (a + z) - F z
    have ea (z : Y × Y) : a + (0, z) = (κ, z) := by simp [a]
    have c₁ : ContDiffAt ℝ j (fun z => F (a + z)) (0, q) := by
      refine ContDiffAt.comp (g := F) (f := fun z => a + z) _ ?_ (by fun_prop)
      rw [ea]; exact (cF _ mκ.1).of_le cj
    have c₂ : ContDiffAt ℝ j F (0, q) := (cF _ mz.1).of_le cj
    have e : f = fun z => g (0, z) := funext fun z => by simp only [f, g, ea]
    rw [e]
    refine (SteklovLean.Realization.Finite.BridgeScale.finite_slice_norm_le (0 : ℝ) q j (c₁.sub c₂)).trans ?_
    have d : iteratedFDeriv ℝ j g (0, q) = iteratedFDeriv ℝ j F (κ, q) - iteratedFDeriv ℝ j F (0, q) := by
      rw [← ea, ← iteratedFDeriv_comp_add_left]
      exact iteratedFDeriv_sub_apply c₁ c₂
    change ‖iteratedFDeriv ℝ j g (0, q)‖ ≤ _
    rw [d]
    have hd (s : ℝ) (hs : s ∈ Icc 0 κ) : HasDerivWithinAt (fun s : ℝ => iteratedFDeriv ℝ j F (s, q)) (fderiv ℝ (iteratedFDeriv ℝ j F) (s, q) (1, 0)) (Icc 0 κ) s := by
      have h1 : HasFDerivAt (iteratedFDeriv ℝ j F) (fderiv ℝ (iteratedFDeriv ℝ j F) (s, q)) (s, q) :=
        (((cF _ (seg s hs).1).iteratedFDeriv_right (m := 1) (i := j) (by exact_mod_cast (by omega : 1 + j ≤ 4))).differentiableAt (by norm_num)).hasFDerivAt
      exact (h1.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s q))).hasDerivWithinAt
    have h := (convex_Icc 0 κ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K) hd (fun s hs => by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have n1 : ‖((1 : ℝ), (0 : Y × Y))‖ ≤ 1 := max_le (by simp) (by simp)
      rw [norm_fderiv_iteratedFDeriv]
      exact (mul_le_of_le_one_right (norm_nonneg _) n1).trans (bF (j + 1) (by omega) _ (seg s hs).1 (seg s hs).2)) (left_mem_Icc.mpr hκ.le) (right_mem_Icc.mpr hκ.le)
    rwa [sub_zero, Real.norm_of_nonneg hκ.le] at h
  obtain ⟨s1, s2⟩ := jets_smul hκ cδ bδ
  obtain ⟨r1, r2⟩ := comp_jet (g := f) (f := fun p => (y p, κ⁻¹ • δ p)) (x := x) cf (cy.prodMk s1) hB bf (jets_prod cy s1 by' fun j _ hj => (s2 j hj).trans hB)
  have e : f ∘ (fun p => (y p, κ⁻¹ • δ p)) = fun p => S (y p + δ p) - S (y p) := funext fun p => by
    simp only [f, F, Λ, Function.comp, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul, zero_smul, add_zero]
  rw [e] at r1 r2
  exact ⟨r1, fun j hj => (r2 j hj).trans (le_of_eq (by ring))⟩

/-- The part of the ring on which the base point is inverted. -/
def midRing (half : Bool) : Set ℂ := side half ∩ {p | 13 / 20 < ‖p‖ ∧ ‖p‖ < 37 / 20}

theorem ring_near {half : Bool} {p x : ℂ} (hp : p ∈ midRing half) (hx : x ∈ side half) (h : ‖x - p‖ ≤ 1 / 10) : x ∈ unitRing half := by
  have h1 := norm_sub_norm_le x p
  have h2 := norm_sub_norm_le p x
  rw [norm_sub_rev] at h2
  exact ⟨hx, by linarith [hp.2.1], by linarith [hp.2.2]⟩

/-- **Inversion of `x + ψ x` on the ring**, up to the edge in the case of a half ring. -/
theorem ring_inverse {half : Bool} {ψ : ℂ → ℂ} {ε : ℝ} (hε1 : ε ≤ 1 / 40) (d : DifferentiableOn ℝ ψ (unitRing half)) (b0 : ∀ x ∈ unitRing half, ‖ψ x‖ ≤ ε)
    (b1 : ∀ x ∈ unitRing half, ‖fderivWithin ℝ ψ (unitRing half) x‖ ≤ ε) (ed : half = true → ∀ x ∈ unitRing half, x.re = 0 → (ψ x).re = 0) :
    ∃ ξ : ℂ → ℂ, ContinuousOn ξ (midRing half) ∧ ∀ p ∈ midRing half, p + ξ p ∈ unitRing half ∧ ‖ξ p‖ ≤ ε ∧ (p + ξ p) + ψ (p + ξ p) = p ∧
      ∀ x ∈ side half, ‖x - p‖ ≤ 1 / 10 → x + ψ x = p → x = p + ξ p := by
  let N (p : ℂ) : Set ℂ := side half ∩ closedBall p (1 / 10)
  have sub (p) (hp : p ∈ midRing half) : N p ⊆ unitRing half := fun x hx => ring_near hp hx.1 (mem_closedBall_iff_norm.mp hx.2)
  have lip (p) (hp : p ∈ midRing half) (x) (hx : x ∈ N p) (y) (hy : y ∈ N p) : ‖ψ x - ψ y‖ ≤ ε * ‖x - y‖ :=
    ((side_convex half).inter (convex_closedBall p _)).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f' := fun x => fderivWithin ℝ ψ (unitRing half) x)
      (fun z hz => ((d z (sub p hp hz)).hasFDerivWithinAt).mono (sub p hp)) (fun z hz => b1 z (sub p hp hz)) hy hx
  have clo : IsClosed (side half) := by
    cases half
    · exact isClosed_univ
    · exact isClosed_le continuous_const Complex.continuous_re
  have ex (p) (hp : p ∈ midRing half) : ∃ x ∈ N p, x + ψ x = p := by
    let T : ℂ → ℂ := fun x => clip half (p - ψ x)
    have cp : clip half p = p := clip_of_mem hp.1
    have mT : MapsTo T (N p) (N p) := fun x hx => by
      refine ⟨clip_mem half _, mem_closedBall_iff_norm.mpr ?_⟩
      have := clip_dist half (p - ψ x) p
      rw [cp] at this
      refine this.trans ?_
      rw [sub_sub_cancel_left, norm_neg]
      linarith [b0 x (sub p hp hx)]
    have cN : IsComplete (N p) := (clo.inter isClosed_closedBall).isComplete
    have pN : p ∈ N p := ⟨hp.1, mem_closedBall_self (by norm_num)⟩
    have con : ContractingWith (1 / 2) (mT.restrict T (N p) (N p)) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      change dist (T x) (T y) ≤ _ * dist (x : ℂ) y
      rw [dist_eq_norm, dist_eq_norm]
      refine (clip_dist half _ _).trans ?_
      rw [sub_sub_sub_cancel_left]
      refine (lip p hp _ y.2 _ x.2).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (norm_nonneg _)
    obtain ⟨x, hx, fx, -⟩ := con.exists_fixedPoint' cN mT pN (edist_ne_top _ _)
    have fx : clip half (p - ψ x) = x := fx
    refine ⟨x, hx, ?_⟩
    have ms : p - ψ x ∈ side half := by
      cases half
      · exact mem_univ _
      · change 0 ≤ (p - ψ x).re
        by_contra hc
        have hc := not_le.mp hc
        have x0 : x.re = 0 := by rw [← fx]; exact max_eq_left hc.le
        have := ed rfl x (sub p hp hx) x0
        rw [Complex.sub_re, this, sub_zero] at hc
        exact absurd hp.1 (not_le.mpr hc)
    rw [clip_of_mem ms] at fx
    exact (sub_eq_iff_eq_add.mp fx).symm
  choose! X hX eX using ex
  have low (p) (hp : p ∈ midRing half) (x) (hx : x ∈ N p) (y) (hy : y ∈ N p) : ‖x - y‖ ≤ 2 * ‖(x + ψ x) - (y + ψ y)‖ := by
    have h1 := lip p hp x hx y hy
    have h2 : x - y = ((x + ψ x) - (y + ψ y)) - (ψ x - ψ y) := by ring
    have h3 := norm_sub_le ((x + ψ x) - (y + ψ y)) (ψ x - ψ y)
    rw [← h2] at h3
    have h4 : ε * ‖x - y‖ ≤ 1 / 40 * ‖x - y‖ := mul_le_mul_of_nonneg_right hε1 (norm_nonneg _)
    linarith [norm_nonneg (x - y)]
  have near (p) (hp : p ∈ midRing half) : ‖X p - p‖ ≤ ε := by
    have h : X p - p = -ψ (X p) := by
      have := eX p hp
      calc X p - p = X p - (X p + ψ (X p)) := by rw [this]
        _ = _ := by ring
    rw [h, norm_neg]; exact b0 _ (sub p hp (hX p hp))
  refine ⟨fun p => X p - p, ?_, fun p hp => ?_⟩
  · have cX : ContinuousOn X (midRing half) := by
      intro p hp
      refine Metric.continuousWithinAt_iff.mpr fun e he => ⟨min (1 / 40) (e / 4), by positivity, fun q hq hd => ?_⟩
      have d1 := hd.trans_le (min_le_left _ _)
      have d2 := hd.trans_le (min_le_right _ _)
      rw [dist_eq_norm] at d1 d2 ⊢
      have mq : X q ∈ N p := ⟨(hX q hq).1, mem_closedBall_iff_norm.mpr (by
        have := norm_add_le (X q - q) (q - p)
        rw [sub_add_sub_cancel] at this
        linarith [near q hq])⟩
      have := low p hp _ mq _ (hX p hp)
      rw [eX q hq, eX p hp] at this
      linarith
    exact cX.sub continuousOn_id
  · have e : p + (X p - p) = X p := by ring
    rw [e]
    refine ⟨sub p hp (hX p hp), near p hp, eX p hp, fun x hx h1 h2 => ?_⟩
    have := low p hp x ⟨hx, mem_closedBall_iff_norm.mpr h1⟩ _ (hX p hp)
    rw [h2, eX p hp, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- **The height as a function of the base point.** `x + ψ x` is the base point and `k x` the height of the point of the surface over `x`. -/
theorem tube_ring_height : ∃ C : ℝ, 0 ≤ C ∧ ∀ (half : Bool) (ψ : ℂ → ℂ) (k : ℂ → ℝ) (ε κ : ℝ), 0 ≤ ε → ε ≤ 1 / 40 → 0 ≤ κ → ContDiffOn ℝ 3 ψ (unitRing half) →
    (∀ j ≤ 3, ∀ x ∈ unitRing half, ‖iteratedFDerivWithin ℝ j ψ (unitRing half) x‖ ≤ ε) → (half = true → ∀ x ∈ unitRing half, x.re = 0 → (ψ x).re = 0) →
    ContDiffOn ℝ 3 k (interior (unitRing half)) → (∀ j ≤ 3, ∀ x ∈ interior (unitRing half), ‖iteratedFDeriv ℝ j k x‖ ≤ κ) →
    ∃ ξ : ℂ → ℂ, ContinuousOn ξ (midRing half) ∧ (∀ p ∈ midRing half, p + ξ p ∈ unitRing half ∧ ‖ξ p‖ ≤ ε ∧ (p + ξ p) + ψ (p + ξ p) = p ∧
        ∀ x ∈ side half, ‖x - p‖ ≤ 1 / 10 → x + ψ x = p → x = p + ξ p) ∧
      ContDiffOn ℝ 3 ξ (interior (midRing half)) ∧ (∀ j ≤ 3, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j ξ p‖ ≤ C * ε) ∧
      ContDiffOn ℝ 3 (fun p => k (p + ξ p)) (interior (midRing half)) ∧ ∀ j ≤ 3, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j (fun p => k (p + ξ p)) p‖ ≤ C * κ := by
  obtain ⟨C, hC, inv⟩ := near_inverse (E := ℂ)
  refine ⟨max C (6 * (1 + C) ^ 3), le_max_of_le_left hC, ?_⟩
  intro half ψ k ε κ hε hε1 hκ sψ bψ ed sk bk
  have uR := unitRing_unique half
  obtain ⟨ξ, cξ, hξ⟩ := ring_inverse hε1 (sψ.differentiableOn (by norm_num)) (fun x hx => by simpa using bψ 0 (by norm_num) x hx)
    (fun x hx => by rw [← norm_iteratedFDerivWithin_one _ (uR x hx)]; exact bψ 1 (by norm_num) x hx) ed
  let U := interior (unitRing half)
  let W := interior (midRing half)
  -- interior points stay in the interior
  have io : ∀ x ∈ side half, (half = true → 0 < x.re) → x ∈ interior (side half) := by
    intro x hx h
    cases half
    · exact mem_interior_iff_mem_nhds.mpr univ_mem
    · exact mem_interior_iff_mem_nhds.mpr (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (h rfl)) fun y hy => (le_of_lt hy : 0 ≤ y.re))
  have oi : half = true → ∀ x ∈ interior (side half), 0 < x.re := by
    rintro rfl x hx
    have : interior (side true) = {x : ℂ | 0 < x.re} := by
      change interior {x : ℂ | 0 ≤ x.re} = _
      exact Complex.interior_setOf_le_re 0
    rw [this] at hx; exact hx
  have mU (p) (hp : p ∈ W) : p + ξ p ∈ U := by
    obtain ⟨h1, -, h3, -⟩ := hξ p (interior_subset hp)
    have ps : p ∈ interior (side half) := interior_mono inter_subset_left hp
    have : interior (unitRing half) = interior (side half) ∩ {w | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2} := by rw [unitRing, interior_inter, ring_open.interior_eq]
    change _ ∈ interior (unitRing half)
    rw [this]
    refine ⟨io _ h1.1 fun h => ?_, h1.2⟩
    have p0 := oi h p ps
    have x0 : 0 ≤ (p + ξ p).re := by have := h1.1; rw [h] at this; exact this
    refine lt_of_le_of_ne x0 fun e => ?_
    have := ed h _ h1 e.symm
    have h4 := congrArg Complex.re h3
    rw [Complex.add_re (p + ξ p), this, ← e, add_zero] at h4
    exact absurd h4.symm p0.ne'
  have sψ' : ContDiffOn ℝ 3 ψ U := sψ.mono interior_subset
  have bψ' (j : ℕ) (hj : j ≤ 3) (x) (hx : x ∈ U) : ‖iteratedFDeriv ℝ j ψ x‖ ≤ ε := by
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv uR ((sψ.contDiffAt (mem_interior_iff_mem_nhds.mp hx)).of_le (by exact_mod_cast hj)) (interior_subset hx)]
    exact bψ j hj x (interior_subset hx)
  obtain ⟨a1, a2⟩ := inv U W ψ ξ ε isOpen_interior isOpen_interior hε (by linarith) sψ' bψ' (cξ.mono interior_subset) fun p hp => ⟨mU p hp, (hξ p (interior_subset hp)).2.2.1⟩
  have pt (p) (hp : p ∈ W) : ContDiffAt ℝ 3 (k ∘ fun p => p + ξ p) p ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (k ∘ fun p => p + ξ p) p‖ ≤ 6 * κ * (1 + C) ^ 3 := by
    have c1 : ContDiffAt ℝ 3 ξ p := a1.contDiffAt (isOpen_interior.mem_nhds hp)
    refine comp_jet (g := k) (f := fun p => p + ξ p) (x := p) (sk.contDiffAt (isOpen_interior.mem_nhds (mU p hp))) (contDiffAt_id.add c1) (by linarith) (fun j hj => bk j hj _ (mU p hp)) fun j h1 hj => ?_
    have cj : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    have e : iteratedFDeriv ℝ j (fun p => p + ξ p) p = _ := iteratedFDeriv_add_apply (f := fun p : ℂ => p) (g := ξ) contDiffAt_id (c1.of_le cj)
    have i1 := affine_jets_one (ContinuousLinearMap.id ℝ ℂ) ContinuousLinearMap.norm_id_le 0 p j h1
    simp only [ContinuousLinearMap.id_apply, zero_add] at i1
    change ‖iteratedFDeriv ℝ j (fun p => p + ξ p) p‖ ≤ _
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add i1 ((a2 j hj p hp).trans (mul_le_of_le_one_right hC (by linarith))))
  refine ⟨ξ, cξ, hξ, a1, fun j hj p hp => (a2 j hj p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε), fun p hp => (pt p hp).1.contDiffWithinAt, fun j hj p hp => ((pt p hp).2 j hj).trans ?_⟩
  calc 6 * κ * (1 + C) ^ 3 = 6 * (1 + C) ^ 3 * κ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hκ

/-- **The plateau near a cut as a normal graph over the base.** `G` is the inverse of the tube map of the centre, with base point `(G y).1` and height `(G y).2`; `g` is the graph over
the tangent plane and `b` the graph of the base, in the coordinate `w = x / R`. Every base point `R p` in the ring lies below one point `x` of the graph near `R p`; the height `H` of this
point is bounded with three derivatives by `C κ`, where `κ` bounds `g - b`. -/
theorem tube_graph_height (half : Bool) {r₀ K : ℝ} (hr₀ : 0 < r₀) (hr1 : r₀ ≤ 1) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (G : ℂ × ℝ → ℂ × ℝ) (R μ κ : ℝ) (g b : ℂ → ℝ), ContDiffOn ℝ ∞ G (tube half r₀) → (∀ j ≤ 5, ∀ y ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j G (tube half r₀) y‖ ≤ K) →
      G 0 = 0 → fderivWithin ℝ (fun y => (G y).1) (tube half r₀) 0 = ContinuousLinearMap.fst ℝ ℂ ℝ → (half = true → ∀ y ∈ tube half r₀, y.1.re = 0 → (G y).1.re = 0) →
      0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ → μ ^ 2 ≤ ρ₀ * R → 0 < κ → κ ≤ 1 →
      ContDiffOn ℝ 3 g (unitRing half) → (∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j g (unitRing half) w‖ ≤ μ) →
      ContDiffOn ℝ 3 b (interior (unitRing half)) → (∀ j ≤ 3, ∀ w ∈ interior (unitRing half), ‖iteratedFDeriv ℝ j b w‖ ≤ μ) →
      (∀ j ≤ 3, ∀ w ∈ interior (unitRing half), ‖iteratedFDeriv ℝ j (fun w => g w - b w) w‖ ≤ κ) → (∀ w ∈ interior (unitRing half), (G (R • w, b w)).2 = 0) →
      ∃ (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContinuousOn ξ (midRing half) ∧
        (∀ p ∈ midRing half, p + ξ p ∈ unitRing half ∧ (R • (p + ξ p), g (p + ξ p)) ∈ tube half r₀ ∧ ‖ξ p‖ ≤ C * (R + μ ^ 2 / R) ∧ G (R • (p + ξ p), g (p + ξ p)) = (R • p, H p) ∧
          ∀ x ∈ side half, ‖x - p‖ ≤ 1 / 10 → (G (R • x, g x)).1 = R • p → x = p + ξ p) ∧
        ContDiffOn ℝ 3 ξ (interior (midRing half)) ∧ (∀ j ≤ 3, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j ξ p‖ ≤ C * (R + μ ^ 2 / R)) ∧
        ContDiffOn ℝ 3 H (midRing half) ∧ (∀ j ≤ 3, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j H p‖ ≤ C * κ) ∧
        ∀ j ≤ 3, ∀ p ∈ midRing half, ‖iteratedFDerivWithin ℝ j H (midRing half) p‖ ≤ C * κ := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, size⟩ := cutShift_bound half 3 hr₀ hK
  obtain ⟨C₂, hC₂, diff⟩ := jet_difference (X := ℂ) (Y := ℂ × ℝ) (H := ℝ) hK (le_refl (1 : ℝ))
  obtain ⟨C₃, hC₃, height⟩ := tube_ring_height
  refine ⟨min (min ρ₁ 1) (min (r₀ / 4) (1 / (80 * (C₁ + 1)))), max (max C₁ (C₃ * C₁)) (C₃ * C₂), by positivity, le_max_of_le_left (le_max_of_le_left hC₁), ?_⟩
  intro G R μ κ g b sG bG G0 dG eG hR hRρ hμ hμρ hμR hκ hκ1 sg bg sb bb bd zb
  have m1 : min (min ρ₁ 1) (min (r₀ / 4) (1 / (80 * (C₁ + 1)))) ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min ρ₁ 1) (min (r₀ / 4) (1 / (80 * (C₁ + 1)))) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min ρ₁ 1) (min (r₀ / 4) (1 / (80 * (C₁ + 1)))) ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : min (min ρ₁ 1) (min (r₀ / 4) (1 / (80 * (C₁ + 1)))) ≤ 1 / (80 * (C₁ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have uT := tube_unique half r₀
  have uR := unitRing_unique half
  let P : ℂ × ℝ → ℂ := fun y => (G y).1
  have sP : ContDiffOn ℝ ∞ P (tube half r₀) := contDiff_fst.comp_contDiffOn sG
  have bP : ∀ j ≤ 3 + 2, ∀ y ∈ tube half r₀, ‖iteratedFDerivWithin ℝ j P (tube half r₀) y‖ ≤ K := fun j hj y hy => by
    have h := (ContinuousLinearMap.fst ℝ ℂ ℝ).norm_iteratedFDerivWithin_comp_left ((sG y hy).of_le (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ ∞)) uT hy (n := j) le_rfl
    exact (h.trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))).trans (bG j hj y hy)
  obtain ⟨mT, sc, bc⟩ := size P R μ g (contDiffOn_infty.mp sP (3 + 2)) bP (by simp [P, G0]) dG hR (hRρ.trans m1) hμ (hμρ.trans m1) sg bg
  -- the change of the base point
  let ψ : ℂ → ℂ := fun w => R⁻¹ • cutShift P R g w
  let ε := C₁ * (R + μ ^ 2 / R)
  have hε : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 40 := by
    have h1 : μ ^ 2 / R ≤ 1 / (80 * (C₁ + 1)) := (div_le_iff₀ hR).mpr (hμR.trans (mul_le_mul_of_nonneg_right m4 hR.le))
    calc ε ≤ (C₁ + 1) * (1 / (80 * (C₁ + 1)) + 1 / (80 * (C₁ + 1))) := mul_le_mul (by linarith) (add_le_add (hRρ.trans m4) h1) (by positivity) (by positivity)
      _ = 1 / 40 := by field_simp; norm_num
  have sψ : ContDiffOn ℝ 3 ψ (unitRing half) := sc.const_smul R⁻¹
  have bψ : ∀ j ≤ 3, ∀ x ∈ unitRing half, ‖iteratedFDerivWithin ℝ j ψ (unitRing half) x‖ ≤ ε := fun j hj x hx => by
    have : iteratedFDerivWithin ℝ j ψ (unitRing half) x = R⁻¹ • iteratedFDerivWithin ℝ j (cutShift P R g) (unitRing half) x :=
      iteratedFDerivWithin_const_smul_apply (a := R⁻¹) (f := cutShift P R g) ((sc x hx).of_le (by exact_mod_cast hj)) uR hx
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hR]
    refine (bc j hj x hx).trans (le_of_eq ?_)
    simp only [ε]; field_simp
  have eψ (w) : w + ψ w = R⁻¹ • P (R • w, g w) := by
    simp only [ψ, cutShift, smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]; ring
  have edψ : half = true → ∀ x ∈ unitRing half, x.re = 0 → (ψ x).re = 0 := fun h x hx h0 => by
    have h1 : (R • x).re = 0 := by rw [Complex.smul_re, h0, smul_zero]
    have h2 : (P (R • x, g x)).re = 0 := eG h _ (mT x hx) h1
    simp only [ψ, cutShift, Complex.smul_re, Complex.sub_re, h2, h0, smul_eq_mul, mul_zero, sub_self]
  -- the height
  let k : ℂ → ℝ := fun w => (G (R • w, g w)).2
  let O := interior (tube half r₀)
  have eO : O = interior (side half) ×ˢ univ ∩ ball 0 r₀ := by simp only [O, tube, interior_inter, interior_prod_eq, interior_univ, isOpen_ball.interior_eq]
  have sm : ∀ w ∈ interior (unitRing half), R • w ∈ interior (side half) := by
    intro w hw
    have h1 : w ∈ interior (side half) := interior_mono inter_subset_left hw
    refine mem_interior.mpr ⟨(fun z : ℂ => R⁻¹ • z) ⁻¹' interior (side half), fun z hz => ?_, isOpen_interior.preimage (by fun_prop), ?_⟩
    · have h2 : R⁻¹ • z ∈ side half := interior_subset hz
      have h3 := side_smul hR.le h2
      rwa [← Complex.real_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at h3
    · have e : R⁻¹ • R • w = w := by rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      exact mem_preimage.mpr (by rw [e]; exact h1)
  have mO (w) (hw : w ∈ interior (unitRing half)) (s : ℝ) (hs : |s| ≤ μ) : (R • w, s) ∈ O := by
    rw [eO]
    refine ⟨⟨sm w hw, mem_univ _⟩, mem_ball_zero_iff.mpr (max_lt ?_ ?_)⟩
    · have h2 : ‖w‖ < 2 := (interior_subset hw).2.2
      change ‖R • w‖ < r₀
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith [hRρ.trans m3]
    · exact (hs.trans (hμρ.trans m3)).trans_lt (by linarith)
  have sS : ContDiffOn ℝ 4 (fun y => (G y).2) O := (contDiff_snd.comp_contDiffOn ((contDiffOn_infty.mp sG 4).mono interior_subset))
  have bS : ∀ j ≤ 4, ∀ y ∈ O, ‖iteratedFDeriv ℝ j (fun y => (G y).2) y‖ ≤ K := fun j hj y hy => by
    have cG : ContDiffAt ℝ j G y := (sG.contDiffAt (mem_interior_iff_mem_nhds.mp hy)).of_le (by exact_mod_cast le_top)
    have h := (ContinuousLinearMap.snd ℝ ℂ ℝ).norm_iteratedFDeriv_comp_left cG (n := j) le_rfl
    refine (h.trans (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))).trans ?_
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv uT cG (interior_subset hy)]
    exact bG j (by omega) y (interior_subset hy)
  have cO : Convex ℝ O := (tube_convex half r₀).interior
  have pk (w) (hw : w ∈ interior (unitRing half)) : ContDiffAt ℝ 3 k w ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j k w‖ ≤ C₂ * κ := by
    have nw := isOpen_interior.mem_nhds hw
    have cb : ContDiffAt ℝ 3 b w := sb.contDiffAt nw
    have cg : ContDiffAt ℝ 3 g w := sg.contDiffAt (mem_interior_iff_mem_nhds.mp hw)
    have g0 : |g w| ≤ μ := by simpa using bg 0 (by norm_num) w (interior_subset hw)
    have b0 : |b w| ≤ μ := by simpa using bb 0 (by norm_num) w hw
    have nL : ‖R • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      exact (mul_le_mul (hRρ.trans m2) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have aj (j : ℕ) (h1 : 1 ≤ j) : ‖iteratedFDeriv ℝ j (fun w : ℂ => R • w) w‖ ≤ 1 := by
      have := affine_jets_one (R • ContinuousLinearMap.id ℝ ℂ) nL 0 w j h1
      simpa only [zero_add, _root_.smul_apply, ContinuousLinearMap.id_apply] using this
    have cR : ContDiffAt ℝ 3 (fun w : ℂ => R • w) w := contDiffAt_id.const_smul R
    obtain ⟨d1, d2⟩ := diff O (fun y => (G y).2) (fun w => (R • w, b w)) (fun w => ((0 : ℂ), g w - b w)) w κ isOpen_interior cO (fun y hy => ball_subset_ball hr1 (interior_subset hy).2) sS bS hκ hκ1
      (mO w hw _ b0) (by simpa using mO w hw _ g0) (cR.prodMk cb) (contDiffAt_const.prodMk (cg.sub cb))
      (jets_prod cR cb (fun j h1 _ => aj j h1) fun j _ hj => (bb j hj w hw).trans (hμρ.trans m2)) fun j hj => by
        have e : iteratedFDeriv ℝ j (fun w => ((0 : ℂ), g w - b w)) w = _ :=
          iteratedFDeriv_prodMk (f := fun _ => (0 : ℂ)) contDiffAt_const ((cg.sub cb).of_le (by exact_mod_cast hj)) le_rfl
        rw [e, ContinuousMultilinearMap.opNorm_prod]
        refine max_le ?_ (bd j hj w hw)
        have z : iteratedFDeriv ℝ j (fun _ : ℂ => (0 : ℂ)) w = 0 := by simp
        rw [z, norm_zero]; exact hκ.le
    have ev : k =ᶠ[𝓝 w] fun w => (G ((R • w, b w) + ((0 : ℂ), g w - b w))).2 - (G (R • w, b w)).2 := by
      filter_upwards [nw] with y hy
      rw [zb y hy, sub_zero]
      simp only [k, Prod.mk_add_mk, add_zero, add_sub_cancel]
    exact ⟨d1.congr_of_eventuallyEq ev, fun j hj => by rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]; exact d2 j hj⟩
  obtain ⟨ξ, a1, a2, a3, a4, a5, a6⟩ := height half ψ k ε (C₂ * κ) hε hε1 (by positivity) sψ bψ edψ (fun w hw => (pk w hw).1.contDiffWithinAt) fun j hj w hw => (pk w hw).2 j hj
  have t0 : 0 ≤ R + μ ^ 2 / R := by positivity
  have c1 : ε ≤ max (max C₁ (C₃ * C₁)) (C₃ * C₂) * (R + μ ^ 2 / R) := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) t0
  have c2 : C₃ * ε ≤ max (max C₁ (C₃ * C₁)) (C₃ * C₂) * (R + μ ^ 2 / R) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) t0
  have c3 : C₃ * (C₂ * κ) ≤ max (max C₁ (C₃ * C₁)) (C₃ * C₂) * κ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hκ.le
  -- smoothness up to the edge
  have oM : IsOpen {p : ℂ | 13 / 20 < ‖p‖ ∧ ‖p‖ < 37 / 20} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have uM : UniqueDiffOn ℝ (midRing half) := (side_unique half).inter oM
  have cψ := sψ.differentiableOn (by norm_num)
  have mf : MapsTo (fun p => p + ξ p) (midRing half) (unitRing half) := fun p hp => (a2 p hp).1
  have sf : ContDiffOn ℝ 3 (fun p => p + ξ p) (midRing half) := inverse_smooth_within (Q := fun w => w + ψ w) uR uM (contDiffOn_id.add sψ) (fun x hx => by
    have h := (hasFDerivWithinAt_id (𝕜 := ℝ) x (unitRing half)).add (cψ x hx).hasFDerivWithinAt
    have e : fderivWithin ℝ (fun w => w + ψ w) (unitRing half) x = ContinuousLinearMap.id ℝ ℂ + fderivWithin ℝ ψ (unitRing half) x := h.fderivWithin (uR x hx)
    rw [e, add_sub_cancel_left, ← norm_iteratedFDerivWithin_one _ (uR x hx)]
    exact (bψ 1 (by norm_num) x hx).trans (by linarith)) (continuousOn_id.add a1) mf fun p hp => (a2 p hp).2.2.1
  have sk : ContDiffOn ℝ 3 k (unitRing half) := contDiff_snd.comp_contDiffOn ((contDiffOn_infty.mp sG 3).comp ((contDiffOn_id.const_smul R).prodMk sg) mT)
  have sH : ContDiffOn ℝ 3 (fun p => k (p + ξ p)) (midRing half) := sk.comp sf mf
  have bH : ∀ j ≤ 3, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j (fun p => k (p + ξ p)) p‖ ≤ max (max C₁ (C₃ * C₁)) (C₃ * C₂) * κ := fun j hj p hp => (a6 j hj p hp).trans c3
  refine ⟨ξ, fun p => k (p + ξ p), a1, fun p hp => ?_, a3, fun j hj p hp => (a4 j hj p hp).trans c2, sH, bH, within_of_interior (n := 3) uM (side_closure half oM) sH bH⟩
  obtain ⟨h1, h2, h3, h4⟩ := a2 p hp
  rw [eψ] at h3
  have h5 : P (R • (p + ξ p), g (p + ξ p)) = R • p := by
    have := congrArg (fun z : ℂ => R • z) h3
    simpa only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] using this
  refine ⟨h1, mT _ h1, h2.trans c1, Prod.ext h5 rfl, fun x hx hd he => h4 x hx hd ?_⟩
  rw [eψ, show P (R • x, g x) = R • p from he, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]


end Steklov.Realization.Analytic.Jets
