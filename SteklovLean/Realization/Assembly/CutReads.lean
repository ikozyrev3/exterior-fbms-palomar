module

public import SteklovLean.Realization.Assembly.CutLink
public import SteklovLean.Realization.Assembly.NeckReads

@[expose] public section

/-! **The height of `X_M` on the surface, at the points of the cuts.** `cut_reads`: at a point of a cut the height is read by the chart `Zc` across the cut. The chart is an immersion because the sheet is one; the gradient bound and the Neumann condition come from the side of the neck. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology NNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_70371645_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- An injective derivative in the plane has a positive lower bound. -/
theorem exists_lower {A : Pl →L[ℝ] ExteriorAmbient} (inj : Injective A) : ∃ r : ℝ, 0 < r ∧ ∀ v, r * ‖v‖ ≤ ‖A v‖ := by
  obtain ⟨K, K0, hK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr inj)
  have K0' : (0 : ℝ) < K := K0
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr K0', fun v => ?_⟩
  have := hK.le_mul_dist v 0
  rw [map_zero, dist_zero_right, dist_zero_right] at this
  rw [inv_mul_le_iff₀ K0']
  exact this

/-- **The points of the cuts.** `K` is the plane or the closed strip, `u` the height in the coordinates of the cut. -/
theorem cut_reads {M : Set ExteriorAmbient} {w : ExteriorAmbient → ℝ} {N X Zc : Pl → ExteriorAmbient} {g m : Pl → Pl} {DN DX EX K : Set Pl} {φ : ℝ} (L : CutLink M N X Zc g m DN DX K (0, φ)) (cK : Convex ℝ K)
    (fatL : (interior (K ∩ {x | x.1 ≤ 0})).Nonempty) (fatR : (interior (K ∩ {x | 0 ≤ x.1})).Nonempty) {E₀ : Pl → ExteriorAmbient} (sE : ContDiffAt ℝ 2 E₀ (0, φ)) (eE : Zc =ᶠ[𝓝[K] ((0, φ) : Pl)] E₀)
    -- the sheet
    {rX : ℝ} (hrX : 0 < rX) (sub : DX ⊆ EX) (chX : EdgeChart M EX (1, 0) rX X (m (0, φ))) {m' : Pl →L[ℝ] Pl} (dm : HasFDerivAt m m' (0, φ)) (im : Injective m')
    -- the neck
    {S r ε : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) (hε : |ε| = 1) (sD : DN ⊆ {q | |q.1| ≤ S}) (hr : 0 < r) (chN : EdgeChart M DN (0, 1) r N (g (0, φ))) {g' : Pl →L[ℝ] Pl} (dg : HasFDerivWithinAt g g' K (0, φ)) (g1 : g' (0, 1) = (0, 1))
    (nm : ‖N (g (0, φ))‖ = 1 → Jets.heightJet hS.le U 2 (g (0, φ)) = 0)
    -- the height
    {u : Pl → ℝ} (su : ContDiffWithinAt ℝ 2 u K (0, φ)) (wu : ∀ᶠ x in 𝓝[K] ((0, φ) : Pl), w (Zc x) = u x) (uU : ∀ x : Pl, x.1 ≤ 0 → u x = ε * Jets.heightJet hS.le U 0 (g x)) :
    ReadsHeight M w K Zc (2 * ‖U‖ / r) (0, 1) (0, φ) := by
  let p : Pl := (0, φ)
  let A : Set Pl := K ∩ {x | x.1 ≤ 0}
  let B : Set Pl := K ∩ {x | 0 ≤ x.1}
  have pA : p ∈ A := ⟨L.mem, le_refl (0 : ℝ)⟩
  have pB : p ∈ B := ⟨L.mem, le_refl (0 : ℝ)⟩
  have cA : Convex ℝ A := cK.inter (convex_halfSpace_le (LinearMap.isLinear (LinearMap.fst ℝ ℝ ℝ)) _)
  have cB : Convex ℝ B := cK.inter (convex_halfSpace_ge (LinearMap.isLinear (LinearMap.fst ℝ ℝ ℝ)) _)
  have uA : UniqueDiffWithinAt ℝ A p := uniqueDiffOn_convex cA fatL p pA
  have uB : UniqueDiffWithinAt ℝ B p := uniqueDiffOn_convex cB fatR p pB
  have uK : UniqueDiffWithinAt ℝ K p := uA.mono inter_subset_left
  have nA : 𝓝[A] p ≤ 𝓝[K] p := nhdsWithin_mono _ inter_subset_left
  have nB : 𝓝[B] p ≤ 𝓝[K] p := nhdsWithin_mono _ inter_subset_left
  have dE := (sE.differentiableAt (by norm_num)).hasFDerivAt
  have e0 : Zc p = E₀ p := eE.self_of_nhdsWithin L.mem
  -- the side of the sheet
  obtain ⟨Ex, sx, ex, lowx, -⟩ := chX.extends_
  have injx := edge_injective hrX lowx
  have tm : Tendsto m (𝓝[B] p) (𝓝[EX] (m p)) := tendsto_nhdsWithin_iff.mpr ⟨dm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
    filter_upwards [nB L.right, self_mem_nhdsWithin] with x h1 h2 using sub (h1.mpr h2.2)⟩
  have ebx : E₀ =ᶠ[𝓝[B] p] fun x => Ex (m x) := by
    filter_upwards [nB eE, nB L.sheet, tm.eventually ex] with x h1 h2 h3
    rw [← h1, ← h2, h3]
  have fx : fderiv ℝ E₀ p = (fderiv ℝ Ex (m p)).comp m' :=
    uB.eq dE.hasFDerivWithinAt (((HasFDerivAt.comp p (sx.differentiableAt (by norm_num)).hasFDerivAt dm).hasFDerivWithinAt).congr_of_eventuallyEq ebx (ebx.self_of_nhdsWithin pB))
  have inj : Injective (fderiv ℝ E₀ p) := by rw [fx]; exact injx.comp im
  obtain ⟨r', r0, low⟩ := exists_lower inj
  -- the side of the neck
  obtain ⟨En, sn, en, lown, rad⟩ := chN.extends_
  have dgA : HasFDerivWithinAt g g' A p := dg.mono inter_subset_left
  have tg : Tendsto g (𝓝[A] p) (𝓝[DN] (g p)) := tendsto_nhdsWithin_iff.mpr ⟨dgA.continuousWithinAt.tendsto, by
    filter_upwards [nA L.left, self_mem_nhdsWithin] with x h1 h2 using h1.mpr h2.2⟩
  have ean : E₀ =ᶠ[𝓝[A] p] fun x => En (g x) := by
    filter_upwards [nA eE, nA L.neck, tg.eventually en] with x h1 h2 h3
    rw [← h1, ← h2, h3]
  have dn := (sn.differentiableAt (by norm_num)).hasFDerivAt
  have fn : fderiv ℝ E₀ p = (fderiv ℝ En (g p)).comp g' :=
    uA.eq dE.hasFDerivWithinAt ((dn.comp_hasFDerivWithinAt p dgA).congr_of_eventuallyEq ean (ean.self_of_nhdsWithin pA))
  have dU := (heightJet_gradient_closed hS U (sD chN.mem)).mono sD
  have du := (su.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have fu : fderivWithin ℝ u K p = (ε • realCoordinateDifferential (Jets.heightJet hS.le U 1 (g p)) (Jets.heightJet hS.le U 2 (g p))).comp g' := by
    refine uA.eq (du.mono inter_subset_left) (((dU.const_mul ε).comp_of_tendsto p dgA tg).congr_of_eventuallyEq ?_ (uU p (le_refl (0 : ℝ))))
    filter_upwards [self_mem_nhdsWithin] with x hx using uU x hx.2
  have ne : N (g p) = En (g p) := en.self_of_nhdsWithin chN.mem
  have NZ : N (g p) = Zc p := L.neck.self_of_nhdsWithin L.mem
  -- the chart across the cut
  have ch : EdgeChart M K (0, 1) r' Zc p := by
    refine ⟨L.mem, ?_, E₀, sE, eE, low, fun n => ?_⟩
    · have a1 : ∀ᶠ x in 𝓝[K] p, g x ∈ DN → N (g x) ∈ M := by
        have := L.contG.tendsto.eventually (mem_nhdsWithin_iff_eventually.mp L.intoN)
        filter_upwards [this] with x h1 h2 using h1 h2
      have a2 : ∀ᶠ x in 𝓝[K] p, m x ∈ DX → X (m x) ∈ M := by
        have := L.contM.tendsto.eventually (mem_nhdsWithin_iff_eventually.mp L.intoX)
        filter_upwards [this] with x h1 h2 using h1 h2
      filter_upwards [a1, a2, L.neck, L.sheet, L.left, L.right] with x h1 h2 h3 h4 h5 h6
      rcases le_total x.1 0 with q | q
      · rw [← h3]; exact h1 (h5.mpr q)
      · rw [← h4]; exact h2 (h6.mpr q)
    · rw [← e0, ← NZ, ne] at n
      obtain ⟨l, l0, hl⟩ := rad n
      refine ⟨l, l0, ?_⟩
      rw [fn, ContinuousLinearMap.comp_apply, g1, hl, ← ne, NZ, e0]
  have fZ : HasFDerivWithinAt Zc ((fderiv ℝ En (g p)).comp g') K p := by rw [← fn]; exact dE.hasFDerivWithinAt.congr_of_eventuallyEq eE e0
  refine .of_covers ch r0 uK L.covers wu su (grad_of_change uK fZ (by rw [← fu]; exact du) fun v => ?_) fun n => ?_
  · rw [ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, hε, one_mul]
    refine (heightJet_slope hS.le U _ v).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact lown v) (by positivity)
  · rw [fu, ContinuousLinearMap.comp_apply, g1, ContinuousLinearMap.smul_apply, realCoordinateDifferential_apply, nm (by rw [NZ]; exact n)]
    simp


end Steklov.Realization.Nonlinear
