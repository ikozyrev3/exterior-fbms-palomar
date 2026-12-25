module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import SteklovLean.CompactParameterSmoothIntegral

@[expose] public section

/-! **Taylor expansion with a smooth remainder** in one real variable `t`, for a function smooth on `V × (-η, η)`: `g(z, t) = g(z, 0) + t g_t(z, 0) + t² B(z, t)` with `B` smooth on the same set
(`exists_taylor_two`). Used for the auxiliary geodesic flow in lem:nonlinear. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold
set_option autoImplicit false

variable {H W : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **An integral over `[0,1]` of a function smooth near `{p} × [0,1]` is smooth at `p`.** -/
theorem contDiffAt_integral {F : H × ℝ → W} {O : Set (H × ℝ)} (hO : IsOpen O) (hF : ContDiffOn ℝ ∞ F O) {p : H} (hp : ∀ s ∈ Icc (0 : ℝ) 1, (p, s) ∈ O) :
    ContDiffAt ℝ ∞ (fun x => ∫ s in Icc (0 : ℝ) 1, F (x, s)) p := by
  let K : Set (H × ℝ) := {p} ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hKO : K ⊆ O := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩
    rw [show x = p from hx]
    exact hp s hs
  obtain ⟨T, hT, hKT, hTO⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) 𝓘(ℝ, H × ℝ) hK.isClosed hKT
  have cχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have cF : ContDiff ℝ ∞ fun q => χ q • F q := contDiff_iff_contDiffAt.mpr fun q => by
    by_cases hq : q ∈ O
    · exact cχ.contDiffAt.smul (hF.contDiffAt (hO.mem_nhds hq))
    · refine contDiffAt_const (c := (0 : W)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hT.isClosed.isOpen_compl.mem_nhds fun h => hq (hTO h)] with y hy
      rw [h0 y hy, zero_smul]
  refine (SteklovLean.CompactParameterSmoothIntegral.contDiff_integral (isCompact_Icc (a := (0 : ℝ)) (b := 1)) cF).contDiffAt.congr_of_eventuallyEq ?_
  obtain ⟨N, hN, hKN, hN1⟩ := mem_nhdsSet_iff_exists.mp h1
  obtain ⟨U, U', hU, -, hpU, hIU, hUN⟩ := generalized_tube_lemma (isCompact_singleton (x := p)) (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hN hKN
  filter_upwards [hU.mem_nhds (hpU rfl)] with x hx
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have : χ (x, s) = 1 := hN1 (hUN ⟨hx, hIU hs⟩)
  simp only [this, one_smul]

/-- The first-order expansion. -/
theorem exists_taylor_one {V : Set H} (hV : IsOpen V) {η : ℝ} {g : H × ℝ → W} (hg : ContDiffOn ℝ ∞ g (V ×ˢ ball (0 : ℝ) η)) :
    ∃ B : H × ℝ → W, ContDiffOn ℝ ∞ B (V ×ˢ ball (0 : ℝ) η) ∧ (∀ z ∈ V, ∀ t ∈ ball (0 : ℝ) η, g (z, t) = g (z, 0) + t • B (z, t)) ∧
      ∀ z, B (z, 0) = fderiv ℝ g (z, 0) (0, 1) := by
  let U : Set (H × ℝ) := V ×ˢ ball (0 : ℝ) η
  have hU : IsOpen U := hV.prod isOpen_ball
  let G : H × ℝ → W := fun q => fderiv ℝ g q (0, 1)
  have hG : ContDiffOn ℝ ∞ G U := (hg.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  let m : (H × ℝ) × ℝ → H × ℝ := fun q => (q.1.1, q.2 * q.1.2)
  have hm : ContDiff ℝ ∞ m := (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))
  have mem {z : H} (hz : z ∈ V) {t : ℝ} (ht : t ∈ ball (0 : ℝ) η) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (z, s * t) ∈ U := by
    refine ⟨hz, ?_⟩
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt ht
  refine ⟨fun p => ∫ s in Icc (0 : ℝ) 1, G (p.1, s * p.2), fun p hp => ?_, fun z hz t ht => ?_, fun z => ?_⟩
  · exact (contDiffAt_integral (F := fun q => G (m q)) (hU.preimage hm.continuous) (hG.comp hm.contDiffOn fun q hq => hq) fun s hs => mem hp.1 hp.2 hs).contDiffWithinAt
  · have d (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun s => g (z, s * t)) (t • G (z, s * t)) s := by
      have h0 : HasDerivAt (fun s : ℝ => s * t) t s := by simpa using (hasDerivAt_id s).mul_const t
      have h1 : HasDerivAt (fun s : ℝ => (z, s * t)) ((0 : H), t) s := (hasDerivAt_const s z).prodMk h0
      have h2 := ((hg.contDiffAt (hU.mem_nhds (mem hz ht hs))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s h1
      refine h2.congr_deriv ?_
      rw [← map_smul]
      simp
    have c : ContinuousOn (fun s : ℝ => t • G (z, s * t)) (Icc 0 1) :=
      continuousOn_const.smul (hG.continuousOn.comp (by fun_prop) fun s hs => mem hz ht hs)
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s hs => d s (by rwa [uIcc_of_le zero_le_one] at hs))
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one]))
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, integral_smul, one_mul, zero_mul] at e
    change g (z, t) = g (z, 0) + t • ∫ s in Icc (0 : ℝ) 1, G (z, s * t)
    rw [e]
    abel
  · simp [G]

/-- **The second-order expansion with a smooth remainder.** -/
theorem exists_taylor_two {V : Set H} (hV : IsOpen V) {η : ℝ} {g : H × ℝ → W} (hg : ContDiffOn ℝ ∞ g (V ×ˢ ball (0 : ℝ) η)) :
    ∃ B : H × ℝ → W, ContDiffOn ℝ ∞ B (V ×ˢ ball (0 : ℝ) η) ∧ ∀ z ∈ V, ∀ t ∈ ball (0 : ℝ) η, g (z, t) = g (z, 0) + t • fderiv ℝ g (z, 0) (0, 1) + t ^ 2 • B (z, t) := by
  obtain ⟨B₁, h1, h2, h3⟩ := exists_taylor_one hV hg
  obtain ⟨B₂, k1, k2, -⟩ := exists_taylor_one hV h1
  refine ⟨B₂, k1, fun z hz t ht => ?_⟩
  rw [h2 z hz t ht, k2 z hz t ht, h3 z, smul_add, smul_smul, ← sq, add_assoc]


end Steklov.Realization.Nonlinear
