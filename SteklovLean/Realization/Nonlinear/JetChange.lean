module

public import SteklovLean.Realization.Analytic.ReparametrizedPatch
public import SteklovLean.Realization.Nonlinear.ChartEstimate

@[expose] public section

/-! **Jets of a height in two charts**, for lem:nonlinear. The 2-jet of `u ∘ ψ` is the image of the 2-jet of `u` under a linear map `jetMap (vjet ψ)`, invertible where the Jacobian of `ψ` is not zero.
So Hölder bounds of the jets of `w = u ∘ ψ` give Hölder bounds of the jets of `u`, taken along `ψ` (`exists_jet_transfer`). -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Filter Set Metric
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 4
local notation "J" => Fin 6 → ℝ

/-- The change of jets with the jet `c` of the change of coordinates. -/
def jetMap (c : Fin 6 → ℝ × ℝ) : J →L[ℝ] J := LinearMap.toContinuousLinearMap
  { toFun := fun a => ![a 0, (c 1).1 * a 1 + (c 1).2 * a 2, (c 2).1 * a 1 + (c 2).2 * a 2,
      (c 1).1 * (c 1).1 * a 3 + ((c 1).1 * (c 1).2 + (c 1).2 * (c 1).1) * a 4 + (c 1).2 * (c 1).2 * a 5 + ((c 3).1 * a 1 + (c 3).2 * a 2),
      (c 2).1 * (c 1).1 * a 3 + ((c 2).1 * (c 1).2 + (c 2).2 * (c 1).1) * a 4 + (c 2).2 * (c 1).2 * a 5 + ((c 4).1 * a 1 + (c 4).2 * a 2),
      (c 2).1 * (c 2).1 * a 3 + ((c 2).1 * (c 2).2 + (c 2).2 * (c 2).1) * a 4 + (c 2).2 * (c 2).2 * a 5 + ((c 5).1 * a 1 + (c 5).2 * a 2)]
    map_add' := fun a b => by ext m; fin_cases m <;> simp <;> ring
    map_smul' := fun s a => by ext m; fin_cases m <;> simp <;> ring }

def jetDet (c : Fin 6 → ℝ × ℝ) : ℝ := (c 1).1 * (c 2).2 - (c 1).2 * (c 2).1

theorem jetMap_contDiff : ContDiff ℝ ∞ jetMap := by
  refine contDiff_clm_apply_iff.mpr fun a => contDiff_pi.mpr fun m => ?_
  fin_cases m <;> simp only [jetMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk] <;> simp <;> fun_prop

theorem jetMap_injective {c : Fin 6 → ℝ × ℝ} (h : jetDet c ≠ 0) : Function.Injective (jetMap c) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  have e (m : Fin 6) := congrFun ha m
  have e0 : a 0 = 0 := e 0
  have e1 : (c 1).1 * a 1 + (c 1).2 * a 2 = 0 := e 1
  have e2 : (c 2).1 * a 1 + (c 2).2 * a 2 = 0 := e 2
  have z1 : a 1 = 0 := (mul_eq_zero.mp (show jetDet c * a 1 = 0 by unfold jetDet; linear_combination (c 2).2 * e1 - (c 1).2 * e2)).resolve_left h
  have z2 : a 2 = 0 := (mul_eq_zero.mp (show jetDet c * a 2 = 0 by unfold jetDet; linear_combination (c 1).1 * e2 - (c 2).1 * e1)).resolve_left h
  have e3 : (c 1).1 * (c 1).1 * a 3 + ((c 1).1 * (c 1).2 + (c 1).2 * (c 1).1) * a 4 + (c 1).2 * (c 1).2 * a 5 + ((c 3).1 * a 1 + (c 3).2 * a 2) = 0 := e 3
  have e4 : (c 2).1 * (c 1).1 * a 3 + ((c 2).1 * (c 1).2 + (c 2).2 * (c 1).1) * a 4 + (c 2).2 * (c 1).2 * a 5 + ((c 4).1 * a 1 + (c 4).2 * a 2) = 0 := e 4
  have e5 : (c 2).1 * (c 2).1 * a 3 + ((c 2).1 * (c 2).2 + (c 2).2 * (c 2).1) * a 4 + (c 2).2 * (c 2).2 * a 5 + ((c 5).1 * a 1 + (c 5).2 * a 2) = 0 := e 5
  rw [z1, z2, mul_zero, mul_zero, add_zero, add_zero] at e3 e4 e5
  have h2 : jetDet c ^ 2 ≠ 0 := pow_ne_zero 2 h
  have z3 : a 3 = 0 := (mul_eq_zero.mp (show jetDet c ^ 2 * a 3 = 0 by
    unfold jetDet; linear_combination (c 2).2 ^ 2 * e3 - 2 * (c 1).2 * (c 2).2 * e4 + (c 1).2 ^ 2 * e5)).resolve_left h2
  have z4 : a 4 = 0 := (mul_eq_zero.mp (show jetDet c ^ 2 * a 4 = 0 by
    unfold jetDet; linear_combination -(c 2).1 * (c 2).2 * e3 + ((c 1).1 * (c 2).2 + (c 1).2 * (c 2).1) * e4 - (c 1).1 * (c 1).2 * e5)).resolve_left h2
  have z5 : a 5 = 0 := (mul_eq_zero.mp (show jetDet c ^ 2 * a 5 = 0 by
    unfold jetDet; linear_combination (c 2).1 ^ 2 * e3 - 2 * (c 1).1 * (c 2).1 * e4 + (c 1).1 ^ 2 * e5)).resolve_left h2
  funext m
  fin_cases m
  exacts [e0, z1, z2, z3, z4, z5]

/-- `jetMap c` as an equivalence. -/
def jetEquiv {c : Fin 6 → ℝ × ℝ} (h : jetDet c ≠ 0) : J ≃L[ℝ] J :=
  (LinearEquiv.ofInjectiveEndo (jetMap c : J →ₗ[ℝ] J) (jetMap_injective h)).toContinuousLinearEquiv

theorem jetEquiv_coe {c : Fin 6 → ℝ × ℝ} (h : jetDet c ≠ 0) : (jetEquiv h : J →L[ℝ] J) = jetMap c := by ext a m; rfl

/-- The inverse change of jets. -/
def jetInv (c : Fin 6 → ℝ × ℝ) : J →L[ℝ] J := (jetMap c).inverse

theorem jetInv_apply {c : Fin 6 → ℝ × ℝ} (h : jetDet c ≠ 0) (a : J) : jetInv c (jetMap c a) = a := by
  unfold jetInv
  rw [← jetEquiv_coe h, ContinuousLinearMap.inverse_equiv]
  exact (jetEquiv h).symm_apply_apply a

theorem jetInv_contDiffOn : ContDiffOn ℝ ∞ jetInv {c | jetDet c ≠ 0} := fun c hc => by
  have h : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (jetMap c) := by
    rw [← jetEquiv_coe hc]; exact contDiffAt_map_inverse _
  exact (h.comp c jetMap_contDiff.contDiffAt).contDiffWithinAt

/-- **The 2-jet of a composition.** -/
theorem vjet_comp_height {u : ℝ × ℝ → ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u (ψ p)) (hψ : ContDiffAt ℝ 2 ψ p) :
    vjet (fun q => u (ψ q)) p = jetMap (vjet ψ p) (vjet u (ψ p)) := by
  have e (w : ℝ × ℝ) : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun q => u (ψ q)) q w = fderiv ℝ u (ψ q) (fderiv ℝ ψ q w) := by
    filter_upwards [hψ.continuousAt.eventually (eventually_hasFDerivAt hu), eventually_hasFDerivAt hψ] with q h1 h2
    have h3 : fderiv ℝ (fun q => u (ψ q)) q = _ := (h1.comp q h2).fderiv
    rw [h3]
    rfl
  have e2 (v w : ℝ × ℝ) : fderiv ℝ (fderiv ℝ fun q => u (ψ q)) p v w =
      fderiv ℝ (fderiv ℝ u) (ψ p) (fderiv ℝ ψ p v) (fderiv ℝ ψ p w) + fderiv ℝ u (ψ p) (fderiv ℝ (fderiv ℝ ψ) p v w) := by
    have h3 := (second_hasFDerivAt hψ).clm_apply (hasFDerivAt_const w p)
    have h4 := ((second_hasFDerivAt hu).comp p (eventually_hasFDerivAt hψ).self_of_nhds).clm_apply h3
    have h5 := (second_hasFDerivAt (ContDiffAt.comp p (g := u) hu hψ)).clm_apply (hasFDerivAt_const w p)
    have h6 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) ((h4.congr_of_eventuallyEq (e w)).unique h5)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add, Function.comp_apply] at h6
    rw [add_comm]
    exact h6.symm
  have sy : fderiv ℝ (fderiv ℝ u) (ψ p) (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ u) (ψ p) (0, 1) (1, 0) := (hu.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  have b (w : ℝ × ℝ) : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have L (w : ℝ × ℝ) : fderiv ℝ u (ψ p) w = w.1 * vjet u (ψ p) 1 + w.2 * vjet u (ψ p) 2 := by
    conv_lhs => rw [b w]
    rw [map_add, map_smul, map_smul]
    rfl
  have Q (w z : ℝ × ℝ) : fderiv ℝ (fderiv ℝ u) (ψ p) w z = w.1 * z.1 * vjet u (ψ p) 3 + (w.1 * z.2 + w.2 * z.1) * vjet u (ψ p) 4 + w.2 * z.2 * vjet u (ψ p) 5 := by
    change _ = w.1 * z.1 * fderiv ℝ (fderiv ℝ u) (ψ p) (1, 0) (1, 0) + (w.1 * z.2 + w.2 * z.1) * fderiv ℝ (fderiv ℝ u) (ψ p) (0, 1) (1, 0) + w.2 * z.2 * fderiv ℝ (fderiv ℝ u) (ψ p) (0, 1) (0, 1)
    conv_lhs => rw [b w, b z]
    simp only [map_add, map_smul, add_apply, smul_apply, sy, smul_eq_mul]
    ring
  funext m
  fin_cases m
  · rfl
  · exact (e (1, 0)).self_of_nhds.trans (L _)
  · exact (e (0, 1)).self_of_nhds.trans (L _)
  · exact (e2 (1, 0) (1, 0)).trans (congrArg₂ (· + ·) (Q _ _) (L _))
  · exact (e2 (0, 1) (1, 0)).trans (congrArg₂ (· + ·) (Q _ _) (L _))
  · exact (e2 (0, 1) (0, 1)).trans (congrArg₂ (· + ·) (Q _ _) (L _))

/-- **Transfer of the jets.** The constant depends only on the bound `M` of the 2-jet of `ψ` with its increments and on the lower bound `d` of the Jacobian. -/
theorem exists_jet_transfer {M d : ℝ} (hM : 0 ≤ M) (hd : 0 < d) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → ℝ × ℝ), (∀ x y, 0 ≤ h x y) →
    VB D h M (vjet ψ) → (∀ p ∈ D, d ≤ planeJac ψ p) → ∀ (a : ℝ × ℝ → J) (m : ℝ), VB D h m a → VB D h (K * m) fun p => jetInv (vjet ψ p) (a p) := by
  have dc : Continuous jetDet := by unfold jetDet; fun_prop
  let A : Set (Fin 6 → ℝ × ℝ) := closedBall 0 M ∩ {c | d ≤ jetDet c}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const dc)
  obtain ⟨K, hK, n, l⟩ := exists_bound_lipschitz (isOpen_ne_fun dc continuous_const) (jetInv_contDiffOn.of_le (by simp)) hA fun c hc => (hd.trans_le hc.2).ne'
  refine ⟨1 + K + K * M, by nlinarith [mul_nonneg hK hM], fun D h ψ hh hψ hJ a m ha => ?_⟩
  have mem (p) (hp : p ∈ D) : vjet ψ p ∈ A := ⟨mem_closedBall_zero_iff.mpr (hψ.bound p hp), hJ p hp⟩
  have KM := mul_nonneg hK hM
  refine ⟨fun p hp => ?_, fun p hp q hq => ?_⟩
  · have m0 : 0 ≤ m := (norm_nonneg _).trans (ha.bound p hp)
    have := ((jetInv (vjet ψ p)).le_opNorm (a p)).trans (mul_le_mul (n _ (mem p hp)) (ha.bound p hp) (norm_nonneg _) hK)
    nlinarith [mul_nonneg KM m0]
  · have m0 : 0 ≤ m := (norm_nonneg _).trans (ha.bound p hp)
    have s : jetInv (vjet ψ p) (a p) - jetInv (vjet ψ q) (a q) = (jetInv (vjet ψ p) - jetInv (vjet ψ q)) (a p) + jetInv (vjet ψ q) (a p - a q) := by
      rw [sub_apply, map_sub]; abel
    have h1 : ‖(jetInv (vjet ψ p) - jetInv (vjet ψ q)) (a p)‖ ≤ K * (M * h p q) * m :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((l _ (mem p hp) _ (mem q hq)).trans (mul_le_mul_of_nonneg_left (hψ.incr p hp q hq) hK)) (ha.bound p hp) (norm_nonneg _)
        (mul_nonneg hK (mul_nonneg hM (hh p q))))
    have h2 : ‖jetInv (vjet ψ q) (a p - a q)‖ ≤ K * (m * h p q) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (n _ (mem q hq)) (ha.incr p hp q hq) (norm_nonneg _) hK)
    rw [s]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    nlinarith [mul_nonneg m0 (hh p q)]


end Steklov.Realization.Nonlinear
