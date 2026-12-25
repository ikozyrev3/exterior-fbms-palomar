module

public import SteklovLean.Realization.Analytic.EdgeLimits
public import SteklovLean.Realization.Finite.UniformAuxiliaryChart
public import SteklovLean.Realization.Nonlinear.NormalJet

@[expose] public section

/-! **The curvature equation determines the second normal derivative.** Two heights with the same jet of order one and the same second derivatives in the directions containing `(0,1)`, whose auxiliary graphs have the same mean curvature,
have the same jet of order two. This is the nonlinear form of the last step in the proof of thm:actualinverse. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets

set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The jet of order two of `q ↦ K (q, u q)`. -/
theorem graph_jets {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Pl × ℝ → W} {u : Pl → ℝ} {p : Pl} (hK : ContDiffAt ℝ 2 K (p, u p)) (hu : ContDiffAt ℝ 2 u p) :
    (∀ v, fderiv ℝ (fun q => K (q, u q)) p v = fderiv ℝ K (p, u p) (v, fderiv ℝ u p v)) ∧
    ∀ a v, fderiv ℝ (fderiv ℝ fun q => K (q, u q)) p a v = fderiv ℝ (fderiv ℝ K) (p, u p) (a, fderiv ℝ u p a) (v, fderiv ℝ u p v) + fderiv ℝ (fderiv ℝ u) p a v • fderiv ℝ K (p, u p) (0, 1) := by
  have dJ {q : Pl} (h : ContDiffAt ℝ 2 u q) : HasFDerivAt (fun q : Pl => (q, u q)) ((ContinuousLinearMap.id ℝ Pl).prod (fderiv ℝ u q)) q := (hasFDerivAt_id q).prodMk (h.differentiableAt (by norm_num)).hasFDerivAt
  have cJ : ContinuousAt (fun q : Pl => (q, u q)) p := (dJ hu).continuousAt
  have ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 u q ∧ ContDiffAt ℝ 2 K (q, u q) := (hu.eventually (by simp)).and (cJ.eventually (hK.eventually (by simp)))
  have d1 {q : Pl} (h : ContDiffAt ℝ 2 u q ∧ ContDiffAt ℝ 2 K (q, u q)) : fderiv ℝ (fun q => K (q, u q)) q = (fderiv ℝ K (q, u q)).comp ((ContinuousLinearMap.id ℝ Pl).prod (fderiv ℝ u q)) :=
    ((h.2.differentiableAt (by norm_num)).hasFDerivAt.comp q (dJ h.1)).fderiv
  refine ⟨fun v => by rw [d1 ev.self_of_nhds]; rfl, fun a v => ?_⟩
  have s1 : HasFDerivAt (fderiv ℝ fun q => K (q, u q)) (fderiv ℝ (fderiv ℝ fun q => K (q, u q)) p) p := by
    have c : ContDiffAt ℝ 2 (fun q => K (q, u q)) p := ContDiffAt.comp p (g := K) hK (contDiffAt_id.prodMk hu)
    exact ((c.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have s2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p := ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have s3 : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) (p, u p)) (p, u p) := ((hK.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have r1 := s1.clm_apply (hasFDerivAt_const v p)
  have r2 : HasFDerivAt (fun q => ((v, fderiv ℝ u q v) : Pl × ℝ)) ((0 : Pl →L[ℝ] Pl).prod ((fderiv ℝ (fderiv ℝ u) p).flip v)) p := by
    have q := s2.clm_apply (hasFDerivAt_const v p)
    exact (hasFDerivAt_const v p).prodMk (by simpa using q)
  have r3 := (s3.comp p (dJ hu)).clm_apply r2
  have e : (fun q => fderiv ℝ (fun q => K (q, u q)) q v) =ᶠ[𝓝 p] fun q => (fderiv ℝ K ∘ fun q => (q, u q)) q (v, fderiv ℝ u q v) := ev.mono fun q hq => congrArg (fun T : Pl →L[ℝ] W => T v) (d1 hq)
  have k := congrArg (fun T : Pl →L[ℝ] W => T a) (r1.unique (r3.congr_of_eventuallyEq e))
  have l0 (t : ℝ) : ((0 : Pl), t) = t • ((0 : Pl), (1 : ℝ)) := by simp
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply, zero_apply, map_zero, zero_add, Function.comp_apply, ContinuousLinearMap.id_apply] at k
  rw [k, l0 (fderiv ℝ (fderiv ℝ u) p a v), map_smul, add_comm]

/-- **The mean curvature is affine in the second derivative `X₁₁`**, with the factor `g¹¹ ⟨·, n⟩`. -/
theorem mean_second {A B : Pl → ExteriorAmbient} {p : Pl} (inj : Injective (fderiv ℝ A p)) (h1 : fderiv ℝ A p = fderiv ℝ B p) (h2 : fderiv ℝ (fderiv ℝ A) p (0, 1) = fderiv ℝ (fderiv ℝ B) p (0, 1)) {t : ℝ} {b : ExteriorAmbient}
    (h3 : fderiv ℝ (fderiv ℝ A) p (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ B) p (1, 0) (1, 0) + t • b) (hb : ∀ v, fderiv ℝ A p v ≠ b) (h : mean (surfaceEntries A p) = mean (surfaceEntries B p)) : t = 0 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := vec_chart A p
  obtain ⟨b0, b1, b2, b3, b4⟩ := vec_chart B p
  have v0 : vec (surfaceEntries A p) 0 = vec (surfaceEntries B p) 0 := by rw [a0, b0, h1]
  have v1 : vec (surfaceEntries A p) 1 = vec (surfaceEntries B p) 1 := by rw [a1, b1, h1]
  have v3 : vec (surfaceEntries A p) 3 = vec (surfaceEntries B p) 3 := by rw [a3, b3, h2]
  have v4 : vec (surfaceEntries A p) 4 = vec (surfaceEntries B p) 4 := by rw [a4, b4, h2]
  have g0 := gdet_chart_pos inj
  have d (i k : Fin 5) (hi : vec (surfaceEntries A p) i = vec (surfaceEntries B p) i) (hk : vec (surfaceEntries A p) k = vec (surfaceEntries B p) k) : dot (surfaceEntries A p) i k = dot (surfaceEntries B p) i k := by rw [dot_eq, dot_eq, hi, hk]
  have eg : gdet (surfaceEntries A p) = gdet (surfaceEntries B p) := by simp only [gdet, d 0 0 v0 v0, d 1 1 v1 v1, d 0 1 v0 v1]
  have e1 : i11 (surfaceEntries A p) = i11 (surfaceEntries B p) := by simp only [i11, eg, d 1 1 v1 v1]
  have e2 : i12 (surfaceEntries A p) = i12 (surfaceEntries B p) := by simp only [i12, eg, d 0 1 v0 v1]
  have e3 : i22 (surfaceEntries A p) = i22 (surfaceEntries B p) := by simp only [i22, eg, d 0 0 v0 v0]
  have s (i : Fin 5) (hi : vec (surfaceEntries A p) i = vec (surfaceEntries B p) i) : sff (surfaceEntries A p) i = sff (surfaceEntries B p) i := by rw [sff, sff, trip_eq, trip_eq, eg, hi, v0, v1]
  have c0 : ⟪b, crossOf (fderiv ℝ A p)⟫ ≠ 0 := fun z => by
    have n1 := unitCross_norm inj
    obtain ⟨v, hv⟩ := tangent_of_orthogonal inj n1 (fun v => by rw [real_inner_comm]; exact unitCross_orthogonal _ v) (w := b) (by rw [real_inner_comm, unitCross, real_inner_smul_right, z, mul_zero])
    exact hb v hv
  have t2 : trip (surfaceEntries A p) 2 = trip (surfaceEntries B p) 2 + t * ⟪b, crossOf (fderiv ℝ A p)⟫ := by
    rw [trip_eq, trip_eq, ← v0, ← v1, a0, a1, a2, b2, h3, ← crossOf_sp, ← crossOf_sp, inner_add_left, real_inner_smul_left]
  rw [mean, mean, s 3 v3, s 4 v4, e1, e2, e3] at h
  have k : i11 (surfaceEntries B p) * sff (surfaceEntries A p) 2 = i11 (surfaceEntries B p) * sff (surfaceEntries B p) 2 := by linarith
  have ip : 0 < i11 (surfaceEntries B p) := e1 ▸ Analytic.Jets.i11_pos g0
  have k2 := mul_left_cancel₀ ip.ne' k
  rw [sff, sff, eg] at k2
  have q0 : (Real.sqrt (gdet (surfaceEntries B p)))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (eg ▸ g0)).ne'
  have k3 := mul_right_cancel₀ q0 k2
  rw [t2] at k3
  exact (mul_eq_zero.mp (by linarith : t * ⟪b, crossOf (fderiv ℝ A p)⟫ = 0)).resolve_right c0


end Steklov.Realization.Nonlinear
