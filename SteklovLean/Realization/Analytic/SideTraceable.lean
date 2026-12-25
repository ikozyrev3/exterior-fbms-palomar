module

public import SteklovLean.Realization.Analytic.CircleTestData
public import SteklovLean.Realization.Analytic.MixedHoleTraces

@[expose] public section

/-! Fields that are `C¹` up to a cut: superpositions, fields regular across the cut, and fields with a `C²` patch bound in
log-polar coordinates up to the cut. -/

noncomputable section
open scoped NNReal Topology
open Set Filter
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_26692dc9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `u` and its radial derivative extend continuously to the cut of radius `Sh` on the side `σ`; the extension of `u` is `u`. -/
def SideTraceable (a t0 c σ Sh : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ᶠ S0 in 𝓝[>] Sh, ∃ D, HasSideTraces a t0 c σ Sh S0 u (fun z => u (sidePoint t0 c σ z)) D

section
variable {a t0 c σ Sh S0 : ℝ} {u v U D : ℝ × ℝ → ℝ}

theorem HasSideTraces.traceable (h : HasSideTraces a t0 c σ Sh S0 u (fun z => u (sidePoint t0 c σ z)) D) (hS : Sh < S0) :
    SideTraceable a t0 c σ Sh u := by
  filter_upwards [Ioo_mem_nhdsGT hS] with S1 h1
  exact ⟨D, h.mono h1.2.le⟩

theorem SideTraceable.combination (b : ℝ) (hu : SideTraceable a t0 c σ Sh u) (hv : SideTraceable a t0 c σ Sh v) (hS : Sh < S0)
    (hr : ∀ z ∈ halfAnnulus Sh S0, Sh < √(z.1 ^ 2 + z.2 ^ 2) → a ≤ (sidePoint t0 c σ z).1 ∧
      RegularAt a u (sidePoint t0 c σ z) ∧ RegularAt a v (sidePoint t0 c σ z)) :
    SideTraceable a t0 c σ Sh fun q => b * u q + v q := by
  filter_upwards [hu, hv, Ioo_mem_nhdsGT hS] with S1 h1 h2 h3
  obtain ⟨D, h1⟩ := h1
  obtain ⟨E, h2⟩ := h2
  refine ⟨fun z => b * D z + E z, (continuousOn_const.mul h1.value_cont).add h2.value_cont,
    (continuousOn_const.mul h1.radial_cont).add h2.radial_cont, fun _ _ _ => rfl, fun z hz hzr => ?_⟩
  obtain ⟨hp, r1, r2⟩ := hr z ⟨hz.1, hz.2.1, hz.2.2.trans h3.2.le⟩ hzr
  have l1 := r1.lines.self_of_nhdsWithin hp
  have l2 := r2.lines.self_of_nhdsWithin hp
  rw [h1.radial_eq z hz hzr, h2.radial_eq z hz hzr]
  unfold sideRadial
  rw [radialD_combination hp b l1.1 l2.1, angularD_combination b l1.2 l2.2]
  ring

theorem sideTraceable_zero : SideTraceable a t0 c σ Sh fun _ => 0 := by
  refine Eventually.of_forall fun S0 => ⟨fun _ => 0, continuousOn_const, continuousOn_const, fun _ _ _ => rfl, fun z _ _ => ?_⟩
  simp [sideRadial, radialD, angularD]

/-- Regularity at an interior point, or at a boundary point across which the field is `C²`. -/
theorem regularAt_of_contDiffAt' {p : ℝ × ℝ} (hp : a ≤ p.1) (hu : ContDiffAt ℝ 2 u p) : RegularAt a u p := by
  have h := regularAt_sub_jet (α := 0) (U := (0 : FilledC2HolderJet a 0)) (v := fun _ => 0) hp hu (fun _ _ => rfl)
    (fun _ _ => contDiffAt_const)
  simpa only [sub_zero] using h

/-- **A field with a patch bound up to the cut of a full hole is `C¹` up to the cut**, on both sides. -/
theorem sideTraceable_of_polar {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {k R κ M : ℝ} (hk : 0 < k) (hR : 0 < R) (hκ : R < κ)
    (ha : a + κ / k ≤ t0) (h : PatchC2Bound α (fullLiftAnnulus k R κ) (fun z => u (centrePolar t0 c z)) M)
    (hreg : ∀ w : ℝ × ℝ, R / k < √(w.1 ^ 2 + w.2 ^ 2) → √(w.1 ^ 2 + w.2 ^ 2) ≤ κ / k → ContDiffAt ℝ 2 u (t0 + w.1, c + w.2))
    (hσ : σ = 1 ∨ σ = -1) : SideTraceable a t0 c σ (R / k) u := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  let P : ℝ × ℝ → ℝ × ℝ := fun q => (t0 + σ * (q.1 - t0), q.2)
  have hP (z : ℝ × ℝ) : P (t0 + z.1, c + z.2) = sidePoint t0 c σ z := by
    change (t0 + σ * (t0 + z.1 - t0), c + z.2) = (t0 + σ * z.1, c + z.2)
    rw [add_sub_cancel_left]
  have hPc : ContDiff ℝ 2 P := by
    unfold P
    fun_prop
  let b : ℝ × ℝ := (0, (1 - σ) / 2 * Real.pi)
  have hpolar (z : ℝ × ℝ) : u (P (centrePolar t0 c z)) = u (centrePolar t0 c (axisAffine b (1, σ) z)) := by
    have e1 := sideAngle_cos hσ z.2
    have e2 := sideAngle_sin hσ z.2
    unfold sideAngle at e1 e2
    refine congrArg u ?_
    simp only [P, centrePolar, axisAffine, b, zero_add, one_mul, e1, e2]
    refine Prod.ext ?_ rfl
    simp only
    ring
  have hpatch : PatchC2Bound α (liftAnnulus k R κ) (fun z => u (P (centrePolar t0 c z))) (1 ^ 3 * max M 0) := by
    refine ((h.mono (le_max_left M 0)).comp_axisAffine hα1 (le_max_right _ _) (b := b) (h := (1, σ)) (D' := liftAnnulus k R κ) le_rfl
      (by simp) hσa fun z hz => ?_).congr fun z _ => (hpolar z).symm
    have : (axisAffine b (1, σ) z).1 = z.1 := by simp [axisAffine, b]
    refine ⟨?_, ?_⟩ <;> rw [this]
    · exact hz.2.1
    · exact hz.2.2
  have hC (z : ℝ × ℝ) (h1 : R / k < √(z.1 ^ 2 + z.2 ^ 2)) (h2 : √(z.1 ^ 2 + z.2 ^ 2) ≤ κ / k) :
      ContDiffAt ℝ 2 u (sidePoint t0 c σ z) := by
    have e : (σ * z.1) ^ 2 + z.2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by rw [mul_pow, hσ2, one_mul]
    exact hreg (σ * z.1, z.2) (by dsimp only; rwa [e]) (by dsimp only; rwa [e])
  have hC' (z : ℝ × ℝ) (h1 : R / k < √(z.1 ^ 2 + z.2 ^ 2)) (h2 : √(z.1 ^ 2 + z.2 ^ 2) ≤ κ / k) :
      ContDiffAt ℝ 2 (fun q => u (P q)) (t0 + z.1, c + z.2) := by
    refine ContDiffAt.comp (f := P) (g := u) (t0 + z.1, c + z.2) ?_ hPc.contDiffAt
    rw [hP]
    exact hC z h1 h2
  have hlt : R / k < κ / k := div_lt_div_of_pos_right hκ hk
  obtain ⟨S1, hS1, hS1'⟩ := exists_between hlt
  obtain ⟨D, hD⟩ := hasCutTraces_of_polar (a := t0) (θ0 := c) hk hR hS1' hpatch fun z hz hzr =>
    regularAt_of_contDiffAt' (by change t0 ≤ t0 + z.1; linarith [hz.1]) (hC' z hzr hz.2.2)
  refine HasSideTraces.traceable (S0 := S1) (D := D) ⟨hD.value_cont.congr fun z _ => congrArg u (hP z).symm, hD.radial_cont,
    fun _ _ _ => rfl, fun z hz hzr => (hD.radial_eq z hz hzr).trans ?_⟩ hS1
  have hzκ : √(z.1 ^ 2 + z.2 ^ 2) ≤ κ / k := hz.2.2.trans hS1'.le
  have hu := hC z hzr hzκ
  have hz1 : |z.1| ≤ κ / k := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2])).trans hzκ
  have hap : a ≤ (sidePoint t0 c σ z).1 := by
    change a ≤ t0 + σ * z.1
    have h1 : |σ * z.1| ≤ κ / k := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hσa).trans hz1
    linarith [(abs_le.mp h1).1]
  have l1 := line_t_of_contDiffAt hu
  have r1 : radialD a u (sidePoint t0 c σ z) = fderiv ℝ u (sidePoint t0 c σ z) (1, 0) :=
    l1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici a _ hap)
  have r2 : radialD t0 (fun q => u (P q)) (t0 + z.1, c + z.2) = σ * fderiv ℝ u (sidePoint t0 c σ z) (1, 0) := by
    have hin : HasDerivAt (fun t : ℝ => t0 + σ * (t - t0)) σ (t0 + z.1) := by
      simpa using (((hasDerivAt_id (t0 + z.1)).sub_const t0).const_mul σ).const_add t0
    have e : t0 + σ * (t0 + z.1 - t0) = (sidePoint t0 c σ z).1 := by
      change _ = t0 + σ * z.1
      rw [add_sub_cancel_left]
    have l1' : HasDerivAt (fun t => u (t, c + z.2)) (fderiv ℝ u (sidePoint t0 c σ z) (1, 0)) (t0 + σ * (t0 + z.1 - t0)) := by
      rw [e]
      exact l1
    have h := HasDerivAt.comp (h := fun t : ℝ => t0 + σ * (t - t0)) (t0 + z.1) l1' hin
    rw [mul_comm]
    exact h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t0 _ (by change t0 ≤ t0 + z.1; linarith [hz.1]))
  have r3 : angularD (fun q => u (P q)) (t0 + z.1, c + z.2) = angularD u (sidePoint t0 c σ z) := by
    change deriv (fun θ => u (t0 + σ * (t0 + z.1 - t0), θ)) (c + z.2) = deriv (fun θ => u (t0 + σ * z.1, θ)) (c + z.2)
    rw [add_sub_cancel_left]
  unfold flatRadial sideRadial
  rw [r1, r2, r3]
  ring

end

/-- A field with one hole is `C¹` up to every cut away from that hole. -/
theorem IsPuncturedField.sideTraceable {d : ℝ} {hd0 : FilledRange d} {hd : d ≤ 1 / 2} {t1 c1 S1 t0 c Sh S0 : ℝ}
    {σs : Finset ℝ} {u : ℝ × ℝ → ℝ}
    (h : IsPuncturedField hd0 hd (fun _ : Unit => t1) (fun _ => c1) (fun _ => S1) u (fun _ => 0))
    (hσ : IsHoleSides (filledDoublingA d) t0 S0 σs) (hπ : S0 < Real.pi) (hSh : 0 < Sh) (hS : Sh < S0)
    (hsep : ∀ p, Sh ≤ holeDist t0 c p → holeDist t0 c p ≤ S0 → S1 < holeDist t1 c1 p) {σ : ℝ} (hj : σ ∈ σs) :
    SideTraceable (filledDoublingA d) t0 c σ Sh u :=
  (hasSideTraces_of_regular hSh fun z hz => by
    obtain ⟨h1, h2⟩ := hσ.point (c := c) hπ hj hz
    exact ⟨h1, h.regular _ h1 fun _ => hsep _ (by rw [h2]; exact hz.2.1) (by rw [h2]; exact hz.2.2)⟩).traceable hS

end Steklov.Realization.Analytic
