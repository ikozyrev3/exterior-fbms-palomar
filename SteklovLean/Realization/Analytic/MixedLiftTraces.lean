module

public import SteklovLean.Realization.Analytic.HalfSheetSolution
public import SteklovLean.Realization.Analytic.MixedSheetTrace

@[expose] public section

/-! The lifts of the doubling as data of the mixed trace problem: their traces at the full and half cuts, with the corner
condition at the half cuts, and radial differentiability at all the cuts. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_18a91435_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Radial differentiability at a cut around any centre, from a bound in log-polar coordinates. -/
theorem rayDifferentiable_of_patch {α : ℝ≥0} {d t1 θ1 R r1 M x : ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (hk : 0 < filledDoublingScale d t1) (hR : 0 < R) (hr1 : R < r1)
    (hu : PatchC2Bound α D (fun z => u (centrePolar t1 θ1 z)) M)
    (hD : ∀ r, R ≤ r → r < r1 → (-Real.log (r / filledDoublingScale d t1), x) ∈ D) :
    RayDifferentiable d t1 θ1 R (x : AddCircle (2 * Real.pi)) u := by
  obtain ⟨G, hG, -, -⟩ := hu
  set k := filledDoublingScale d t1 with hkdef
  let c : ℝ → ℝ × ℝ := fun r => (-Real.log (r / k), x)
  have hc : DifferentiableAt ℝ c R :=
    (((differentiableAt_id.div_const k).log (div_pos hR hk).ne').neg).prodMk (differentiableAt_const _)
  have h1 : DifferentiableWithinAt ℝ (fun r => G 0 (c r)) (Ico R r1) R :=
    ((hG.2.1 _ (hD R le_rfl hr1)).differentiableWithinAt).comp R hc.differentiableWithinAt (fun r hr => hD r hr.1 hr.2)
  have h2 : DifferentiableWithinAt ℝ (fun r => G 0 (c r)) (Ici R) R := h1.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hr1)
  refine h2.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ico_mem_nhdsGE hr1] with r hr
    rw [hG.1 _ (hD r hr.1 hr.2)]
    exact congrArg u (filledPhysicalRadialCurve_eq_centrePolar hk (hR.trans_le hr.1) _ _ _)
  · rw [hG.1 _ (hD R le_rfl hr1)]
    exact congrArg u (filledPhysicalRadialCurve_eq_centrePolar hk hR _ _ _)

theorem exp_neg_neg_log_div {k r : ℝ} (hk : 0 < k) (hr : 0 < r) : Real.exp (-(-Real.log (r / k))) = r / k := by
  rw [neg_neg, Real.exp_log (div_pos hr hk)]

/-- At another full cut. -/
theorem rayDifferentiable_other_full {α : ℝ≥0} {d g t1 θ1 R M : ℝ} {u : ℝ × ℝ → ℝ} (hk : 1 / 2 ≤ filledDoublingScale d t1)
    (hR : 0 < R) (hRg : 8 * R < g) (hg : g / 4 ≤ t1 - filledDoublingA d) (hb : OtherCentreBound α d g t1 θ1 u M)
    (φ : AddCircle (2 * Real.pi)) : RayDifferentiable d t1 θ1 R φ u := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective φ
  have hk0 : 0 < filledDoublingScale d t1 := by linarith
  refine rayDifferentiable_of_patch (r1 := g / 8) hk0 hR (by linarith) hb fun r hr hr2 => ?_
  have hr0 := hR.trans_le hr
  have h1 : r / filledDoublingScale d t1 ≤ g / 4 := by
    rw [div_le_iff₀ hk0]
    nlinarith
  have h0 := div_pos hr0 hk0
  refine ⟨?_, (exp_neg_neg_log_div hk0 hr0).trans_le h1⟩
  change filledDoublingA d ≤ t1 + Real.exp (-(-Real.log (r / filledDoublingScale d t1))) * Real.cos x
  rw [exp_neg_neg_log_div hk0 hr0]
  nlinarith [Real.neg_one_le_cos x]

/-- At the own full cut. -/
theorem rayDifferentiable_own_full {α : ℝ≥0} {d t1 θ1 R κ M : ℝ} {u : ℝ × ℝ → ℝ} (hk : 0 < filledDoublingScale d t1)
    (hR : 0 < R) (hRκ : R < κ)
    (hb : PatchC2Bound α (fullLiftAnnulus (filledDoublingScale d t1) R κ) (fun z => u (centrePolar t1 θ1 z)) M)
    (φ : AddCircle (2 * Real.pi)) : RayDifferentiable d t1 θ1 R φ u := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective φ
  refine rayDifferentiable_of_patch hk hR hRκ hb fun r hr hr2 => ?_
  have he : filledDoublingScale d t1 * Real.exp (-(-Real.log (r / filledDoublingScale d t1))) = r := by
    rw [exp_neg_neg_log_div hk (hR.trans_le hr), mul_div_cancel₀ r hk.ne']
  exact ⟨hr.trans_eq he.symm, he.trans_le hr2.le⟩

/-- Corner condition at a half cut for a lift from a full cut. -/
theorem fullLift_half_value_mem_neumann {α : ℝ≥0} {d g t0 θ0 θ1 R M : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (hR : 0 < R) (hR1 : R ≤ 1) (hRg : 8 * R < g) (hfar : 4 ≤ filledDoublingScale d t0 * (t0 - filledDoublingA d))
    {u : ℝ × ℝ → ℝ} (hu : IsHomogeneousLift hd0 hd t0 θ0 R u)
    (hb : OtherCentreBound α d g (filledDoublingA d) θ1 u M) (V : HalfIntervalC2Jet α)
    (hV : ∀ x : NeckHalfAngle, u (filledPhysicalRadialCurve (filledDoublingScale d (filledDoublingA d))
      (filledDoublingA d, θ1) (x.val : AddCircle (2 * Real.pi)) R) = V.val.1 x) :
    V ∈ halfNeumannC2Submodule α := by
  have hk : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d) := by
    rw [filledDoublingScale_at_boundary_height hd0.le hd]
    exact filledDoublingC_lower hd
  refine value_mem_neumann_of_patch hk hR hRg hb (fun ε _ => hu.2 _ fun n => ?_) V hV
  refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    mul_one, sub_self, add_zero]
  rw [abs_sub_comm (filledDoublingA d) t0 |> fun h => show |filledDoublingScale d t0 * (filledDoublingA d - t0)| =
    |filledDoublingScale d t0 * (t0 - filledDoublingA d)| by rw [abs_mul, abs_mul, h]]
  exact (by linarith : R < 4).trans_le (hfar.trans (le_abs_self _))

theorem full_centre_height_gap {d x : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2) (hx : |x| ≤ 1) :
    4 ≤ filledDoublingT d + x - filledDoublingA d := by
  have h2 : (2 : ℝ) ≤ 1 / d := by rw [le_div_iff₀ hd0]; linarith
  have hlog : 0.6931471803 < Real.log (1 / d) := Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) h2)
  unfold filledDoublingT
  linarith [(abs_le.mp hx).1]

section
variable {γ β : ℕ} {offsets : ExactDoublingCentreOffsets (Fin γ)} {fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi)}
  {halfAngles : ExactDoublingHalfCentreAngles β} {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ g B : ℝ} {n : ℕ}
  {d : ℝ} {hd0 : 0 < d} {hd : d ≤ 1 / 2}

/-- The heights of the full centres. -/
def fullHeight (offsets : ExactDoublingCentreOffsets (Fin γ)) (d : ℝ) (i : Fin γ) : ℝ := filledDoublingT d + offsets.shift d i

theorem FullCutTraces.congr_leading {t1 θ1 S M : ℝ} {u : ℝ × ℝ → ℝ} {v w v' w' : AddCircle (2 * Real.pi) → ℝ}
    (h : FullCutTraces α d t1 θ1 S u v w M) (hv : ∀ x, v' x = v x) (hw : ∀ x, w' x = w x) :
    FullCutTraces α d t1 θ1 S u v' w' M := by
  rw [show v' = v from funext hv, show w' = w from funext hw]
  exact h

theorem boundary_scale_half (hd0 : 0 < d) (hd : d ≤ 1 / 2) : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d) := by
  rw [filledDoublingScale_at_boundary_height hd0.le hd]
  exact filledDoublingC_lower hd

theorem FullCutLift.mixTraces {i : Fin γ} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {E : CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (h : FullCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i (θF i) E)
    (hθF : ∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j)
    (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j) (hx : ∀ j, |offsets.shift d j| ≤ 1)
    (hR : 0 < articleDoublingCutRadius offsets d) (hR1 : articleDoublingCutRadius offsets d ≤ 1)
    (hRg : 8 * articleDoublingCutRadius offsets d < g) (j : Fin γ ⊕ Fin β) (f : CircleMeanZeroC2Jet α) :
    MixTraces α d (articleDoublingCutRadius offsets d) (fullHeight offsets d) θF θH j (E f)
      (mixOwn (κH := Fin β) (.inl i) j f) (mixOwnN (κH := Fin β) hα hα1 (.inl i) j f)
      (B * articleDoublingCutRadius offsets d * cutLog offsets d ^ n * ‖f‖) := by
  cases j with
  | inl j =>
    by_cases hij : i = j
    · subst hij
      exact ((h.own_traces f).congr_leading (fun _ => if_pos rfl) (fun _ => if_pos rfl)).mix
    · exact ((h.full_traces f j hij (θF j) (hθF j)).congr_leading (fun _ => if_neg hij) (fun _ => if_neg hij)).mix
  | inr j =>
    exact ((h.half_traces f j (θH j) (hθH j)).neumann fun V hV =>
      fullLift_half_value_mem_neumann (FilledPole.of_pos hd0) hd hR hR1 hRg (full_centre_far hd0 hd (hx i)).2
        (h.homogeneous f) (h.at_half_centres f j (θH j) (hθH j)) V fun x => (hV x).trans (zero_add _)).mix

theorem HalfCutLift.mixTraces {i : Fin β} {gap : ℝ} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {E : HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (h : HalfCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i (θH i) E)
    (hang : ∀ i j : Fin β, i ≠ j → gap ≤ dist (halfAngles.angle d i) (halfAngles.angle d j)) (hg : g ≤ min 1 gap)
    (hθF : ∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j)
    (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j)
    (hR : 0 < articleDoublingCutRadius offsets d)
    (hRg : 8 * articleDoublingCutRadius offsets d < g) (j : Fin γ ⊕ Fin β) (f : HalfMeanZeroC2Jet α) :
    MixTraces α d (articleDoublingCutRadius offsets d) (fullHeight offsets d) θF θH j (E f)
      (mixOwn (κF := Fin γ) (.inr i) j f) (mixOwnN (κF := Fin γ) hα hα1 (.inr i) j f)
      (B * articleDoublingCutRadius offsets d * cutLog offsets d ^ n * ‖f‖) := by
  cases j with
  | inl j => exact (h.full_traces f j (θF j) (hθF j)).mix
  | inr j =>
    by_cases hij : i = j
    · subst hij
      have hg1 : g / 4 ≤ 1 := by linarith [hg.trans (min_le_left _ _)]
      exact (((h.own_traces f).neumann fun V hV => (h.height f).elim fun κ hκ =>
        homogeneousLift_own_value_mem_neumann (FilledPole.of_pos hd0) hd hR hκ.1 (hκ.2.1.trans hg1) (h.homogeneous f)
          hκ.2.2.2.1 f.val.val V f.val.property hV).congr_leading (fun _ => if_pos rfl)
        (fun x => (if_pos rfl).trans (halfDataPrincipalNormalCLM_value hα hα1 f x))).mix
    · refine (((h.half_traces f j hij (θH j) (hθH j)).neumann fun V hV => ?_).congr_leading (fun _ => if_neg hij)
        (fun _ => if_neg hij)).mix
      refine homogeneousLift_other_value_mem_neumann (FilledPole.of_pos hd0) hd hR hRg (hg.trans (min_le_right 1 gap)) ?_
        (h.homogeneous f) (h.at_half_centres f j hij (θH j) (hθH j)) V fun x => (hV x).trans (zero_add _)
      rw [hθH, hθH]
      exact hang j i (Ne.symm hij)

theorem FullCutLift.rayDifferentiable {i : Fin γ} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {E : CircleMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (h : FullCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i (θF i) E)
    (hθF : ∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j)
    (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j) (hx : ∀ j, |offsets.shift d j| ≤ 1)
    (hg1 : g ≤ 1) (hR : 0 < articleDoublingCutRadius offsets d)
    (hRg : 8 * articleDoublingCutRadius offsets d < g) (j : Fin γ ⊕ Fin β) (f : CircleMeanZeroC2Jet α)
    (x : MixA (Fin γ) (Fin β) j) :
    RayDifferentiable d (mixHeight d (fullHeight offsets d) j) (mixAngle θF θH j) (articleDoublingCutRadius offsets d)
      (mixArg j x) (E f) := by
  have hfar (j : Fin γ) : 4 ≤ fullHeight offsets d j - filledDoublingA d := by
    have := full_centre_height_gap hd0 hd (hx j)
    exact this
  cases j with
  | inl j =>
    have hk : 1 / 2 ≤ filledDoublingScale d (fullHeight offsets d j) :=
      filledDoublingScale_ge_half hd0.le hd (by linarith [hfar j])
    by_cases hij : i = j
    · subst hij
      have hk0 : 0 < filledDoublingScale d (fullHeight offsets d i) := by linarith
      exact (h.height f).elim fun κ hκ => rayDifferentiable_own_full (t1 := fullHeight offsets d i) hk0 hR hκ.1 hκ.2.2.2.1 _
    · have hf : g / 4 ≤ fullHeight offsets d j - filledDoublingA d := by linarith [hfar j]
      exact rayDifferentiable_other_full (t1 := fullHeight offsets d j) hk hR hRg hf (h.at_full_centres f j hij (θF j) (hθF j)) _
  | inr j => exact lift_other_cutDifferentiable (boundary_scale_half hd0 hd) hR hRg (h.at_half_centres f j (θH j) (hθH j)) x

theorem HalfCutLift.rayDifferentiable {i : Fin β} {θF : Fin γ → ℝ} {θH : Fin β → ℝ} {E : HalfMeanZeroC2Jet α → ℝ × ℝ → ℝ}
    (h : HalfCutLift offsets fullAngle halfAngles hα hα1 δ g B n hd0 hd i (θH i) E)
    (hθF : ∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j)
    (hθH : ∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j) (hx : ∀ j, |offsets.shift d j| ≤ 1)
    (hg1 : g ≤ 1) (hR : 0 < articleDoublingCutRadius offsets d)
    (hRg : 8 * articleDoublingCutRadius offsets d < g) (j : Fin γ ⊕ Fin β) (f : HalfMeanZeroC2Jet α)
    (x : MixA (Fin γ) (Fin β) j) :
    RayDifferentiable d (mixHeight d (fullHeight offsets d) j) (mixAngle θF θH j) (articleDoublingCutRadius offsets d)
      (mixArg j x) (E f) := by
  have hb := boundary_scale_half hd0 hd
  cases j with
  | inl j =>
    have hf : 4 ≤ fullHeight offsets d j - filledDoublingA d := full_centre_height_gap hd0 hd (hx j)
    have hf1 : g / 4 ≤ fullHeight offsets d j - filledDoublingA d := by linarith
    have hf2 : filledDoublingA d ≤ fullHeight offsets d j := by linarith
    exact rayDifferentiable_other_full (t1 := fullHeight offsets d j) (filledDoublingScale_ge_half hd0.le hd hf2) hR hRg hf1
      (h.at_full_centres f j (θF j) (hθF j)) _
  | inr j =>
    by_cases hij : i = j
    · subst hij
      exact (h.height f).elim fun κ hκ => lift_own_cutDifferentiable (by linarith) hR hκ.1 hκ.2.2.2.1 x
    · exact lift_other_cutDifferentiable hb hR hRg (h.at_half_centres f j hij (θH j) (hθH j)) x

end

end Steklov.Realization.Analytic
