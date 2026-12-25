module

public import SteklovLean.Realization.Analytic.FilledClosedFrechetRegularity
public import SteklovLean.Realization.Analytic.FilledPolarInversion
public import SteklovLean.Realization.Analytic.FilledStripSublinearSchauder
import all SteklovLean.Realization.Analytic.FilledStripSublinearSchauder
import all SteklovLean.Realization.Analytic.FilledClosedFrechetRegularity

@[expose] public section

/-! For lem:lift: the `C^{2,α}` norm of a function on a set of the coordinate plane.

`PatchC2Bound α D g M` says that `g` has first and second derivatives on `D` (relative to `D`), that `g` and
these derivatives are at most `M` in absolute value, and that the second derivatives are Hölder on `D` with
constant `M`. It is a property of the function `g`; no jet is part of the data. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_7435a770_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `G` lists `g` and its derivatives `g₁, g₂, g₁₁, g₁₂, g₂₂` on `D`. -/
def IsPatchJet (D : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (G : Fin 6 → ℝ × ℝ → ℝ) : Prop :=
  (∀ z ∈ D, G 0 z = g z) ∧
  (∀ z ∈ D, HasFDerivWithinAt (G 0) (realCoordinateDifferential (G 1 z) (G 2 z)) D z) ∧
  (∀ z ∈ D, HasFDerivWithinAt (G 1) (realCoordinateDifferential (G 3 z) (G 4 z)) D z) ∧
  ∀ z ∈ D, HasFDerivWithinAt (G 2) (realCoordinateDifferential (G 4 z) (G 5 z)) D z

/-- The `C^{2,α}` norm of `g` on `D` is at most `M` (maximum over the components). -/
def PatchC2Bound (α : ℝ≥0) (D : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ G, IsPatchJet D g G ∧ (∀ z ∈ D, ∀ i, |G i z| ≤ M) ∧
    ∀ i : Fin 6, 3 ≤ i.val → ∀ z ∈ D, ∀ w ∈ D, |G i z - G i w| ≤ M * dist z w ^ (α : ℝ)

variable {α : ℝ≥0} {D D' : Set (ℝ × ℝ)} {g g' : ℝ × ℝ → ℝ} {M M' : ℝ}

theorem PatchC2Bound.mono (h : PatchC2Bound α D g M) (hM : M ≤ M') : PatchC2Bound α D g M' := by
  obtain ⟨G, hG, h1, h2⟩ := h
  exact ⟨G, hG, fun z hz i => (h1 z hz i).trans hM, fun i hi z hz w hw =>
    (h2 i hi z hz w hw).trans (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg dist_nonneg _))⟩

theorem PatchC2Bound.restrict (h : PatchC2Bound α D g M) (hD : D' ⊆ D) : PatchC2Bound α D' g M := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, h1, h2⟩ := h
  exact ⟨G, ⟨fun z hz => g0 z (hD hz), fun z hz => (g1 z (hD hz)).mono hD, fun z hz => (g2 z (hD hz)).mono hD,
    fun z hz => (g3 z (hD hz)).mono hD⟩, fun z hz => h1 z (hD hz), fun i hi z hz w hw => h2 i hi z (hD hz) w (hD hw)⟩

theorem PatchC2Bound.congr (h : PatchC2Bound α D g M) (hg : ∀ z ∈ D, g z = g' z) : PatchC2Bound α D g' M := by
  obtain ⟨G, ⟨g0, g1⟩, h1⟩ := h
  exact ⟨G, ⟨fun z hz => (g0 z hz).trans (hg z hz), g1⟩, h1⟩


theorem realCoordinateDifferential_sub (a b a' b' : ℝ) :
    realCoordinateDifferential a b - realCoordinateDifferential a' b' =
      realCoordinateDifferential (a - a') (b - b') := by
  ext <;> simp [realCoordinateDifferential]

theorem patchC2Bound_zero : PatchC2Bound α D (fun _ => 0) 0 := by
  have h (z : ℝ × ℝ) : HasFDerivWithinAt (fun _ : ℝ × ℝ => (0 : ℝ)) (realCoordinateDifferential 0 0) D z :=
    (hasFDerivWithinAt_const 0 z D).congr_fderiv (by ext <;> simp [realCoordinateDifferential])
  exact ⟨fun _ _ => 0, ⟨fun _ _ => rfl, fun z _ => h z, fun z _ => h z, fun z _ => h z⟩, by simp, by simp⟩

theorem PatchC2Bound.sub (h : PatchC2Bound α D g M) (h' : PatchC2Bound α D g' M') :
    PatchC2Bound α D (fun z => g z - g' z) (M + M') := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, h1, h2⟩ := h
  obtain ⟨G', ⟨g0', g1', g2', g3'⟩, h1', h2'⟩ := h'
  refine ⟨fun i z => G i z - G' i z, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩,
    fun z hz i => ?_, fun i hi z hz w hw => ?_⟩
  · change G 0 z - G' 0 z = _
    rw [g0 z hz, g0' z hz]
  · rw [← realCoordinateDifferential_sub]; exact (g1 z hz).sub (g1' z hz)
  · rw [← realCoordinateDifferential_sub]; exact (g2 z hz).sub (g2' z hz)
  · rw [← realCoordinateDifferential_sub]; exact (g3 z hz).sub (g3' z hz)
  · exact (abs_sub _ _).trans (add_le_add (h1 z hz i) (h1' z hz i))
  · have e : G i z - G' i z - (G i w - G' i w) = (G i z - G i w) - (G' i z - G' i w) := by ring
    change |G i z - G' i z - (G i w - G' i w)| ≤ _
    rw [e, add_mul]
    exact (abs_sub _ _).trans (add_le_add (h2 i hi z hz w hw) (h2' i hi z hz w hw))

/-- The affine change of coordinates `z ↦ (b₁ + h₁ z₁, b₂ + h₂ z₂)`. -/
def axisAffine (b h z : ℝ × ℝ) : ℝ × ℝ := (b.1 + h.1 * z.1, b.2 + h.2 * z.2)

theorem hasFDerivWithinAt_comp_axisAffine {b h z : ℝ × ℝ} {k : ℝ × ℝ → ℝ} {p q : ℝ}
    (hk : HasFDerivWithinAt k (realCoordinateDifferential p q) D (axisAffine b h z))
    (hD : MapsTo (axisAffine b h) D' D) :
    HasFDerivWithinAt (fun z => k (axisAffine b h z)) (realCoordinateDifferential (h.1 * p) (h.2 * q)) D' z := by
  have hA : HasFDerivAt (axisAffine b h)
      ((h.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (h.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    ((hasFDerivAt_fst.const_mul h.1).const_add b.1).prodMk ((hasFDerivAt_snd.const_mul h.2).const_add b.2)
  refine (hk.comp z hA.hasFDerivWithinAt hD).congr_fderiv ?_
  ext <;> simp [realCoordinateDifferential, mul_comm]

theorem dist_axisAffine_le {b h : ℝ × ℝ} {H : ℝ} (h1 : |h.1| ≤ H) (h2 : |h.2| ≤ H) (z w : ℝ × ℝ) :
    dist (axisAffine b h z) (axisAffine b h w) ≤ H * dist z w := by
  have hH : 0 ≤ H := (abs_nonneg _).trans h1
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · rw [show (axisAffine b h z).1 - (axisAffine b h w).1 = h.1 * (z.1 - w.1) by simp only [axisAffine]; ring, abs_mul]
    exact mul_le_mul h1 (le_max_left _ _) (abs_nonneg _) hH
  · rw [show (axisAffine b h z).2 - (axisAffine b h w).2 = h.2 * (z.2 - w.2) by simp only [axisAffine]; ring, abs_mul]
    exact mul_le_mul h2 (le_max_right _ _) (abs_nonneg _) hH

/-- Affine change of coordinates with scales at most `H`, `H ≥ 1`. -/
theorem PatchC2Bound.comp_axisAffine (hg : PatchC2Bound α D g M) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) {b h : ℝ × ℝ}
    {H : ℝ} (hH : 1 ≤ H) (h1 : |h.1| ≤ H) (h2 : |h.2| ≤ H) (hD : MapsTo (axisAffine b h) D' D) :
    PatchC2Bound α D' (fun z => g (axisAffine b h z)) (H ^ 3 * M) := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, hv, hq⟩ := hg
  let c : Fin 6 → ℝ := ![1, h.1, h.2, h.1 * h.1, h.1 * h.2, h.2 * h.2]
  have hH0 : 0 ≤ H := by linarith
  have hc2 (i : Fin 6) : |c i| ≤ H ^ 2 := by
    have e1 : H ≤ H ^ 2 := by nlinarith
    have e2 {x y : ℝ} (hx : |x| ≤ H) (hy : |y| ≤ H) : |x * y| ≤ H ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hH0
    fin_cases i
    · change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith
    · exact h1.trans e1
    · exact h2.trans e1
    · exact e2 h1 h1
    · exact e2 h1 h2
    · exact e2 h2 h2
  have hc3 (i : Fin 6) : |c i| ≤ H ^ 3 := (hc2 i).trans (pow_le_pow_right₀ hH (by norm_num))
  refine ⟨fun i z => c i * G i (axisAffine b h z), ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩,
    fun z hz i => ?_, fun i hi z hz w hw => ?_⟩
  · change 1 * G 0 _ = _
    rw [one_mul, g0 _ (hD hz)]
  · have := (hasFDerivWithinAt_comp_axisAffine (g1 _ (hD hz)) hD).const_mul 1
    refine this.congr_fderiv ?_
    change (1 : ℝ) • realCoordinateDifferential (h.1 * G 1 _) (h.2 * G 2 _) =
      realCoordinateDifferential (h.1 * G 1 _) (h.2 * G 2 _)
    rw [one_smul]
  · refine ((hasFDerivWithinAt_comp_axisAffine (g2 _ (hD hz)) hD).const_mul h.1).congr_fderiv ?_
    change _ = realCoordinateDifferential (h.1 * h.1 * _) (h.1 * h.2 * _)
    ext <;> simp [realCoordinateDifferential] <;> ring
  · refine ((hasFDerivWithinAt_comp_axisAffine (g3 _ (hD hz)) hD).const_mul h.2).congr_fderiv ?_
    change _ = realCoordinateDifferential (h.1 * h.2 * _) (h.2 * h.2 * _)
    ext <;> simp [realCoordinateDifferential] <;> ring
  · rw [abs_mul]
    exact mul_le_mul (hc3 i) (hv _ (hD hz) i) (abs_nonneg _) (by positivity)
  · change |c i * G i _ - c i * G i _| ≤ _
    rw [← mul_sub, abs_mul]
    have hd : dist (axisAffine b h z) (axisAffine b h w) ^ (α : ℝ) ≤ H * dist z w ^ (α : ℝ) := by
      refine (Real.rpow_le_rpow dist_nonneg (dist_axisAffine_le h1 h2 z w) α.coe_nonneg).trans ?_
      rw [Real.mul_rpow hH0 dist_nonneg]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hH hα1
    calc _ ≤ H ^ 2 * (M * (H * dist z w ^ (α : ℝ))) :=
          mul_le_mul (hc2 i) ((hq i hi _ (hD hz) _ (hD hw)).trans (mul_le_mul_of_nonneg_left hd hM)) (abs_nonneg _)
            (by positivity)
      _ = _ := by ring

/-- The projection of the half-plane to the cylinder. -/
def cylinderPoint (a : ℝ) (z : ℝ × ℝ) : FilledCylinder a :=
  (halfLineRetraction a z.1, (z.2 : AddCircle (2 * Real.pi)))

theorem dist_cylinderPoint_le {a : ℝ} {z w : ℝ × ℝ} (hz : a ≤ z.1) (hw : a ≤ w.1) :
    dist (cylinderPoint a z) (cylinderPoint a w) ≤ dist z w := by
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le_max ?_ ?_
  · rw [Subtype.dist_eq]
    change dist (halfLineRetraction a z.1).val (halfLineRetraction a w.1).val ≤ _
    rw [halfLineRetraction_eq hz, halfLineRetraction_eq hw]
  · change dist (z.2 : AddCircle (2 * Real.pi)) (w.2 : AddCircle (2 * Real.pi)) ≤ _
    rw [dist_eq_norm, ← AddCircle.coe_sub, Real.dist_eq, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm

/-- A jet whose components are bounded on a set of the cylinder. -/
theorem patchC2Bound_of_jet {a : ℝ} (J : FilledC2HolderJet a α) {T : Set (FilledCylinder a)}
    (hD : ∀ z ∈ D, a ≤ z.1 ∧ cylinderPoint a z ∈ T) (hM : 0 ≤ M) (h0 : ∀ p ∈ T, ∀ i, |values (J.val i) p| ≤ M)
    (h1 : ∀ i : Fin 6, 3 ≤ i.val → ∀ p ∈ T, ∀ q ∈ T, |values (J.val i) p - values (J.val i) q| ≤
      M * dist p q ^ (α : ℝ)) :
    PatchC2Bound α D (fun z => values (J.val 0) (cylinderPoint a z)) M := by
  have hG (i : Fin 6) : filledUnitCoordinateLift J 0 i = fun z => values (J.val i) (cylinderPoint a z) := by
    funext z
    unfold filledUnitCoordinateLift cylinderPoint
    rw [zero_add]
  have hsub : D ⊆ Ici a ×ˢ (univ : Set ℝ) := fun z hz => ⟨(hD z hz).1, mem_univ _⟩
  refine ⟨fun i => filledUnitCoordinateLift J 0 i, ⟨fun z _ => congrFun (hG 0) z, fun z _ => ?_, fun z _ => ?_, fun z _ => ?_⟩,
    fun z hz i => ?_, fun i hi z hz w hw => ?_⟩
  · exact (hasFDerivWithinAt_filledUnitLowerCoordinate J 0 z).mono hsub
  · exact (hasFDerivWithinAt_filledUnitLowerCoordinate J 1 z).mono hsub
  · exact (hasFDerivWithinAt_filledUnitLowerCoordinate J 2 z).mono hsub
  · beta_reduce; rw [hG]; exact h0 _ (hD z hz).2 i
  · beta_reduce; rw [hG]
    exact (h1 i hi _ (hD z hz).2 _ (hD w hw).2).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
      (dist_cylinderPoint_le (hD z hz).1 (hD w hw).1) α.coe_nonneg) hM)

theorem patchC2Bound_of_norm {a : ℝ} (J : FilledC2HolderJet a α) (hD : ∀ z ∈ D, a ≤ z.1) (hJ : ‖J‖ ≤ M) :
    PatchC2Bound α D (fun z => values (J.val 0) (cylinderPoint a z)) M := by
  have hc (i : Fin 6) := (norm_filledC2HolderJet_coordinate_le J i).trans hJ
  exact patchC2Bound_of_jet J (T := univ) (fun z hz => ⟨hD z hz, mem_univ _⟩) ((norm_nonneg J).trans hJ)
    (fun p _ i => (abs_values_le_norm _ p).trans (hc i))
    (fun i _ p _ q _ => (values_holder_bound _ p q).trans
      (mul_le_mul_of_nonneg_right (hc i) (Real.rpow_nonneg dist_nonneg _)))

theorem abs_value_le_filledUnitC2Size {a : ℝ} (U : FilledC2HolderJet a α) (t : Ici a) (φ : ℝ) :
    |values (U.val 0) (t, (φ : AddCircle (2 * Real.pi)))| ≤ filledUnitC2Size U t φ := by
  set J := filledUnitJet U t φ with hJ
  have hsize : ‖values (J 0)‖ ≤ filledUnitC2Size U t φ := by
    unfold filledUnitC2Size coordinateTensorC2Size
    rw [← hJ, one_pow, Real.one_rpow, one_mul, one_mul, one_mul]
    linarith [norm_nonneg (coordinateDifferentialField (values (J 1)) (values (J 2))),
      norm_nonneg (coordinateHessianField (values (J 3)) (values (J 4)) (values (J 5))),
      norm_nonneg (coordinateHessianField (quotient (J 3)) (quotient (J 4)) (quotient (J 5)))]
  let o : FilledUnitPatch t.val := (⟨t.val, by constructor <;> linarith⟩, ⟨0, by constructor <;> norm_num⟩)
  have h := ((values (J 0)).norm_coe_le_norm o).trans hsize
  have ho : values (J 0) o = values (U.val 0) (t, (φ : AddCircle (2 * Real.pi))) := by
    change values (U.val 0) (⟨t.val, _⟩, ((φ + 0 : ℝ) : AddCircle (2 * Real.pi))) = _
    rw [add_zero]
  rwa [Real.norm_eq_abs, ho] at h

/-- Hölder differences of the second derivatives in a half-strip, up to its boundary. -/
theorem abs_second_sub_le_of_unitSize {a l : ℝ} (U : FilledC2HolderJet a α)
    (hU : ∀ x : Ici a, l ≤ x.val → ∀ φ : ℝ, filledUnitC2Size U x φ ≤ M) (p q : FilledCylinder a)
    (hp : l ≤ p.1.val) (hq : l ≤ q.1.val) (hd : dist p q ≤ 1) (i : Fin 6) (hi : 3 ≤ i.val) :
    |values (U.val i) p - values (U.val i) q| ≤ M * dist p q ^ (α : ℝ) := by
  let b := min p.1.val q.1.val
  have hb : a ≤ b := le_min p.1.property q.1.property
  let p' : FilledCylinder b := (⟨p.1.val, show b ≤ p.1.val from min_le_left _ _⟩, p.2)
  let q' : FilledCylinder b := (⟨q.1.val, show b ≤ q.1.val from min_le_right _ _⟩, q.2)
  obtain ⟨t', θ, x, y, hx, hy⟩ := filledUnitPatches_cover_near_pair p' q' hd
  let t : Ici a := ⟨t'.val, hb.trans t'.property⟩
  have ht : l ≤ t.val := (show l ≤ b from le_min hp hq).trans t'.property
  have hx' : filledUnitPatchMap t θ x = p :=
    Prod.ext (Subtype.ext (congrArg (fun r : FilledCylinder b => r.1.val) hx))
      (congrArg (fun r : FilledCylinder b => r.2) hx)
  have hy' : filledUnitPatchMap t θ y = q :=
    Prod.ext (Subtype.ext (congrArg (fun r : FilledCylinder b => r.1.val) hy))
      (congrArg (fun r : FilledCylinder b => r.2) hy)
  have hsize : ‖coordinateHessianField (quotient (filledUnitJet U t θ 3)) (quotient (filledUnitJet U t θ 4))
      (quotient (filledUnitJet U t θ 5))‖ ≤ M := by
    refine le_trans ?_ (hU t ht θ)
    unfold filledUnitC2Size coordinateTensorC2Size
    rw [one_pow, Real.one_rpow, one_mul, one_mul, one_mul]
    linarith [norm_nonneg (values (filledUnitJet U t θ 0)),
      norm_nonneg (coordinateDifferentialField (values (filledUnitJet U t θ 1)) (values (filledUnitJet U t θ 2))),
      norm_nonneg (coordinateHessianField (values (filledUnitJet U t θ 3)) (values (filledUnitJet U t θ 4))
        (values (filledUnitJet U t θ 5)))]
  have hq : ‖quotient (filledUnitJet U t θ i)‖ ≤ M := by
    have hcase : i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hcase with rfl | rfl | rfl
    · exact (norm_radial_le_coordinateHessianField _ _ _).trans hsize
    · exact (norm_mixed_le_coordinateHessianField _ _ _).trans hsize
    · exact (norm_angular_le_coordinateHessianField _ _ _).trans hsize
  have h := abs_values_sub_le_quotient_norm (filledUnitJet U t θ i) x y
  rw [← filledUnitPatchMap_dist t θ x y, hx', hy'] at h
  change |values (U.val i) (filledUnitPatchMap t θ x) - values (U.val i) (filledUnitPatchMap t θ y)| ≤ _ at h
  rw [hx', hy'] at h
  exact h.trans (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg dist_nonneg _))

/-- Unit sizes at all points of a half-strip bound the norm on the half-strip. -/
theorem patchC2Bound_of_unitSize {a l : ℝ} (U : FilledC2HolderJet a α)
    (hU : ∀ x : Ici a, l ≤ x.val → ∀ φ : ℝ, filledUnitC2Size U x φ ≤ M) (hD : ∀ z ∈ D, a ≤ z.1 ∧ l ≤ z.1)
    (hM : 0 ≤ M) : PatchC2Bound α D (fun z => values (U.val 0) (cylinderPoint a z)) (2 * M) := by
  have hv (p : FilledCylinder a) (hp : l ≤ p.1.val) (i : Fin 6) : |values (U.val i) p| ≤ M := by
    obtain ⟨t, ψ⟩ := p
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    have hs := hU t hp φ
    obtain ⟨f1, f2⟩ := abs_first_le_filledUnitC2Size U t φ
    obtain ⟨s1, s2, s3⟩ := abs_second_le_filledUnitC2Size U t φ
    fin_cases i
    · exact (abs_value_le_filledUnitC2Size U t φ).trans hs
    · exact f1.trans hs
    · exact f2.trans hs
    · exact s1.trans hs
    · exact s2.trans hs
    · exact s3.trans hs
  refine patchC2Bound_of_jet U (T := {p | l ≤ p.1.val}) (fun z hz => ⟨(hD z hz).1, ?_⟩) (by linarith)
    (fun p hp i => (hv p hp i).trans (by linarith)) (fun i hi p hp q hq => ?_)
  · change l ≤ (halfLineRetraction a z.1).val
    rw [halfLineRetraction_eq (hD z hz).1]; exact (hD z hz).2
  · have hr : 0 ≤ dist p q ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    rcases le_or_gt (dist p q) 1 with h | h
    · refine (abs_second_sub_le_of_unitSize U hU p q hp hq h i hi).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hr
    · have h1 := Real.one_le_rpow h.le α.coe_nonneg
      refine (abs_sub _ _).trans ((add_le_add (hv p hp i) (hv q hq i)).trans ?_)
      rw [← two_mul]
      exact le_mul_of_one_le_right (by linarith) h1

theorem apply_axis_eq (T : ℝ × ℝ →L[ℝ] ℝ) : T = realCoordinateDifferential (T (1, 0)) (T (0, 1)) := by
  ext <;> simp [realCoordinateDifferential]

/-- A function that is `C²` near `D`, with bounds for its actual derivatives on `D`. -/
theorem patchC2Bound_of_contDiffAt (hg : ∀ z ∈ D, ContDiffAt ℝ 2 g z) (h0 : ∀ z ∈ D, |g z| ≤ M)
    (h1 : ∀ z ∈ D, ‖fderiv ℝ g z‖ ≤ M) (h2 : ∀ z ∈ D, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M)
    (h3 : ∀ z ∈ D, ∀ w ∈ D, ‖fderiv ℝ (fderiv ℝ g) z - fderiv ℝ (fderiv ℝ g) w‖ ≤ M * dist z w ^ (α : ℝ)) :
    PatchC2Bound α D g M := by
  have n1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have b1 (T : ℝ × ℝ →L[ℝ] ℝ) {v : ℝ × ℝ} (hv : ‖v‖ = 1) : |T v| ≤ ‖T‖ := by
    simpa only [hv, mul_one, Real.norm_eq_abs] using T.le_opNorm v
  have b2 (T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) {v w : ℝ × ℝ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : |T v w| ≤ ‖T‖ :=
    (b1 (T v) hw).trans (by simpa only [hv, mul_one] using T.le_opNorm v)
  have hd (z : ℝ × ℝ) (hz : z ∈ D) (v : ℝ × ℝ) : HasFDerivAt (fun z => fderiv ℝ g z v)
      (realCoordinateDifferential (fderiv ℝ (fderiv ℝ g) z (1, 0) v) (fderiv ℝ (fderiv ℝ g) z (0, 1) v)) z := by
    have h := (((hg z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h' := h.clm_apply (hasFDerivAt_const v z)
    refine h'.congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential]
  have hsym (z : ℝ × ℝ) (hz : z ∈ D) : fderiv ℝ (fderiv ℝ g) z (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ g) z (1, 0) (0, 1) :=
    ((hg z hz).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  refine ⟨![g, fun z => fderiv ℝ g z (1, 0), fun z => fderiv ℝ g z (0, 1),
    fun z => fderiv ℝ (fderiv ℝ g) z (1, 0) (1, 0), fun z => fderiv ℝ (fderiv ℝ g) z (1, 0) (0, 1),
    fun z => fderiv ℝ (fderiv ℝ g) z (0, 1) (0, 1)], ⟨fun z _ => rfl, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩,
    fun z hz i => ?_, fun i hi z hz w hw => ?_⟩
  · have h := ((hg z hz).differentiableAt (by norm_num)).hasFDerivAt
    rw [apply_axis_eq (fderiv ℝ g z)] at h
    exact h.hasFDerivWithinAt
  · have h := hd z hz (1, 0)
    rw [hsym z hz] at h
    exact h.hasFDerivWithinAt
  · exact (hd z hz (0, 1)).hasFDerivWithinAt
  · fin_cases i
    · exact h0 z hz
    · exact (b1 _ n1).trans (h1 z hz)
    · exact (b1 _ n2).trans (h1 z hz)
    · exact (b2 _ n1 n1).trans (h2 z hz)
    · exact (b2 _ n1 n2).trans (h2 z hz)
    · exact (b2 _ n2 n2).trans (h2 z hz)
  · have hs (v v' : ℝ × ℝ) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) :
        |fderiv ℝ (fderiv ℝ g) z v v' - fderiv ℝ (fderiv ℝ g) w v v'| ≤ M * dist z w ^ (α : ℝ) := by
      have h := b2 (fderiv ℝ (fderiv ℝ g) z - fderiv ℝ (fderiv ℝ g) w) hv hv'
      exact h.trans (h3 z hz w hw)
    have hcase : i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hcase with rfl | rfl | rfl
    · exact hs _ _ n1 n1
    · exact hs _ _ n1 n2
    · exact hs _ _ n2 n2


end Steklov.Realization.Analytic
