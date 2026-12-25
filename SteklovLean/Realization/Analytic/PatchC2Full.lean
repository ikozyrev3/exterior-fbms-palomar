module

public import SteklovLean.Realization.Analytic.LogPoleClippedRadius
public import SteklovLean.Realization.Analytic.PatchPolar

@[expose] public section

/-! For the height norm of the monopoles in lem:sheet: a version of the patch norm with Hölder bounds for all components. It is
stable under products on arbitrary sets, holds for smooth functions with compact support and for `log |z|` away from the origin,
and passes to periodizations. -/

noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_71e0a4dd_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- All components of `G` are bounded by `M` and `α`-Hölder with constant `M` on `D`. -/
def IsFullBound (α : ℝ≥0) (D : Set (ℝ × ℝ)) (G : Fin 6 → ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  (∀ z ∈ D, ∀ i, |G i z| ≤ M) ∧ ∀ i, ∀ z ∈ D, ∀ w ∈ D, |G i z - G i w| ≤ M * dist z w ^ (α : ℝ)

/-- The `C^{2,α}` bound with Hölder bounds for all components, also for the function and its first derivatives. -/
def PatchC2Full (α : ℝ≥0) (D : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ G, IsPatchJet D g G ∧ IsFullBound α D G M

section
variable {α : ℝ≥0} {D D' : Set (ℝ × ℝ)} {g g' : ℝ × ℝ → ℝ} {G G' : Fin 6 → ℝ × ℝ → ℝ} {M M' : ℝ}

theorem PatchC2Full.bound (h : PatchC2Full α D g M) : PatchC2Bound α D g M := by
  obtain ⟨G, hG, h1, h2⟩ := h
  exact ⟨G, hG, h1, fun i _ => h2 i⟩

theorem IsFullBound.mono (h : IsFullBound α D G M) (hM : M ≤ M') : IsFullBound α D G M' :=
  ⟨fun z hz i => (h.1 z hz i).trans hM, fun i z hz w hw =>
    (h.2 i z hz w hw).trans (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg dist_nonneg _))⟩

theorem PatchC2Full.mono (h : PatchC2Full α D g M) (hM : M ≤ M') : PatchC2Full α D g M' := by
  obtain ⟨G, hG, h1⟩ := h
  exact ⟨G, hG, h1.mono hM⟩

theorem IsPatchJet.restrict (h : IsPatchJet D g G) (hD : D' ⊆ D) : IsPatchJet D' g G :=
  ⟨fun z hz => h.1 z (hD hz), fun z hz => (h.2.1 z (hD hz)).mono hD, fun z hz => (h.2.2.1 z (hD hz)).mono hD,
    fun z hz => (h.2.2.2 z (hD hz)).mono hD⟩

theorem IsFullBound.restrict (h : IsFullBound α D G M) (hD : D' ⊆ D) : IsFullBound α D' G M :=
  ⟨fun z hz => h.1 z (hD hz), fun i z hz w hw => h.2 i z (hD hz) w (hD hw)⟩

theorem PatchC2Full.restrict (h : PatchC2Full α D g M) (hD : D' ⊆ D) : PatchC2Full α D' g M := by
  obtain ⟨G, hG, h1⟩ := h
  exact ⟨G, hG.restrict hD, h1.restrict hD⟩


/-- On a convex set the Hölder bounds of the lower components follow from the bounds of the derivatives. -/
theorem PatchC2Bound.full (h : PatchC2Bound α D g M) (hα1 : (α : ℝ) ≤ 1) (hD : Convex ℝ D) (hM : 0 ≤ M) :
    PatchC2Full α D g (2 * M) := by
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, h1, h2⟩ := h
  refine ⟨G, ⟨g0, g1, g2, g3⟩, fun z hz i => (h1 z hz i).trans (by linarith), fun i z hz w hw => ?_⟩
  have hs : |G i z - G i w| ≤ 2 * M := (abs_sub _ _).trans (by linarith [h1 z hz i, h1 w hw i])
  have key {p q : ℝ × ℝ → ℝ} (hk : ∀ z ∈ D, HasFDerivWithinAt (G i) (realCoordinateDifferential (p z) (q z)) D z)
      (hp : ∀ z ∈ D, |p z| ≤ M) (hq : ∀ z ∈ D, |q z| ≤ M) : |G i z - G i w| ≤ 2 * M * dist z w ^ (α : ℝ) :=
    holder_of_lipschitz dist_nonneg α.coe_nonneg hα1 (by linarith) (abs_sub_le_of_partials hD hk hp hq hz hw) hs le_rfl
  rcases lt_or_ge i.val 3 with hi | hi
  · have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcase with rfl | rfl | rfl
    · exact key g1 (fun z hz => h1 z hz 1) (fun z hz => h1 z hz 2)
    · exact key g2 (fun z hz => h1 z hz 3) (fun z hz => h1 z hz 4)
    · exact key g3 (fun z hz => h1 z hz 4) (fun z hz => h1 z hz 5)
  · exact (h2 i hi z hz w hw).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))

/-- The components of a product. -/
def jetProduct (G H : Fin 6 → ℝ × ℝ → ℝ) : Fin 6 → ℝ × ℝ → ℝ :=
  ![fun z => G 0 z * H 0 z, fun z => G 1 z * H 0 z + G 0 z * H 1 z, fun z => G 2 z * H 0 z + G 0 z * H 2 z,
    fun z => G 3 z * H 0 z + G 1 z * H 1 z + (G 1 z * H 1 z + G 0 z * H 3 z),
    fun z => G 4 z * H 0 z + G 1 z * H 2 z + (G 2 z * H 1 z + G 0 z * H 4 z),
    fun z => G 5 z * H 0 z + G 2 z * H 2 z + (G 2 z * H 2 z + G 0 z * H 5 z)]

theorem IsPatchJet.mul (h : IsPatchJet D g G) (h' : IsPatchJet D g' G') :
    IsPatchJet D (fun z => g z * g' z) (jetProduct G G') := by
  obtain ⟨g0, g1, g2, g3⟩ := h
  obtain ⟨g0', g1', g2', g3'⟩ := h'
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · change G 0 z * G' 0 z = _
    rw [g0 z hz, g0' z hz]
  · refine ((g1 z hz).mul (g1' z hz)).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential, jetProduct] <;> ring
  · refine (((g2 z hz).mul (g1' z hz)).add ((g1 z hz).mul (g2' z hz))).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential, jetProduct] <;> ring
  · refine (((g3 z hz).mul (g1' z hz)).add ((g1 z hz).mul (g3' z hz))).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential, jetProduct] <;> ring

theorem IsFullBound.mul (h : IsFullBound α D G M) (h' : IsFullBound α D G' M') (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    IsFullBound α D (jetProduct G G') (8 * (M * M')) := by
  have hMM : 0 ≤ M * M' := mul_nonneg hM hM'
  have b {z} (hz : z ∈ D) (i j) : |G i z * G' j z| ≤ M * M' := by
    rw [abs_mul]
    exact mul_le_mul (h.1 z hz i) (h'.1 z hz j) (abs_nonneg _) hM
  have c {z w} (hz : z ∈ D) (hw : w ∈ D) (i j) : |G i z * G' j z - G i w * G' j w| ≤ 2 * (M * M') * dist z w ^ (α : ℝ) := by
    have e : G i z * G' j z - G i w * G' j w = G i z * (G' j z - G' j w) + (G i z - G i w) * G' j w := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (h.1 z hz i) (h'.2 j z hz w hw) (abs_nonneg _) hM
    have h2 := mul_le_mul (h.2 i z hz w hw) (h'.1 w hw j) (abs_nonneg _) (mul_nonneg hM (Real.rpow_nonneg dist_nonneg _))
    linarith
  have two {a b : ℝ} {X : ℝ} (ha : |a| ≤ X) (hb : |b| ≤ X) : |a + b| ≤ 2 * X := (abs_add_le _ _).trans (by linarith)
  refine ⟨fun z hz i => ?_, fun i z hz w hw => ?_⟩
  · fin_cases i
    · exact (b hz 0 0).trans (by linarith)
    · exact (two (b hz 1 0) (b hz 0 1)).trans (by linarith)
    · exact (two (b hz 2 0) (b hz 0 2)).trans (by linarith)
    · exact (two (two (b hz 3 0) (b hz 1 1)) (two (b hz 1 1) (b hz 0 3))).trans (by linarith)
    · exact (two (two (b hz 4 0) (b hz 1 2)) (two (b hz 2 1) (b hz 0 4))).trans (by linarith)
    · exact (two (two (b hz 5 0) (b hz 2 2)) (two (b hz 2 2) (b hz 0 5))).trans (by linarith)
  · have hr : 0 ≤ M * M' * dist z w ^ (α : ℝ) := mul_nonneg hMM (Real.rpow_nonneg dist_nonneg _)
    have e2 (a b a' b' : ℝ) : a + b - (a' + b') = (a - a') + (b - b') := by ring
    have c2 (i j k l) : |G i z * G' j z + G k z * G' l z - (G i w * G' j w + G k w * G' l w)| ≤
        2 * (2 * (M * M') * dist z w ^ (α : ℝ)) := by
      rw [e2]
      exact two (c hz hw i j) (c hz hw k l)
    have c4 (i j k l i' j' k' l') : |G i z * G' j z + G k z * G' l z + (G i' z * G' j' z + G k' z * G' l' z) -
        (G i w * G' j w + G k w * G' l w + (G i' w * G' j' w + G k' w * G' l' w))| ≤
        2 * (2 * (2 * (M * M') * dist z w ^ (α : ℝ))) := by
      rw [e2]
      exact two (c2 i j k l) (c2 i' j' k' l')
    fin_cases i
    · exact (c hz hw 0 0).trans (by linarith)
    · exact (c2 1 0 0 1).trans (by linarith)
    · exact (c2 2 0 0 2).trans (by linarith)
    · exact (c4 3 0 1 1 1 1 0 3).trans (by linarith)
    · exact (c4 4 0 1 2 2 1 0 4).trans (by linarith)
    · exact (c4 5 0 2 2 2 2 0 5).trans (by linarith)

theorem PatchC2Full.mul (h : PatchC2Full α D g M) (h' : PatchC2Full α D g' M') (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    PatchC2Full α D (fun z => g z * g' z) (8 * (M * M')) := by
  obtain ⟨G, hG, h1⟩ := h
  obtain ⟨G', hG', h1'⟩ := h'
  exact ⟨_, hG.mul hG', h1.mul h1' hM hM'⟩

end

/-- The partial derivative in the direction `v`. -/
def partialD (v : ℝ × ℝ) (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ g z v

/-- The components of a smooth function. -/
def smoothJet (g : ℝ × ℝ → ℝ) : Fin 6 → ℝ × ℝ → ℝ :=
  ![g, partialD (1, 0) g, partialD (0, 1) g, partialD (1, 0) (partialD (1, 0) g), partialD (0, 1) (partialD (1, 0) g),
    partialD (0, 1) (partialD (0, 1) g)]

theorem partialD_contDiff {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (v : ℝ × ℝ) : ContDiff ℝ ∞ (partialD v g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem partialD_comm {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (v w z : ℝ × ℝ) :
    partialD v (partialD w g) z = partialD w (partialD v g) z := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have e (v w : ℝ × ℝ) : partialD v (partialD w g) z = fderiv ℝ (fderiv ℝ g) z v w := by
    have h := h1.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
    change fderiv ℝ (fun y => fderiv ℝ g y w) z v = _
    rw [h.fderiv]
    simp
  rw [e, e]
  exact ((hg.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq v w

theorem smoothJet_isPatchJet {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (D : Set (ℝ × ℝ)) : IsPatchJet D g (smoothJet g) := by
  have h {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (z : ℝ × ℝ) :
      HasFDerivWithinAt k (realCoordinateDifferential (partialD (1, 0) k z) (partialD (0, 1) k z)) D z := by
    have h1 := ((hk.differentiable (by simp)) z).hasFDerivAt
    rw [apply_axis_eq (fderiv ℝ k z)] at h1
    exact h1.hasFDerivWithinAt
  refine ⟨fun _ _ => rfl, fun z _ => h hg z, fun z _ => h (partialD_contDiff hg _) z, fun z _ => ?_⟩
  have h1 := h (partialD_contDiff hg (0, 1)) z
  rwa [partialD_comm hg (1, 0) (0, 1) z] at h1

theorem partialD_eventually_zero {g : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : g =ᶠ[𝓝 z] fun _ => 0) (v : ℝ × ℝ) :
    partialD v g =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  change fderiv ℝ g y v = 0
  rw [hy]
  simp

theorem smoothJet_zero {g : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : g =ᶠ[𝓝 z] fun _ => 0) (i : Fin 6) : smoothJet g i z = 0 := by
  have h1 (v) := partialD_eventually_zero h v
  have h2 (v w) := partialD_eventually_zero (h1 w) v
  fin_cases i
  · exact h.self_of_nhds
  · exact (h1 _).self_of_nhds
  · exact (h1 _).self_of_nhds
  · exact (h2 _ _).self_of_nhds
  · exact (h2 _ _).self_of_nhds
  · exact (h2 _ _).self_of_nhds

/-- A smooth function with compact support has a finite norm on the whole plane. -/
theorem exists_smoothJet_bound {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) : ∃ M : ℝ, 0 ≤ M ∧ ∀ D, IsFullBound α D (smoothJet g) M := by
  have hp {k : ℝ × ℝ → ℝ} (hk : HasCompactSupport k) (v : ℝ × ℝ) : HasCompactSupport (partialD v k) := hk.fderiv_apply ℝ v
  have hjet (i : Fin 6) : ContDiff ℝ ∞ (smoothJet g i) ∧ HasCompactSupport (smoothJet g i) := by
    have a1 (v) := partialD_contDiff hg v
    fin_cases i
    · exact ⟨hg, hs⟩
    · exact ⟨a1 _, hp hs _⟩
    · exact ⟨a1 _, hp hs _⟩
    · exact ⟨partialD_contDiff (a1 _) _, hp (hp hs _) _⟩
    · exact ⟨partialD_contDiff (a1 _) _, hp (hp hs _) _⟩
    · exact ⟨partialD_contDiff (a1 _) _, hp (hp hs _) _⟩
  have hb (i : Fin 6) : ∃ C : ℝ, ∀ z, |smoothJet g i z| ≤ C := by
    obtain ⟨C, hC⟩ := (hjet i).2.exists_bound_of_continuous (hjet i).1.continuous
    exact ⟨C, hC⟩
  have hl (i : Fin 6) : ∃ C : ℝ≥0, LipschitzWith C (smoothJet g i) :=
    ((hjet i).1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).lipschitzWith_of_hasCompactSupport (hjet i).2 (by simp)
  choose C hC using hb
  choose L hL using hl
  have hC0 (i) : 0 ≤ C i := (abs_nonneg _).trans (hC i 0)
  have hsum (i) : 2 * C i + L i ≤ ∑ j, (2 * C j + (L j : ℝ)) :=
    Finset.single_le_sum (f := fun j => 2 * C j + (L j : ℝ)) (fun j _ => by have := hC0 j; positivity) (Finset.mem_univ i)
  have hL0 (i) : (0 : ℝ) ≤ L i := (L i).coe_nonneg
  have hM : 0 ≤ ∑ j, (2 * C j + (L j : ℝ)) := (by have := hC0 0; positivity : 0 ≤ 2 * C 0 + (L 0 : ℝ)).trans (hsum 0)
  refine ⟨_, hM, fun D => ⟨fun z _ i => (hC i z).trans (by linarith [hsum i, hL0 i, hC0 i]), fun i z _ w _ => ?_⟩⟩
  refine holder_of_lipschitz dist_nonneg α.coe_nonneg hα1 hM (B := 2 * C i) ?_ ?_ (by linarith [hsum i, hL0 i])
  · have h := (hL i).dist_le_mul z w
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hsum i, hC0 i]) dist_nonneg)
  · exact (abs_sub _ _).trans (by linarith [hC i z, hC i w])

/-- The components of `log |z|`. -/
def logJet : Fin 6 → ℝ × ℝ → ℝ :=
  ![fun z => Real.log (z.1 ^ 2 + z.2 ^ 2) / 2, fun z => z.1 / (z.1 ^ 2 + z.2 ^ 2), fun z => z.2 / (z.1 ^ 2 + z.2 ^ 2),
    fun z => (z.2 ^ 2 - z.1 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2, fun z => -(2 * z.1 * z.2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2,
    fun z => (z.1 ^ 2 - z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2]

theorem logJet_isPatchJet {D : Set (ℝ × ℝ)} (hD : ∀ z ∈ D, 0 < z.1 ^ 2 + z.2 ^ 2) :
    IsPatchJet D (fun z => Real.log (z.1 ^ 2 + z.2 ^ 2) / 2) logJet := by
  have hx (z : ℝ × ℝ) : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  have hy (z : ℝ × ℝ) : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  have hq (z : ℝ × ℝ) : HasFDerivAt (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) (realCoordinateDifferential (2 * z.1) (2 * z.2)) z := by
    refine (((hx z).pow 2).add ((hy z).pow 2)).congr_fderiv ?_
    ext <;> simp [realCoordinateDifferential]
  have hi (z : ℝ × ℝ) (hz : 0 < z.1 ^ 2 + z.2 ^ 2) := (hasDerivAt_inv hz.ne').comp_hasFDerivAt z (hq z)
  refine ⟨fun _ _ => rfl, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hz0 := (hD z hz).ne'
    have h := ((hq z).log hz0).const_mul (1 / 2)
    refine ((h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => by
      change Real.log _ / 2 = 1 / 2 * Real.log _
      ring)).hasFDerivWithinAt
    ext <;> simp [realCoordinateDifferential, logJet] <;> field_simp
  · have hz0 := (hD z hz).ne'
    have h := (hx z).mul (hi z (hD z hz))
    refine ((h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => div_eq_mul_inv _ _)).hasFDerivWithinAt
    ext <;> simp [realCoordinateDifferential, logJet] <;> field_simp <;> ring
  · have hz0 := (hD z hz).ne'
    have h := (hy z).mul (hi z (hD z hz))
    refine ((h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => div_eq_mul_inv _ _)).hasFDerivWithinAt
    ext <;> simp [realCoordinateDifferential, logJet] <;> field_simp <;> ring

/-- `log |z|` on `ρ ≤ |z| ≤ X`. -/
theorem logJet_bound {ρ X : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hX : 1 ≤ X) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) :
    IsFullBound α {z : ℝ × ℝ | ρ ≤ ‖(⟨z.1, z.2⟩ : ℂ)‖ ∧ ‖(⟨z.1, z.2⟩ : ℂ)‖ ≤ X} logJet (8 * (ρ⁻¹) ^ 3 + 2 * X) := by
  have hi1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ).mpr hρ1
  have p1 : ρ⁻¹ ≤ (ρ⁻¹) ^ 3 := le_self_pow₀ hi1 (by norm_num)
  have p2 : (ρ⁻¹) ^ 2 ≤ (ρ⁻¹) ^ 3 := pow_le_pow_right₀ hi1 (by norm_num)
  have hP : 0 < (ρ⁻¹) ^ 3 := by positivity
  let ζ (z : ℝ × ℝ) : ℂ := ⟨z.1, z.2⟩
  have hsq (z : ℝ × ℝ) : Complex.normSq (ζ z) = z.1 ^ 2 + z.2 ^ 2 := by
    rw [Complex.normSq_apply]
    change z.1 * z.1 + z.2 * z.2 = _
    ring
  have hlog (z : ℝ × ℝ) : logJet 0 z = Real.log ‖ζ z‖ := by
    change Real.log (z.1 ^ 2 + z.2 ^ 2) / 2 = _
    rw [← hsq, Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast
    ring
  have e1 (z : ℝ × ℝ) : logJet 1 z = ((ζ z)⁻¹).re := by rw [Complex.inv_re, hsq]; rfl
  have e2 (z : ℝ × ℝ) : logJet 2 z = -((ζ z)⁻¹).im := by
    rw [Complex.inv_im, hsq]
    change z.2 / _ = -(-z.2 / _)
    ring
  have e3 (z : ℝ × ℝ) (hz : 0 < ‖ζ z‖) : logJet 3 z = -(((ζ z)⁻¹) ^ 2).re ∧ logJet 4 z = (((ζ z)⁻¹) ^ 2).im ∧
      logJet 5 z = (((ζ z)⁻¹) ^ 2).re := by
    have hq : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := by
      rw [← hsq, Complex.normSq_eq_norm_sq]
      positivity
    have r1 : (((ζ z)⁻¹) ^ 2).re = (z.1 ^ 2 - z.2 ^ 2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2 := by
      rw [sq, Complex.mul_re, ← neg_neg (((ζ z)⁻¹).im), ← e2, ← e1]
      change z.1 / _ * (z.1 / _) - -(z.2 / _) * -(z.2 / _) = _
      field_simp
    have r2 : (((ζ z)⁻¹) ^ 2).im = -(2 * z.1 * z.2) / (z.1 ^ 2 + z.2 ^ 2) ^ 2 := by
      rw [sq, Complex.mul_im, ← neg_neg (((ζ z)⁻¹).im), ← e2, ← e1]
      change z.1 / _ * -(z.2 / _) + -(z.2 / _) * (z.1 / _) = _
      field_simp
      ring
    refine ⟨?_, r2.symm, r1.symm⟩
    rw [r1]
    change (z.2 ^ 2 - z.1 ^ 2) / _ = _
    ring
  have hinv {z : ℝ × ℝ} (hz : ρ ≤ ‖ζ z‖) : ‖(ζ z)⁻¹‖ ≤ ρ⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hρ hz
  have hne {z : ℝ × ℝ} (hz : ρ ≤ ‖ζ z‖) : ζ z ≠ 0 := norm_pos_iff.mp (hρ.trans_le hz)
  have hdζ (z w : ℝ × ℝ) : ‖ζ z - ζ w‖ ≤ 2 * dist z w := by
    have h := dist_symm_le z w
    rw [dist_eq_norm] at h
    exact h
  have hd1 {z w : ℝ × ℝ} (hz : ρ ≤ ‖ζ z‖) (hw : ρ ≤ ‖ζ w‖) : ‖(ζ z)⁻¹ - (ζ w)⁻¹‖ ≤ 2 * (ρ⁻¹) ^ 2 * dist z w := by
    have e : (ζ z)⁻¹ - (ζ w)⁻¹ = (ζ z)⁻¹ * (ζ w - ζ z) * (ζ w)⁻¹ := by
      have := hne hz
      have := hne hw
      field_simp
    rw [e, norm_mul, norm_mul, norm_sub_rev]
    calc _ ≤ ρ⁻¹ * (2 * dist z w) * ρ⁻¹ := by
          gcongr
          · exact hinv hz
          · exact hdζ z w
          · exact hinv hw
      _ = _ := by ring
  have hd2 {z w : ℝ × ℝ} (hz : ρ ≤ ‖ζ z‖) (hw : ρ ≤ ‖ζ w‖) : ‖((ζ z)⁻¹) ^ 2 - ((ζ w)⁻¹) ^ 2‖ ≤ 4 * (ρ⁻¹) ^ 3 * dist z w := by
    have e : ((ζ z)⁻¹) ^ 2 - ((ζ w)⁻¹) ^ 2 = ((ζ z)⁻¹ - (ζ w)⁻¹) * ((ζ z)⁻¹ + (ζ w)⁻¹) := by ring
    rw [e, norm_mul]
    calc _ ≤ 2 * (ρ⁻¹) ^ 2 * dist z w * (ρ⁻¹ + ρ⁻¹) :=
          mul_le_mul (hd1 hz hw) ((norm_add_le _ _).trans (add_le_add (hinv hz) (hinv hw))) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hs2 {z : ℝ × ℝ} (hz : ρ ≤ ‖ζ z‖) : ‖((ζ z)⁻¹) ^ 2‖ ≤ (ρ⁻¹) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hinv hz) 2
  -- values
  have hv {z : ℝ × ℝ} (hz : ρ ≤ ‖ζ z‖) (hzX : ‖ζ z‖ ≤ X) (i : Fin 6) : |logJet i z| ≤ (ρ⁻¹) ^ 3 + X := by
    have hz0 := hρ.trans_le hz
    obtain ⟨c3, c4, c5⟩ := e3 z hz0
    fin_cases i
    · change |logJet 0 z| ≤ _
      rw [hlog, abs_le]
      have h1 := Real.log_le_sub_one_of_pos hz0
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hz0)
      rw [Real.log_inv] at h2
      have h3 : (‖ζ z‖)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ hz
      constructor <;> linarith
    · change |logJet 1 z| ≤ _
      rw [e1]
      linarith [Complex.abs_re_le_norm (ζ z)⁻¹, hinv hz]
    · change |logJet 2 z| ≤ _
      rw [e2, abs_neg]
      linarith [Complex.abs_im_le_norm (ζ z)⁻¹, hinv hz]
    · change |logJet 3 z| ≤ _
      rw [c3, abs_neg]
      linarith [Complex.abs_re_le_norm (((ζ z)⁻¹) ^ 2), hs2 hz]
    · change |logJet 4 z| ≤ _
      rw [c4]
      linarith [Complex.abs_im_le_norm (((ζ z)⁻¹) ^ 2), hs2 hz]
    · change |logJet 5 z| ≤ _
      rw [c5]
      linarith [Complex.abs_re_le_norm (((ζ z)⁻¹) ^ 2), hs2 hz]
  have hl {z w : ℝ × ℝ} (hz : ρ ≤ ‖ζ z‖) (hw : ρ ≤ ‖ζ w‖) (i : Fin 6) :
      |logJet i z - logJet i w| ≤ 4 * (ρ⁻¹) ^ 3 * dist z w := by
    obtain ⟨c3, c4, c5⟩ := e3 z (hρ.trans_le hz)
    obtain ⟨c3', c4', c5'⟩ := e3 w (hρ.trans_le hw)
    have hd0 : 0 ≤ dist z w := dist_nonneg
    have q1 : 2 * (ρ⁻¹) ^ 2 * dist z w ≤ 4 * (ρ⁻¹) ^ 3 * dist z w := mul_le_mul_of_nonneg_right (by linarith) hd0
    have b1 := (hd1 hz hw).trans q1
    have b2 := hd2 hz hw
    fin_cases i
    · change |logJet 0 z - logJet 0 w| ≤ _
      rw [hlog, hlog]
      refine (abs_log_sub_le_of_radius_lower hρ hz hw).trans ?_
      have h1 : |‖ζ z‖ - ‖ζ w‖| ≤ 2 * dist z w := (abs_norm_sub_norm_le _ _).trans (hdζ z w)
      calc _ ≤ 1 / ρ * (2 * dist z w) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * ρ⁻¹ * dist z w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hd0
    · change |logJet 1 z - logJet 1 w| ≤ _
      rw [e1, e1, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans b1
    · change |logJet 2 z - logJet 2 w| ≤ _
      rw [e2, e2, neg_sub_neg, abs_sub_comm, ← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans b1
    · change |logJet 3 z - logJet 3 w| ≤ _
      rw [c3, c3', neg_sub_neg, abs_sub_comm, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans b2
    · change |logJet 4 z - logJet 4 w| ≤ _
      rw [c4, c4', ← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans b2
    · change |logJet 5 z - logJet 5 w| ≤ _
      rw [c5, c5', ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans b2
  refine ⟨fun z hz i => (hv hz.1 hz.2 i).trans (by linarith), fun i z hz w hw => ?_⟩
  refine holder_of_lipschitz dist_nonneg α.coe_nonneg hα1 (by positivity) (B := 2 * ((ρ⁻¹) ^ 3 + X)) ?_ ?_ (by linarith)
  · exact (hl hz.1 hw.1 i).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  · exact (abs_sub _ _).trans (by linarith [hv hz.1 hz.2 i, hv hw.1 hw.2 i])

end Steklov.Realization.Analytic
