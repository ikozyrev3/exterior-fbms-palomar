module

public import SteklovLean.Realization.Analytic.CoefficientComparison
public import SteklovLean.Realization.Analytic.SheetJetDifference

@[expose] public section

/-! **The jet of a height on a patch of the sheet.** On the patch `v ↦ (t + r v₁, θ + r v₂)` with `r` at most the distance to every centre, the height has
`C^{2,α}` norm at most `C M`, where `M` is its norm on the sheet. The patches may cross the pieces in the definition of the norm. These are the jets to
which the comparisons of the charts on patches are applied. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric
local instance localInstance_eaea5183_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {ι : Type*} {α : ℝ≥0} {δ a S : ℝ} {τ c Sh κ : ι → ℝ} {u : ℝ × ℝ → ℝ} {M : ℝ}

/-- The order of the components of a jet. -/
def jetOrder : Fin 6 → ℕ := ![0, 1, 1, 2, 2, 2]

/-- The patch at `(t, θ)` of size `r`. -/
def patchPoint (t θ r : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (t + r * v.1, θ + r * v.2)

/-- The jet of `u` in the coordinates of a patch. -/
def patchJet (t θ r : ℝ) (u : ℝ × ℝ → ℝ) (m : Fin 6) (v : ℝ × ℝ) : ℝ := r ^ jetOrder m * smoothJet u m (patchPoint t θ r v)

theorem dist_patchPoint {t θ r : ℝ} (hr : 0 ≤ r) (v w : ℝ × ℝ) : dist (patchPoint t θ r v) (patchPoint t θ r w) = r * dist v w := by
  have k (x a b : ℝ) : |x + r * a - (x + r * b)| = r * |a - b| := by
    rw [show x + r * a - (x + r * b) = r * (a - b) by ring, abs_mul, abs_of_nonneg hr]
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, mul_max_of_nonneg _ _ hr]
  simp only [patchPoint, k]


variable [Finite ι]

/-- Sizes on the whole sheet. -/
theorem IsSheetHeight.size_jet (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hP : SheetPieces a S τ c Sh κ)
    (hu : IsSheetHeight α δ a S τ c Sh κ u M) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {p : ℝ × ℝ} (hp : p ∈ openSheet a τ c Sh) {r : ℝ}
    (hr : IsScaleAt τ c r p) (m : Fin 6) : r ^ jetOrder m * |smoothJet u m p| ≤ 4 * M := by
  rcases le_or_gt p.1 S with h | h
  · obtain ⟨h0, h1, h2⟩ := hu.size hα hP hp h hr
    fin_cases m
    · change r ^ 0 * |u p| ≤ _
      rw [pow_zero, one_mul]; linarith
    · change r ^ 1 * _ ≤ _
      rw [pow_one]; exact h1 1 (by decide) (by decide)
    · change r ^ 1 * _ ≤ _
      rw [pow_one]; exact h1 2 (by decide) (by decide)
    · exact h2 3 (by decide)
    · exact h2 4 (by decide)
    · exact h2 5 (by decide)
  · obtain ⟨-, -, l, w, hl, hw, hbw⟩ := hu.bound
    obtain ⟨h0, h1, -⟩ := end_bounds hα1 hδ hδ1 hM hw hbw h.le (hu.regular p hp)
    have hE : Real.exp (-δ * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr.pos.le hr.le_one)).trans ?_
    by_cases hm : 1 ≤ m.val
    · exact (h1 m hm).trans (mul_le_of_le_one_left (by linarith) hE)
    · obtain rfl : m = 0 := by omega
      change |u p| ≤ _
      have h3 : |u p| ≤ |u p - l| + |l| := by simpa using abs_add_le (u p - l) l
      have h4 := h0.trans (mul_le_of_le_one_left hM hE)
      linarith

/-- **The height on a patch.** -/
theorem IsSheetHeight.patch_bound (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hM : 0 ≤ M) (hP : SheetPieces a S τ c Sh κ)
    (hu : IsSheetHeight α δ a S τ c Sh κ u M) (hS : 0 ≤ S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {t θ r : ℝ} {D : Set (ℝ × ℝ)} (hr : 0 < r) (hr1 : r ≤ 1)
    (hD : ∀ v ∈ D, patchPoint t θ r v ∈ openSheet a τ c Sh ∧ ∀ j, r ≤ holeDist (τ j) (c j) (patchPoint t θ r v)) (m : Fin 6) :
    HB D (hd α) (27200 * M) (patchJet t θ r u m) := by
  have hs (v) (hv : v ∈ D) : IsScaleAt τ c r (patchPoint t θ r v) := ⟨hr, hr1, (hD v hv).2⟩
  have hb (v) (hv : v ∈ D) : |patchJet t θ r u m v| ≤ 4 * M := by
    unfold patchJet
    rw [abs_mul, abs_of_pos (pow_pos hr _)]
    exact hu.size_jet hα hα1 hM hP hS hδ hδ1 (hD v hv).1 (hs v hv) m
  refine ⟨fun v hv => (hb v hv).trans (by linarith), fun v hv w hw => ?_⟩
  have d0 : 0 ≤ dist v w := dist_nonneg
  have P0 : 0 ≤ dist v w ^ (α : ℝ) := Real.rpow_nonneg d0 _
  unfold hd
  rcases le_or_gt (16 * dist v w) 1 with h | h
  · have e : dist (patchPoint t θ r v) (patchPoint t θ r w) / r = dist v w := by rw [dist_patchPoint hr.le, mul_div_cancel_left₀ _ hr.ne']
    have J : JetClose u r (1360 * M * dist v w ^ (α : ℝ)) (patchPoint t θ r v) (patchPoint t θ r w) := by
      by_cases hend : (patchPoint t θ r v).1 < S ∨ (patchPoint t θ r w).1 < S
      · have := hu.close hα hα1 hM hP hS hδ hδ1 (hD v hv).1 (hD w hw).1 hend (hs v hv) (by rw [dist_patchPoint hr.le]; nlinarith)
        rwa [e] at this
      · push Not at hend
        have h1 := hu.close_end hα1 hM hP hδ hδ1 hend.1 hend.2 hr hr1 (by rw [dist_patchPoint hr.le]; nlinarith)
        rw [e] at h1
        refine h1.mono (mul_le_mul_of_nonneg_right ?_ P0)
        have hE : Real.exp (-δ * (patchPoint t θ r v).1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hend.1])
        exact (mul_le_of_le_one_left (by linarith) hE).trans (by linarith)
    have hMP := mul_nonneg hM P0
    unfold patchJet
    rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hr _)]
    fin_cases m
    · change r ^ 0 * |u _ - u _| ≤ _
      rw [pow_zero, one_mul]; exact J.value.trans (by linarith)
    · change r ^ 1 * _ ≤ _
      rw [pow_one]; exact J.first.trans (by linarith)
    · change r ^ 1 * _ ≤ _
      rw [pow_one]; exact J.angular.trans (by linarith)
    · exact (J.second 3 (by decide)).trans (by linarith)
    · exact (J.second 4 (by decide)).trans (by linarith)
    · exact (J.second 5 (by decide)).trans (by linarith)
  · have h1 : (1 : ℝ) / 16 ≤ dist v w ^ (α : ℝ) := by
      rcases le_or_gt (dist v w) 1 with h2 | h2
      · have := le_rpow_of_le_one d0 h2 hα1
        linarith
      · have := Real.one_le_rpow h2.le hα.le
        linarith
    refine (abs_sub _ _).trans ?_
    linarith [hb v hv, hb w hw, mul_le_mul_of_nonneg_left h1 hM]


end Steklov.Realization.Analytic
