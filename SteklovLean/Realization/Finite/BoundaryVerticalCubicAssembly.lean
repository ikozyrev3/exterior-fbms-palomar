module

public import SteklovLean.Realization.Finite.BoundaryVerticalSplit

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Physical Taylor remainder on a fixed half-disk, with the actual
one-sided derivative and a common constant on all smaller half-annuli. -/
def PhysicalCenteredEstimate (δ K α : ℝ) (P : ℝ × ℝ → ℝ) : Prop :=
  let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
  let L := fderivWithin ℝ P T 0
  let Q := fun z : ℂ => P (z.re,z.im)-(P 0+L (z.re,z.im))
  HasFDerivWithinAt P L T 0 ∧ ∀ r : ℝ, 0 < r → r < δ/8 →
    MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
    scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*r^2*(1+|Real.log r|)

theorem PhysicalCenteredEstimate.restrict {δ b K α : ℝ} {P G : ℝ × ℝ → ℝ}
    (hp : PhysicalCenteredEstimate b K α P) (hδ : 0 < δ) (hb : δ ≤ b)
    (he : EqOn G P (Metric.closedBall 0 δ ∩ {x | 0 ≤ x.1})) :
    PhysicalCenteredEstimate δ K α G := by
  let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
  let U := Metric.closedBall (0:ℝ × ℝ) b ∩ {x | 0 ≤ x.1}
  have hsub : T ⊆ U := fun _ hx => ⟨closedBall_subset_closedBall hb hx.1,hx.2⟩
  have ht : (0:ℝ × ℝ) ∈ T := by simp [T,hδ.le]
  have hd := (hp.1.mono hsub).congr' he ht
  have hl := hd.fderivWithin (nativeClosedHalfDisk_uniqueDiffOn hδ 0 ht)
  refine ⟨hd.differentiableWithinAt.hasFDerivWithinAt,?_⟩
  intro r hr hrδ
  let S := complexHalfAnnulus r (2*r)
  let Q := fun z : ℂ => P (z.re,z.im)-(P 0+fderivWithin ℝ P U 0 (z.re,z.im))
  let Y := fun z : ℂ => G (z.re,z.im)-(G 0+fderivWithin ℝ G T 0 (z.re,z.im))
  have heq : EqOn Q Y S := by
    intro z hz
    have hx : (z.re,z.im) ∈ T := by
      refine ⟨?_,hz.2⟩
      rw [mem_closedBall,dist_zero_right]
      have hh : ‖(z.re,z.im)‖ ≤ ‖z‖ := by
        simpa [Prod.norm_def,Real.norm_eq_abs] using
          (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
      linarith [hz.1.2]
    change fderivWithin ℝ G T 0 = fderivWithin ℝ P U 0 at hl
    dsimp only [Q,Y]
    rw [he hx,he ht,hl]
  have hh := hp.2 r hr (by linarith)
  refine ⟨hh.1.congr heq,?_⟩
  exact (congrArg ENNReal.toReal (eScaledHolderNorm_congr S 4 α r heq)).symm.le.trans hh.2

theorem PhysicalCenteredEstimate.add {δ B C α : ℝ} {P G : ℝ × ℝ → ℝ}
    (hp : PhysicalCenteredEstimate δ B α P) (hg : PhysicalCenteredEstimate δ C α G)
    (hδ : 0 < δ) : PhysicalCenteredEstimate δ (B+C) α (P+G) := by
  let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
  let Q := fun (F : ℝ × ℝ → ℝ) (z : ℂ) =>
    F (z.re,z.im)-(F 0+fderivWithin ℝ F T 0 (z.re,z.im))
  have h := hp.1.add hg.1
  have hl := h.fderivWithin (nativeClosedHalfDisk_uniqueDiffOn hδ 0 (by simp [hδ.le]))
  have he : Q (P+G) = Q P + Q G := by
    funext z
    dsimp only [Q,T]
    rw [hl]
    simp only [Pi.add_apply,add_apply]
    ring
  refine ⟨h.differentiableWithinAt.hasFDerivWithinAt,?_⟩
  intro r hr hrδ
  have h1 := hp.2 r hr hrδ
  have h2 := hg.2 r hr hrδ
  let S := complexHalfAnnulus r (2*r)
  have hu : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  change MemScaledHolder S 4 α r (Q (P+G)) ∧ scaledHolderNorm S 4 α r (Q (P+G)) ≤ _
  rw [he]
  exact ⟨h1.1.add h2.1 hu,(scaledHolderNorm_add_le hu h1.1 h2.1).trans
    ((add_le_add h1.2 h2.2).trans (by apply le_of_eq; ring))⟩

/-- The entire vertical cubic Fourier series, with its own physical
one-sided first jet, uniformly on the critical branch. -/
theorem criticalBranch_verticalCubic_centered_holder
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ R δ K : ℝ, 0 < R ∧ 0 < δ ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧
        (0 ≤ (W x).1 ↔ 0 ≤ x.1)) ∧
      PhysicalCenteredEstimate δ K α (fun x => nativeBoundaryVerticalDenom c φ.toReal (W x) *
        boundaryPoleCubicSeries c (W x).1 (W x).2) := by
  obtain ⟨R,b,B,hR,hb,hB,h7⟩ := criticalBranch_verticalSeventh_centered_holder hα hα1
  obtain ⟨ε,hε,hu⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  let M := fun (m : ℕ) (d : ℝ) (φ : Real.Angle) (q : ℝ × ℝ) =>
    verticalModeWeight (signedCubicModeWeight m) d φ q *
      boundaryDampedCosinePowerSeries (m+2) q.1 q.2
  have mode (m : ℕ) (hm : 1 ≤ m) (hm4 : m ≤ 4) :
      ∃ t C : ℝ, 0 < t ∧ 0 < C ∧
        ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
        ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
        (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ,
          nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal (W x) = x ∧
            ‖W x‖ ≤ 4*‖x‖) → PhysicalCenteredEstimate δ C α (M m d φ ∘ W) := by
    obtain ⟨s,t,C,_,ht,hC,hh⟩ := signedCubicMode_physical_centered_holder hm hm4 hα hα1
    refine ⟨min t (ε/2),C,by positivity,hC,?_⟩
    intro d hd hdhalf φ δ hδ hdt W hw
    let c := realizationCriticalParameter d
    let H := nativeBoundaryHorizontal c φ.toReal
    let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
    let V := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 s) (c⁻¹ • x)
    have hv := hh d hd hdhalf φ
    have hp : PhysicalCenteredEstimate t C α (M m d φ ∘ V) := hv.2
    have hle := hdt.trans (min_le_left _ _)
    apply hp.restrict hδ hle
    intro x hx
    have hsmall : ‖x‖ < ε := by
      have hx' : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1
      linarith [hdt.trans (min_le_right _ _)]
    have h1 := hw x hx.1
    have h2 := hv.1 x (closedBall_subset_closedBall hle hx.1)
    exact congrArg (M m d φ) (hu d hd hdhalf φ x (W x) (V x) hsmall h1.2 h2.2 h1.1 h2.1)
  obtain ⟨t₁,C₁,ht₁,hC₁,h₁⟩ := mode 1 (by decide) (by decide)
  obtain ⟨t₂,C₂,ht₂,hC₂,h₂⟩ := mode 2 (by decide) (by decide)
  obtain ⟨t₃,C₃,ht₃,hC₃,h₃⟩ := mode 3 (by decide) (by decide)
  obtain ⟨t₄,C₄,ht₄,hC₄,h₄⟩ := mode 4 (by decide) (by decide)
  let δ := min b (min (min t₁ t₂) (min t₃ t₄))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hle : δ ≤ b := min_le_left _ _
  have h12 : δ ≤ min t₁ t₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h34 : δ ≤ min t₃ t₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,δ,C₁+C₂+C₃+C₄+B,hR,hδ,by positivity,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
  let Y := fun x => nativeBoundaryVerticalDenom c φ.toReal (W x) *
    boundaryPoleCubicSeventhResidual c (W x).1 (W x).2
  obtain ⟨hw,hY,hbound⟩ := h7 d hd hdhalf φ
  have hg (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall 0 δ) :=
    hw x (closedBall_subset_closedBall hle hx)
  have geom : ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ :=
    fun x hx => ⟨(hg x hx).1,(hg x hx).2.1⟩
  refine ⟨fun x hx => ⟨(geom x hx).1,(geom x hx).2,(hg x hx).2.2.2⟩,?_⟩
  have hy : PhysicalCenteredEstimate b B α Y := by
    refine ⟨((hY 0 (by simp [hb.le])).differentiableWithinAt (by norm_num)).hasFDerivWithinAt,?_⟩
    intro r hr hrb
    have hh := hbound r hr hrb
    exact ⟨hh.1,hh.2.trans (le_mul_of_one_le_right (by positivity) (by simp))⟩
  have p1 := h₁ d hd hdhalf φ δ hδ (h12.trans (min_le_left _ _)) W geom
  have p2 := h₂ d hd hdhalf φ δ hδ (h12.trans (min_le_right _ _)) W geom
  have p3 := h₃ d hd hdhalf φ δ hδ (h34.trans (min_le_left _ _)) W geom
  have p4 := h₄ d hd hdhalf φ δ hδ (h34.trans (min_le_right _ _)) W geom
  have p7 : PhysicalCenteredEstimate δ B α Y := hy.restrict hδ hle (fun _ _ => rfl)
  have total := (((p1.add p2 hδ).add p3 hδ).add p4 hδ).add p7 hδ
  apply total.restrict hδ le_rfl
  intro x hx
  exact verticalCubicSeries_signed_modes hd hdhalf φ (W x) ((hg x hx.1).2.2.2.mpr hx.2)


theorem PhysicalCenteredEstimate.smul {δ K α : ℝ} {P : ℝ × ℝ → ℝ}
    (hp : PhysicalCenteredEstimate δ K α P) (hδ : 0 < δ) (a : ℝ) :
    PhysicalCenteredEstimate δ (|a| * K) α (a • P) := by
  let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
  let Q := fun (F : ℝ × ℝ → ℝ) (z : ℂ) =>
    F (z.re,z.im)-(F 0+fderivWithin ℝ F T 0 (z.re,z.im))
  have h := hp.1.const_smul a
  have hl := h.fderivWithin (nativeClosedHalfDisk_uniqueDiffOn hδ 0 (by simp [hδ.le]))
  have he : Q (a • P) = a • Q P := by
    funext z
    dsimp only [Q,T]
    rw [hl]
    simp only [Pi.smul_apply,smul_apply,smul_eq_mul]
    ring
  refine ⟨h.differentiableWithinAt.hasFDerivWithinAt,?_⟩
  intro r hr hrδ
  have hh := hp.2 r hr hrδ
  let S := complexHalfAnnulus r (2*r)
  have hu : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  change MemScaledHolder S 4 α r (Q (a • P)) ∧ scaledHolderNorm S 4 α r (Q (a • P)) ≤ _
  rw [he]
  refine ⟨hh.1.const_smul hu a,?_⟩
  rw [scaledHolderNorm_smul S hu hh.1,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hh.2 (abs_nonneg a)).trans (by apply le_of_eq; ring)

/-- The inverse need only be specified on the physical closed half-disk. -/
theorem criticalBranch_verticalCubic_weighted_on_inverse
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t K : ℝ, 0 < t ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ δ : ℝ, 0 < δ → δ ≤ t → ∀ W : ℝ × ℝ → ℝ × ℝ,
      let c := realizationCriticalParameter d
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1},
        nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) →
      ∀ a : ℝ, PhysicalCenteredEstimate δ (|a| * K) α
        (fun x => a * (nativeBoundaryVerticalDenom c φ.toReal (W x) *
          boundaryPoleCubicSeries c (W x).1 (W x).2)) := by
  obtain ⟨R,b,K,_,hb,hK,hv⟩ := criticalBranch_verticalCubic_centered_holder hα hα1
  obtain ⟨ε,hε,hu⟩ := criticalBranch_physical_rightInverses_uniform_unique (K := 4) (by norm_num)
  refine ⟨min b (ε/2),K,by positivity,hK,?_⟩
  intro d hd hdhalf φ δ hδ hdt W c hw a
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let V := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
  let M := fun w : ℝ × ℝ => nativeBoundaryVerticalDenom c φ.toReal w *
    boundaryPoleCubicSeries c w.1 w.2
  have hh := hv d hd hdhalf φ
  have hp : PhysicalCenteredEstimate b K α (M ∘ V) := hh.2
  have hle := hdt.trans (min_le_left _ _)
  apply PhysicalCenteredEstimate.smul (P := M ∘ W) _ hδ a
  apply hp.restrict hδ hle
  intro x hx
  have hsmall : ‖x‖ < ε := by
    have hx' : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1
    linarith [hdt.trans (min_le_right _ _)]
  have h1 := hw x hx
  have h2 := hh.1 x (closedBall_subset_closedBall hle hx.1)
  exact congrArg M (hu d hd hdhalf φ x (W x) (V x) hsmall h1.2 h2.2.1 h1.1 h2.1)


end SteklovLean.Realization.Finite
