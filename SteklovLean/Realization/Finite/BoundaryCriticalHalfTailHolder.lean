module

public import SteklovLean.Realization.Finite.BoundaryCriticalInverseLogHolder

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- The actual inverse changes the literal closed physical half-tail by a
quadratic scaled Hölder remainder uniformly along the entire critical branch. -/
theorem criticalBranch_physical_halfTail_comparison_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      let T := fun z : ℂ => boundaryPoleNativeHalfTail c (W (z.re,z.im)) -
        boundaryPoleNativeHalfTail 1 (z.re,z.im)
      ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ T ∧
        scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ T ≤ C*ρ^2 ∧
        ∀ z ∈ complexHalfAnnulus ρ (2*ρ), H (W (z.re,z.im)) = (z.re,z.im) ∧
          ‖W (z.re,z.im)‖ ≤ 4*‖(z.re,z.im)‖ := by
  obtain ⟨r,δ,C,hr,hδ,hC,hbound⟩ := criticalBranch_physical_inverse_argument_holder k hα hα1
  let P := {d : ℝ // 0 < d ∧ d ≤ 1/2} × Real.Angle
  let W (p : P) : ℝ × ℝ → ℝ × ℝ :=
    let c := realizationCriticalParameter p.1.1
    let H := nativeBoundaryHorizontal c p.2.toReal
    let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
    let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
    fun x => G (c⁻¹ • x)
  let A (p : P) (z : ℂ) := realizationCriticalParameter p.1.1*(W p (z.re,z.im)).1-z.re
  let B (p : P) (z : ℂ) := realizationCriticalParameter p.1.1*(W p (z.re,z.im)).2-z.im
  let J (p : P) (z : ℂ) := Complex.arg (Complex.mk (W p (z.re,z.im)).1 (W p (z.re,z.im)).2)-Complex.arg z
  let Y (p : P) (z : ℂ) := realizationCriticalParameter p.1.1*(W p (z.re,z.im)).2
  have hA : UniformPhysicalRateHolder k α A (fun ρ => ρ^2) := by
    refine ⟨δ,C,hδ,hC,?_⟩
    intro p ρ hρ hρδ
    have hh := hbound p.1.1 p.1.2.1 p.1.2.2 p.2 ρ hρ hρδ
    exact ⟨hh.2.2.2.1,hh.2.2.2.2.1⟩
  have hB : UniformPhysicalRateHolder k α B (fun ρ => ρ^2) := by
    refine ⟨δ,C,hδ,hC,?_⟩
    intro p ρ hρ hρδ
    have hh := hbound p.1.1 p.1.2.1 p.1.2.2 p.2 ρ hρ hρδ
    exact ⟨hh.2.2.2.2.2.1,hh.2.2.2.2.2.2⟩
  have hJ : UniformPhysicalRateHolder k α J (fun ρ => ρ) := by
    refine ⟨δ,C,hδ,hC,?_⟩
    intro p ρ hρ hρδ
    have hh := hbound p.1.1 p.1.2.1 p.1.2.2 p.2 ρ hρ hρδ
    exact ⟨hh.1,hh.2.1⟩
  have hArg : UniformPhysicalRateHolder k α (fun _ : P => Complex.arg) (fun _ => 1) := by
    apply uniformPhysicalRateHolder_const
    obtain ⟨D,hD,h⟩ := physicalHalfAngle_complex_closed_holder k hα hα1
    exact ⟨1,D,by norm_num,hD,fun ρ hρ _ => by simpa using h ρ hρ⟩
  have hIm : UniformPhysicalRateHolder k α (fun _ : P => fun z : ℂ => z.im) (fun ρ => ρ) := by
    apply uniformPhysicalRateHolder_const
    have hs (z : ℂ) (_ : 0 ≤ z.re) (_ : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℂ => z.im) z :=
      Complex.imCLM.contDiff.contDiffAt
    have he (ρ : ℝ) (_ : 0 < ρ) (z : ℂ) : (ρ • z).im = ρ^1*z.im := by simp
    obtain ⟨D,hD,h⟩ := physicalHalfAnnulus_homogeneous_closed_holder (fun z : ℂ => z.im) 1 k hα hα1 hs he
    exact ⟨1,D,by norm_num,hD,fun ρ hρ _ => by simpa using h ρ hρ⟩
  have hBl : UniformPhysicalRateHolder k α B (fun ρ => ρ) := by
    obtain ⟨ε,D,hε,hD,h⟩ := hB
    refine ⟨min ε 1,D,lt_min hε (by norm_num),hD,?_⟩
    intro p ρ hρ hρε
    have hh := h p ρ hρ (hρε.trans_le (min_le_left _ _))
    have hρ1 : ρ ≤ 1 := (hρε.trans_le (min_le_right _ _)).le
    exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_left (by nlinarith) hD.le)⟩
  have hY := uniformPhysicalRateHolder_add hIm hBl
  have heY : (fun p => (fun z : ℂ => z.im)+B p) = Y := by funext p z; dsimp [B,Y]; ring
  rw [heY] at hY
  have hBA := uniformPhysicalRateHolder_mul (fun ρ _ => sq_nonneg ρ) hB hArg
  have hYJ := uniformPhysicalRateHolder_mul (fun ρ hρ => hρ.le) hY hJ
  have hBA' : UniformPhysicalRateHolder k α (fun p z => B p z*Complex.arg z) (fun ρ => ρ^2) := by simpa using hBA
  have hYJ' : UniformPhysicalRateHolder k α (fun p z => Y p z*J p z) (fun ρ => ρ^2) := by simpa [pow_two] using hYJ
  have hsum := uniformPhysicalRateHolder_add (uniformPhysicalRateHolder_add hA hBA') hYJ'
  obtain ⟨ε,D,hε,hD,hrest⟩ := uniformPhysicalRateHolder_neg hsum
  refine ⟨r,min δ ε,D,hr,lt_min hδ hε,hD,?_⟩
  intro d hd hdhalf φ
  dsimp only
  intro ρ hρ hρε
  let p : P := (⟨d,hd,hdhalf⟩,φ)
  let S := complexHalfAnnulus ρ (2*ρ)
  have hgeom := hbound d hd hdhalf φ ρ hρ (hρε.trans_le (min_le_left _ _))
  have hrem := hrest p ρ hρ (hρε.trans_le (min_le_right _ _))
  let T : ℂ → ℝ := fun z => boundaryPoleNativeHalfTail (realizationCriticalParameter d) (W p (z.re,z.im)) -
    boundaryPoleNativeHalfTail 1 (z.re,z.im)
  have heq : EqOn (fun z => -((A p z+B p z*Complex.arg z)+Y p z*J p z)) T S := by
    intro z hz
    have hzne : z ≠ 0 := norm_pos_iff.mp (hρ.trans_le hz.1.1)
    have hg := hgeom.2.2.1 z hz
    have hside : 0 ≤ (W p (z.re,z.im)).1 := hg.2.1.mpr hz.2
    have hc : 0 < realizationCriticalParameter d := by
      have hh := realizationCriticalParameter_ge_half hdhalf
      linarith
    have hc1 : realizationCriticalParameter d < 1 :=
      (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
    have hbase : nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal 0 = 0 := by
      simp [nativeBoundaryHorizontal,articleHorizontalProjection,articleAnnulusVerticalParam,
        articleAnnulusVerticalCoordinates,articleActualAnnulusChart_center hc hc1]
    have hwne : W p (z.re,z.im) ≠ 0 := by
      intro hw
      have hh := hg.1
      change nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal (W p (z.re,z.im)) = (z.re,z.im) at hh
      rw [hw,hbase] at hh
      have hre : z.re = 0 := by have := congrArg Prod.fst hh; simpa using this.symm
      have him : z.im = 0 := by have := congrArg Prod.snd hh; simpa using this.symm
      exact hzne (Complex.ext hre him)
    have hwzne : Complex.mk (W p (z.re,z.im)).1 (W p (z.re,z.im)).2 ≠ 0 := by
      intro hh; apply hwne
      have h1 := congrArg Complex.re hh
      have h2 := congrArg Complex.im hh
      ext
      · simpa using h1
      · simpa using h2
    have ht1 := boundaryPoleNativeHalfTail_eq_complexArg 1 hz.2 hzne
    have ht2 := boundaryPoleNativeHalfTail_eq_complexArg (realizationCriticalParameter d)
      (z := Complex.mk (W p (z.re,z.im)).1 (W p (z.re,z.im)).2) hside hwzne
    dsimp [T,A,B,Y,J,p]
    rw [ht1,ht2]
    ring
  have hn := congrArg ENNReal.toReal (eScaledHolderNorm_congr S k α ρ heq)
  change scaledHolderNorm S k α ρ (fun z => -((A p z+B p z*Complex.arg z)+Y p z*J p z)) = scaledHolderNorm S k α ρ T at hn
  refine ⟨hrem.1.congr heq,?_,?_⟩
  · rw [← hn]
    exact hrem.2
  · intro z hz
    exact ⟨(hgeom.2.2.1 z hz).1,(hgeom.2.2.1 z hz).2.2⟩


end SteklovLean.Realization.Finite
