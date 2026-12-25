module

public import SteklovLean.Realization.Finite.BoundaryPhysicalRateAlgebra

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- A scaled Hölder rate with one radius and one constant for an entire family. -/
def UniformPhysicalRateHolder {P : Type*} (k : ℕ) (α : ℝ)
    (f : P → ℂ → ℝ) (rate : ℝ → ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ p : P, ∀ r : ℝ, 0 < r → r < ε →
    MemScaledHolder (complexHalfAnnulus r (2*r)) k α r (f p) ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r (f p) ≤ C*rate r

theorem uniformPhysicalRateHolder_add {P : Type*} {k : ℕ} {α : ℝ}
    {f g : P → ℂ → ℝ} {rate : ℝ → ℝ}
    (hf : UniformPhysicalRateHolder k α f rate) (hg : UniformPhysicalRateHolder k α g rate) :
    UniformPhysicalRateHolder k α (fun p => f p+g p) rate := by
  obtain ⟨ε,A,hε,hA,hf⟩ := hf
  obtain ⟨δ,B,hδ,hB,hg⟩ := hg
  refine ⟨min ε δ,A+B,lt_min hε hδ,by positivity,?_⟩
  intro p r hr hre
  have h1 := hf p r hr (hre.trans_le (min_le_left _ _))
  have h2 := hg p r hr (hre.trans_le (min_le_right _ _))
  have hu := complexHalfAnnulus_uniqueDiffOn hr (by linarith : r < 2*r)
  refine ⟨h1.1.add h2.1 hu,?_⟩
  exact (scaledHolderNorm_add_le hu h1.1 h2.1).trans (by linarith [h1.2,h2.2])

theorem uniformPhysicalRateHolder_mul {P : Type*} {k : ℕ} {α : ℝ}
    {f g : P → ℂ → ℝ} {p q : ℝ → ℝ}
    (hp : ∀ r, 0 < r → 0 ≤ p r)
    (hf : UniformPhysicalRateHolder k α f p) (hg : UniformPhysicalRateHolder k α g q) :
    UniformPhysicalRateHolder k α (fun x z => f x z*g x z) (fun r => p r*q r) := by
  obtain ⟨ε,A,hε,hA,hf⟩ := hf
  obtain ⟨δ,B,hδ,hB,hg⟩ := hg
  let K := (2:ℝ)^(2*(k+1))*(chartProductConstant k : ℝ)
  have hK : 0 < K := by
    dsimp [K]
    have hh : 0 < (chartProductConstant k : ℝ) := by exact_mod_cast chartProductConstant_pos k
    positivity
  refine ⟨min ε δ,K*A*B,lt_min hε hδ,by positivity,?_⟩
  intro x r hr hre
  have h1 := hf x r hr (hre.trans_le (min_le_left _ _))
  have h2 := hg x r hr (hre.trans_le (min_le_right _ _))
  obtain ⟨hm,hbound⟩ := complexHalfAnnulus_scaled_mul hr k h1.1 h2.1
  refine ⟨hm,hbound.trans ?_⟩
  have hb := mul_le_mul h1.2 h2.2 ENNReal.toReal_nonneg (mul_nonneg hA.le (hp r hr))
  have hb' := mul_le_mul_of_nonneg_left hb hK.le
  dsimp [K] at *
  nlinarith

theorem uniformPhysicalRateHolder_neg {P : Type*} {k : ℕ} {α : ℝ}
    {f : P → ℂ → ℝ} {p : ℝ → ℝ}
    (hf : UniformPhysicalRateHolder k α f p) :
    UniformPhysicalRateHolder k α (fun x => -f x) p := by
  obtain ⟨ε,A,hε,hA,hf⟩ := hf
  refine ⟨ε,A,hε,hA,?_⟩
  intro x r hr hre
  have h := hf x r hr hre
  have hu := complexHalfAnnulus_uniqueDiffOn hr (by linarith : r < 2*r)
  have hm := h.1.const_smul hu (-1:ℝ)
  have hn : scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r ((-1:ℝ) • f x) =
      ‖(-1:ℝ)‖ * scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r (f x) :=
    scaledHolderNorm_smul _ hu h.1 (-1)
  simp only [Real.norm_eq_abs, abs_neg, abs_one, one_mul] at hn
  simpa using (show MemScaledHolder (complexHalfAnnulus r (2*r)) k α r ((-1:ℝ) • f x) ∧
    scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r ((-1:ℝ) • f x) ≤ A*p r from
    ⟨hm,hn.le.trans h.2⟩)

/-- Parameter-independent rates are uniform on any parameter type. -/
theorem uniformPhysicalRateHolder_const {P : Type*} {k : ℕ} {α : ℝ}
    {f : ℂ → ℝ} {p : ℝ → ℝ} (hf : PhysicalRateHolder k α f p) :
    UniformPhysicalRateHolder k α (fun _ : P => f) p := by
  obtain ⟨ε,C,hε,hC,h⟩ := hf
  exact ⟨ε,C,hε,hC,fun _ r hr hre => h r hr hre⟩

/-- Division by the complex physical radius lowers a uniform quadratic
coordinate error to a uniform linear one. -/
theorem uniformPhysicalQuadraticComplex_div_radius_holder {P : Type*}
    (A B : P → ℂ → ℝ) (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hA : UniformPhysicalRateHolder k α A (fun r => r^2))
    (hB : UniformPhysicalRateHolder k α B (fun r => r^2)) :
    UniformPhysicalRateHolder k α (fun p z =>
      (A p z*z.re+B p z*z.im)*physicalRadiusSquaredReciprocal z) (fun r => r) ∧
    UniformPhysicalRateHolder k α (fun p z =>
      (B p z*z.re-A p z*z.im)*physicalRadiusSquaredReciprocal z) (fun r => r) := by
  have hsq : ∀ r : ℝ, 0 < r → 0 ≤ r^2 := fun _ _ => sq_nonneg _
  have htriple : ∀ r : ℝ, 0 < r → 0 ≤ r^2*r := fun _ hr => mul_nonneg (sq_nonneg _) hr.le
  have hre : UniformPhysicalRateHolder k α (fun _ : P => fun z : ℂ => z.re) (fun r => r) := by
    apply uniformPhysicalRateHolder_const
    have hs (z : ℂ) (_ : 0 ≤ z.re) (_ : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℂ => z.re) z :=
      Complex.reCLM.contDiff.contDiffAt
    have hh (r : ℝ) (_ : 0 < r) (z : ℂ) : (r • z).re = r^1*z.re := by simp
    obtain ⟨C,hC,h⟩ := physicalHalfAnnulus_homogeneous_closed_holder (fun z : ℂ => z.re) 1 k hα hα1 hs hh
    exact ⟨1,C,by norm_num,hC,fun r hr _ => by simpa using h r hr⟩
  have him : UniformPhysicalRateHolder k α (fun _ : P => fun z : ℂ => z.im) (fun r => r) := by
    apply uniformPhysicalRateHolder_const
    have hs (z : ℂ) (_ : 0 ≤ z.re) (_ : z ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℂ => z.im) z :=
      Complex.imCLM.contDiff.contDiffAt
    have hh (r : ℝ) (_ : 0 < r) (z : ℂ) : (r • z).im = r^1*z.im := by simp
    obtain ⟨C,hC,h⟩ := physicalHalfAnnulus_homogeneous_closed_holder (fun z : ℂ => z.im) 1 k hα hα1 hs hh
    exact ⟨1,C,by norm_num,hC,fun r hr _ => by simpa using h r hr⟩
  have hR : UniformPhysicalRateHolder k α (fun _ : P => physicalRadiusSquaredReciprocal)
      (fun r => (r^2)⁻¹) := by
    apply uniformPhysicalRateHolder_const
    obtain ⟨C,hC,h⟩ := physicalRadiusSquaredReciprocal_closed_holder k hα hα1
    exact ⟨1,C,by norm_num,hC,fun r hr _ => by simpa [div_eq_mul_inv] using h r hr⟩
  have hAR := uniformPhysicalRateHolder_mul hsq hA hre
  have hBI := uniformPhysicalRateHolder_mul hsq hB him
  have hBR := uniformPhysicalRateHolder_mul hsq hB hre
  have hAI := uniformPhysicalRateHolder_mul hsq hA him
  have hs := uniformPhysicalRateHolder_add hAR hBI
  have ht := uniformPhysicalRateHolder_add hBR (uniformPhysicalRateHolder_neg hAI)
  have hs' := uniformPhysicalRateHolder_mul htriple hs hR
  have ht' := uniformPhysicalRateHolder_mul htriple ht hR
  constructor
  · obtain ⟨ε,C,hε,hC,h⟩ := hs'
    refine ⟨ε,C,hε,hC,?_⟩
    intro p r hr hre'
    have hh := h p r hr hre'
    have hrid : r^2*r*(r^2)⁻¹ = r := by field_simp
    simpa [hrid] using hh
  · obtain ⟨ε,C,hε,hC,h⟩ := ht'
    refine ⟨ε,C,hε,hC,?_⟩
    intro p r hr hre'
    have hh := h p r hr hre'
    have hrid : r^2*r*(r^2)⁻¹ = r := by field_simp
    simpa [hrid,sub_eq_add_neg] using hh


end SteklovLean.Realization.Finite
