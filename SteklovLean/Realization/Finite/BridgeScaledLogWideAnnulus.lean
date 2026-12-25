module

public import SteklovLean.Realization.Finite.BridgeRadiusLogFixedAnnulusJets
public import SteklovLean.Realization.Finite.BridgeScaledLogAllJets
public import SteklovLean.Realization.Finite.BridgeWideAnnulusHolder

@[expose] public section

noncomputable section
set_option maxHeartbeats 3000000
open Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Extract a genuine full jet from a scaled Hölder norm on a uniquely
 differentiable set at a point where an actual smooth extension is known. -/
theorem scaled_jet_le_norm_of_contDiffAt {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : UniqueDiffOn ℝ S) {k j : ℕ} {α r : ℝ} {f : E → F}
    (hf : MemScaledHolder S k α r f) (hj : j ≤ k)
    {x : E} (hx : x ∈ S) (hsmooth : ContDiffAt ℝ (j : ℕ∞ω) f x) :
    r^j * ‖iteratedFDeriv ℝ j f x‖ ≤ scaledHolderNorm S k α r f := by
  have hh := (mul_le_mul' (le_refl (ENNReal.ofReal (r^j)))
    (ofReal_norm_le_eSupNormOn S (iteratedFDerivWithin ℝ j f S) x hx)).trans
      (weighted_jet_sup_le_eScaledHolderNorm S k j α r f hj)
  have he := ENNReal.toReal_mono hf.2.2.2.2.ne hh
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hS hsmooth hx] at he
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hf.2.2.1.le _),
    ENNReal.toReal_ofReal (norm_nonneg _), scaledHolderNorm] using he

/-- On every annulus of fixed ratio, the exact physical logarithmic
correction has uniform quadratic scaled C^{k,α} size. -/
theorem physical_radius_log_wide_annulus_holder_quadratic
    (k : ℕ) (Λ : ℝ) (hΛ : 1 < Λ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t r : ℝ, 0 < r → r ≤ δ →
      let S : Set Plane := closedAnnulus r (Λ*r)
      let u := fun x : Plane => Real.log (1+physicalRadiusLogIncrement t (polePlaneCoordinates x))/2-
        Real.tanh t/2*(polePlaneCoordinates x).1
      MemScaledHolder S k α r u ∧ scaledHolderNorm S k α r u ≤ C*r^2 := by
  obtain ⟨δ₀,C₀,hδ₀,hC₀,hdyadic⟩ := physical_radius_log_annulus_holder_quadratic (k+1) hα hα1
  obtain ⟨δ₁,hδ₁,hsmooth⟩ := physical_radius_log_fixed_annulus_uniform_jets
  let δ := min δ₀ δ₁/(2*Λ)
  let K := (k:ℝ)+1+(1+Real.pi)*(2*Λ)^(1-α)
  let C := K*C₀*Λ^2
  have hΛpos : 0 < Λ := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ,C,hδ,hC,?_⟩
  intro t r hr hrδ S u
  have hrmin : Λ*r ≤ min δ₀ δ₁ := by
    have hh : r*(2*Λ) ≤ min δ₀ δ₁ := (le_div_iff₀ (by positivity)).mp hrδ
    nlinarith [mul_pos hΛpos hr]
  have hr₀ : Λ*r ≤ δ₀ := hrmin.trans (min_le_left _ _)
  have hr₁ : Λ*r ≤ δ₁ := hrmin.trans (min_le_right _ _)
  have hη : 0 < r/2 := by positivity
  have hηδ : r/2 ≤ δ₁ := by nlinarith [mul_pos (sub_pos.mpr hΛ) hr]
  obtain ⟨B,hB,hbound⟩ := hsmooth (r/2) hη hηδ (k+1)
  let g := fun y : ℝ × ℝ => Real.log (1+physicalRadiusLogIncrement t y)/2-Real.tanh t/2*y.1
  let L := polePlaneCoordinatesCLM
  have hlocal (x : Plane) (hx : x ∈ S) : ContDiffAt ℝ (k+1) u x := by
    have hxR : r ≤ ‖x‖ ∧ ‖x‖ ≤ Λ*r := hx
    have hnorm := physicalRadiusFlatDisplacement_norm_bounds (L x)
    have he : physicalRadiusFlatDisplacement (L x) = ‖x‖ := polePlaneCoordinates_norm x
    rw [he] at hnorm
    have hlo : r/2 ≤ ‖L x‖ := by linarith [hnorm.2]
    have hhi : ‖L x‖ ≤ δ₁ := hnorm.1.trans (hxR.2.trans hr₁)
    have hh := (hbound t (L x) hlo hhi).1.of_le (show (k+1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    change ContDiffAt ℝ (k+1) (fun y => g (L y)) x
    exact hh.comp x L.contDiff.contDiffAt
  have hRR : r < Λ*r := by nlinarith [mul_pos (sub_pos.mpr hΛ) hr]
  have huniq : UniqueDiffOn ℝ S := closedAnnulus_uniqueDiffOn hr hRR
  have huon : ContDiffOn ℝ (k+1) u S := fun x hx => (hlocal x hx).contDiffWithinAt
  have hj (j : ℕ) (hj : j ≤ k+1) (x : Plane) (hx : x ∈ S) :
      r^j*‖iteratedFDerivWithin ℝ j u S x‖ ≤ C₀*Λ^2*r^2 := by
    have hxR : r ≤ ‖x‖ ∧ ‖x‖ ≤ Λ*r := hx
    let ρ := ‖x‖
    have hρ : 0 < ρ := lt_of_lt_of_le hr hxR.1
    have hρ₀ : ρ ≤ δ₀ := hxR.2.trans hr₀
    have hρR : ρ ≤ Λ*r := hxR.2
    have hRρ : r ≤ ρ := hxR.1
    have hxρ : x ∈ closedAnnulus ρ (2*ρ) := by change ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 2*ρ; dsimp [ρ]; constructor <;> nlinarith [norm_nonneg x]
    have hh := hdyadic t ρ hρ hρ₀
    have huniqρ : UniqueDiffOn ℝ (closedAnnulus ρ (2*ρ) : Set Plane) := closedAnnulus_uniqueDiffOn hρ (by linarith)
    have hsj : ContDiffAt ℝ (j : ℕ∞ω) u x := (hlocal x hx).of_le (by exact_mod_cast hj)
    have hjet := scaled_jet_le_norm_of_contDiffAt huniqρ hh.1 hj hxρ hsj
    have hpow : r^j ≤ ρ^j := pow_le_pow_left₀ hr.le hRρ _
    have hρ2 : ρ^2 ≤ Λ^2*r^2 := by simpa [mul_pow] using pow_le_pow_left₀ hρ.le hρR 2
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq hsj hx]
    calc
      _ ≤ ρ^j*‖iteratedFDeriv ℝ j u x‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ C₀*ρ^2 := hjet.trans hh.2
      _ ≤ C₀*Λ^2*r^2 := by nlinarith [mul_le_mul_of_nonneg_left hρ2 hC₀.le]
  obtain ⟨hm,hn⟩ := wide_annulus_scaled_holder_from_jets hΛ hα hα1 hr
    (by positivity : 0 ≤ C₀*Λ^2*r^2) huon hj
  refine ⟨hm,?_⟩
  convert hn using 1 <;> simp [C,K] <;> ring

end SteklovLean.Realization.Finite.BridgeScale


