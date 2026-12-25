module

public import Mathlib
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! A polar-coordinate divergence theorem on the half disk, with its outer
semicircle and two straight boundary pieces kept explicit. -/

noncomputable section
open MeasureTheory
namespace Steklov.Realization.Analytic

/-- The weighted polar divergence integrates to the flux across the outer
semicircle and the two radial edges. `Aᵣ = ∂ᵣ(r Fᵣ)` and `Aθ = ∂θ Fθ` are
recorded as genuine derivatives. The iterated-integrability hypotheses make
all changes of order and sums explicit. -/
theorem halfDiskPolarFluxBalance
    {R α β : ℝ} (hR : 0 ≤ R) (hαβ : α ≤ β)
    (Fr Fθ Ar Aθ : ℝ → ℝ → ℝ)
    (hArCont : ContinuousOn (fun p : ℝ × ℝ => Ar p.1 p.2)
      (Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β))
    (hAθCont : ContinuousOn (fun p : ℝ × ℝ => Aθ p.1 p.2)
      (Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β))
    (hArDeriv : ∀ r θ, r ∈ Set.Icc (0 : ℝ) R → θ ∈ Set.Icc α β →
      HasDerivAt (fun u : ℝ => u * Fr u θ) (Ar r θ) r)
    (hAθDeriv : ∀ r θ, r ∈ Set.Icc (0 : ℝ) R → θ ∈ Set.Icc α β →
      HasDerivAt (fun u : ℝ => Fθ r u) (Aθ r θ) θ)
    (hArEq : ∀ r θ, deriv (fun u : ℝ => u * Fr u θ) r = Ar r θ)
    (hAθEq : ∀ r θ, deriv (fun u : ℝ => Fθ r u) θ = Aθ r θ)
    (hArOuter : IntervalIntegrable
      (fun θ => ∫ r in (0 : ℝ)..R, Ar r θ) volume α β)
    (hAθOuter : IntervalIntegrable
      (fun θ => ∫ r in (0 : ℝ)..R, Aθ r θ) volume α β) :
    (∫ θ in α..β, ∫ r in (0 : ℝ)..R, (Ar r θ + Aθ r θ)) =
      R * (∫ θ in α..β, Fr R θ) +
        ∫ r in (0 : ℝ)..R, (Fθ r β - Fθ r α) := by
  have hthetaSubset : Set.uIoc α β ⊆ Set.Icc α β := by
    rw [Set.uIoc_of_le hαβ]
    exact Set.Ioc_subset_Icc_self
  have hradiusSubset : Set.uIoc (0 : ℝ) R ⊆ Set.Icc 0 R := by
    rw [Set.uIoc_of_le hR]
    exact Set.Ioc_subset_Icc_self
  have hthetaUcc : Set.uIcc α β = Set.Icc α β := Set.uIcc_of_le hαβ
  have hradiusUcc : Set.uIcc (0 : ℝ) R = Set.Icc (0 : ℝ) R := Set.uIcc_of_le hR
  have hArSection (θ : ℝ) (hθ : θ ∈ Set.Icc α β) :
      ContinuousOn (fun r : ℝ => Ar r θ) (Set.Icc (0 : ℝ) R) := by
    apply hArCont.comp (continuousOn_id.prodMk continuousOn_const)
    intro r hr
    exact ⟨hr, hθ⟩
  have hAθSection (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) R) :
      ContinuousOn (fun θ : ℝ => Aθ r θ) (Set.Icc α β) := by
    apply hAθCont.comp (continuousOn_const.prodMk continuousOn_id)
    intro θ hθ
    exact ⟨hr, hθ⟩
  have hAθRadiusSection (θ : ℝ) (hθ : θ ∈ Set.Icc α β) :
      ContinuousOn (fun r : ℝ => Aθ r θ) (Set.Icc (0 : ℝ) R) := by
    apply hAθCont.comp (continuousOn_id.prodMk continuousOn_const)
    intro r hr
    exact ⟨hr, hθ⟩
  have hArFTC (θ : ℝ) (hθ : θ ∈ Set.Icc α β) :
      (∫ r in (0 : ℝ)..R, Ar r θ) = R * Fr R θ := by
    have h := intervalIntegral.integral_deriv_eq_sub'
      (fun u : ℝ => u * Fr u θ) (funext (hArEq · θ))
      (a := (0 : ℝ)) (b := R)
      (fun r hr => (hArDeriv r θ
        (by simpa [hradiusUcc] using hr) hθ).differentiableAt)
      (by simpa [hradiusUcc] using (hArSection θ hθ))
    simpa using h
  have hAθFTC (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) R) :
      (∫ θ in α..β, Aθ r θ) = Fθ r β - Fθ r α := by
    exact intervalIntegral.integral_deriv_eq_sub'
      (fun u : ℝ => Fθ r u) (funext (hAθEq r))
      (a := α) (b := β)
      (fun θ hθ => (hAθDeriv r θ hr
        (by simpa [hthetaUcc] using hθ)).differentiableAt)
      (by simpa [hthetaUcc] using (hAθSection r hr))
  have hAθSwappedCont : ContinuousOn (fun p : ℝ × ℝ => Aθ p.2 p.1)
      (Set.Icc α β ×ˢ Set.Icc (0 : ℝ) R) := by
    apply hAθCont.comp (continuousOn_snd.prodMk continuousOn_fst)
    intro p hp
    exact ⟨hp.2, hp.1⟩
  have hAθRectInt : IntegrableOn (fun p : ℝ × ℝ => Aθ p.2 p.1)
      (Set.Icc α β ×ˢ Set.Icc (0 : ℝ) R) (volume.prod volume) :=
    hAθSwappedCont.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hAθSwapInt : IntegrableOn (fun p : ℝ × ℝ => Aθ p.2 p.1)
      (Set.uIoc α β ×ˢ Set.uIoc 0 R) (volume.prod volume) :=
    hAθRectInt.mono_set (Set.prod_mono hthetaSubset hradiusSubset)
  have hAθSwap := intervalIntegral_intervalIntegral_swap
    (a := α) (b := β) (c := (0 : ℝ)) (d := R)
    (F := fun θ r => Aθ r θ) hAθSwapInt
  have hRadial :
      (∫ θ in α..β, ∫ r in (0 : ℝ)..R, Ar r θ) =
        R * (∫ θ in α..β, Fr R θ) := by
    calc
      _ = ∫ θ in α..β, R * Fr R θ :=
        intervalIntegral.integral_congr fun θ hθ =>
          hArFTC θ (by simpa [hthetaUcc] using hθ)
      _ = R * (∫ θ in α..β, Fr R θ) := by
        rw [intervalIntegral.integral_const_mul]
  have hAngular :
      (∫ θ in α..β, ∫ r in (0 : ℝ)..R, Aθ r θ) =
        ∫ r in (0 : ℝ)..R, (Fθ r β - Fθ r α) := by
    calc
      _ = ∫ r in (0 : ℝ)..R, ∫ θ in α..β, Aθ r θ := hAθSwap
      _ = ∫ r in (0 : ℝ)..R, (Fθ r β - Fθ r α) :=
        intervalIntegral.integral_congr fun r hr =>
          hAθFTC r (by simpa [hradiusUcc] using hr)
  have hInnerAdd (θ : ℝ) (hθ : θ ∈ Set.Icc α β) :
      (∫ r in (0 : ℝ)..R, (Ar r θ + Aθ r θ)) =
        (∫ r in (0 : ℝ)..R, Ar r θ) +
          (∫ r in (0 : ℝ)..R, Aθ r θ) := by
    have hArOnU : ContinuousOn (fun r : ℝ => Ar r θ) (Set.uIcc (0 : ℝ) R) := by
      rw [hradiusUcc]
      exact hArSection θ hθ
    have hAθOnU : ContinuousOn (fun r : ℝ => Aθ r θ) (Set.uIcc (0 : ℝ) R) := by
      rw [hradiusUcc]
      exact hAθRadiusSection θ hθ
    rw [intervalIntegral.integral_add
      hArOnU.intervalIntegrable
      hAθOnU.intervalIntegrable]
  calc
    _ = ∫ θ in α..β,
        ((∫ r in (0 : ℝ)..R, Ar r θ) +
          (∫ r in (0 : ℝ)..R, Aθ r θ)) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      exact hInnerAdd θ (by simpa [hthetaUcc] using hθ)
    _ = (∫ θ in α..β, ∫ r in (0 : ℝ)..R, Ar r θ) +
        (∫ θ in α..β, ∫ r in (0 : ℝ)..R, Aθ r θ) :=
      intervalIntegral.integral_add hArOuter hAθOuter
    _ = R * (∫ θ in α..β, Fr R θ) +
        ∫ r in (0 : ℝ)..R, (Fθ r β - Fθ r α) := by
      rw [hRadial, hAngular]

/-- If the radial-edge fluxes cancel and the weighted polar divergence is
pointwise `O(τ² r)`, the outer half-circle flux is `O(τ² R²)`. This is the
area-scale consequence of the polar flux identity; the source and edge bounds
must still be derived from the geometric Killing identity for an article graph.
-/
theorem halfDiskOuterFlux_abs_le_of_weightedDivergence
    {R α β C τ : ℝ} (hR : 0 ≤ R) (hαβ : α ≤ β)
    (hC : 0 ≤ C)
    (Fr Fθ Ar Aθ : ℝ → ℝ → ℝ)
    (hArCont : ContinuousOn (fun p : ℝ × ℝ => Ar p.1 p.2)
      (Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β))
    (hAθCont : ContinuousOn (fun p : ℝ × ℝ => Aθ p.1 p.2)
      (Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β))
    (hArDeriv : ∀ r θ, r ∈ Set.Icc (0 : ℝ) R → θ ∈ Set.Icc α β →
      HasDerivAt (fun u : ℝ => u * Fr u θ) (Ar r θ) r)
    (hAθDeriv : ∀ r θ, r ∈ Set.Icc (0 : ℝ) R → θ ∈ Set.Icc α β →
      HasDerivAt (fun u : ℝ => Fθ r u) (Aθ r θ) θ)
    (hArEq : ∀ r θ, deriv (fun u : ℝ => u * Fr u θ) r = Ar r θ)
    (hAθEq : ∀ r θ, deriv (fun u : ℝ => Fθ r u) θ = Aθ r θ)
    (hArOuter : IntervalIntegrable
      (fun θ => ∫ r in (0 : ℝ)..R, Ar r θ) volume α β)
    (hAθOuter : IntervalIntegrable
      (fun θ => ∫ r in (0 : ℝ)..R, Aθ r θ) volume α β)
    (hsource : ∀ r θ, 0 ≤ r → r ≤ R → θ ∈ Set.Icc α β →
      |Ar r θ + Aθ r θ| ≤ C * τ ^ 2 * r)
    (hedge : ∀ r, r ∈ Set.Icc (0 : ℝ) R → Fθ r β = Fθ r α) :
    |R * (∫ θ in α..β, Fr R θ)| ≤ C * τ ^ 2 * R ^ 2 * (β - α) := by
  have hbalance := halfDiskPolarFluxBalance hR hαβ Fr Fθ Ar Aθ
    hArCont hAθCont hArDeriv hAθDeriv hArEq hAθEq hArOuter hAθOuter
  have hedgeIntegral :
      (∫ r in (0 : ℝ)..R, (Fθ r β - Fθ r α)) = 0 := by
    calc
      _ = ∫ r in (0 : ℝ)..R, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        have hr' : r ∈ Set.Icc (0 : ℝ) R := by
          rw [Set.uIcc_of_le hR] at hr
          exact hr
        simp [hedge r hr']
      _ = 0 := by simp
  rw [hedgeIntegral, add_zero] at hbalance
  have hinner (θ : ℝ) (hθ : θ ∈ Set.Icc α β) :
      |∫ r in (0 : ℝ)..R, (Ar r θ + Aθ r θ)| ≤ C * τ ^ 2 * R ^ 2 := by
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := R) (C := C * τ ^ 2 * R)
      (fun r hr => by
        have hr' : r ∈ Set.Icc 0 R := by
          rw [Set.uIoc_of_le hR] at hr
          exact Set.Ioc_subset_Icc_self hr
        have hs := hsource r θ hr'.1 hr'.2 hθ
        rw [Real.norm_eq_abs]
        calc
          |Ar r θ + Aθ r θ| ≤ C * τ ^ 2 * r := hs
          _ ≤ C * τ ^ 2 * R :=
            mul_le_mul_of_nonneg_left hr'.2 (by positivity))
    calc
      _ = ‖∫ r in (0 : ℝ)..R, (Ar r θ + Aθ r θ)‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ (C * τ ^ 2 * R) * |R - 0| := hI
      _ = C * τ ^ 2 * R ^ 2 := by
        rw [sub_zero, abs_of_nonneg hR]
        ring
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := α) (b := β) (C := C * τ ^ 2 * R ^ 2)
    (fun θ hθ => by
      rw [Real.norm_eq_abs]
      have hθ' : θ ∈ Set.Icc α β := by
        rw [Set.uIoc_of_le hαβ] at hθ
        exact Set.Ioc_subset_Icc_self hθ
      exact hinner θ hθ')
  have houter' :
      |∫ θ in α..β, ∫ r in (0 : ℝ)..R, (Ar r θ + Aθ r θ)| ≤
        C * τ ^ 2 * R ^ 2 * (β - α) := by
    calc
      _ = ‖∫ θ in α..β, ∫ r in (0 : ℝ)..R,
          (Ar r θ + Aθ r θ)‖ := by rw [Real.norm_eq_abs]
      _ ≤ (C * τ ^ 2 * R ^ 2) * |β - α| := houter
      _ = C * τ ^ 2 * R ^ 2 * (β - α) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hαβ)]
  simpa only [hbalance] using houter'


end Steklov.Realization.Analytic
