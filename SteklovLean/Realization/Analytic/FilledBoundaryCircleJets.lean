module

public import SteklovLean.Realization.Analytic.FilledNativeCircleValueIdentity
public import SteklovLean.Realization.Analytic.FilledShiftedCutCircleGeometry
public import SteklovLean.Realization.Analytic.FilledShiftedNeumannJet

@[expose] public section

/-! Genuine compatible circle jets for a reflected boundary-centre cut.
Their values on the retained semicircle, including its endpoints, are
read from the SAME original closed-end Neumann jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_e5f383df_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledBoundaryCirclePatch (d k θ0 : ℝ) :
    Set (filledDoublingComplexEndDomain d k (filledDoublingA d+3,θ0)) := {z | ‖z.val‖≤1}

theorem filledBoundaryCircle_mem_domain (d : ℝ) {k R : ℝ} (hk : 0<k) (hklo : 1/2≤k)
    (hR : 0≤R) (hR1 : R≤1) (θ0 : ℝ) (θ : AddCircle (2*Real.pi)) :
    holePolarPoint R 1 θ∈filledDoublingComplexEndDomain d k (filledDoublingA d+3,θ0) :=
  (filled_shift_three_cut_circle_strict_interior d hk hklo hR hR1 θ0 θ).le

theorem filledBoundaryCircle_mem_patch (d : ℝ) {k R : ℝ} (hk : 0<k) (hklo : 1/2≤k)
    (hR : 0≤R) (hR1 : R≤1) (θ0 : ℝ) (θ : AddCircle (2*Real.pi)) :
    (⟨holePolarPoint R 1 θ,filledBoundaryCircle_mem_domain d hk hklo hR hR1 θ0 θ⟩ :
      filledDoublingComplexEndDomain d k (filledDoublingA d+3,θ0))∈filledBoundaryCirclePatch d k θ0 := by
  change ‖holePolarPoint R 1 θ‖≤1
  rw [holePolarPoint_norm hR (by norm_num : (0 : ℝ)≤1),mul_one]
  exact hR1

section
variable {d k R : ℝ} {α : ℝ≥0} (hk : 0<k) (hklo : 1/2≤k) (hR : 0≤R) (hR1 : R≤1)
    (θ0 : ℝ) (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    (U : FilledC2HolderJet (filledDoublingA d) α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0)
local notation "SB" => filledShiftedNeumannJet hα U hB 3
local notation "ZB" => filledBoundaryCirclePatch d k θ0
local notation "CB" => filledBoundaryCircle_mem_domain d hk hklo hR hR1 θ0
local notation "CZB" => filledBoundaryCircle_mem_patch d hk hklo hR hR1 θ0
local notation "IB" => filled_shift_three_cut_circle_strict_interior d hk hklo hR hR1 θ0

def filledBoundaryCircleValueJet : CircleC2Jet α :=
  filledPhysicalCircleValueJet hk hR (filledDoublingA d+3,θ0) hα1 ZB CB CZB SB IB

def filledBoundaryCircleNormalJet : CircleC1Jet α :=
  filledPhysicalCircleNormalJet hk hR (filledDoublingA d+3,θ0) hα1 ZB CB CZB SB IB

theorem filledBoundaryCircleJets_pair_norm_le :
    ‖filledBoundaryCircleValueJet hk hklo hR hR1 θ0 hα hα1 U hB‖+
      ‖filledBoundaryCircleNormalJet hk hklo hR hR1 θ0 hα hα1 U hB‖≤
      320*filledPhysicalScaledPatchC2Norm d hk (filledDoublingA d+3,θ0) R ZB SB :=
  filledPhysicalCircleTrace_pair_norm_le d hk hR (filledDoublingA d+3,θ0) hα1 ZB CB CZB SB IB

theorem filledBoundaryCircleCoordinateTrace_restrict (n : ℕ) (i : Fin 6)
    (θ : AddCircle (2*Real.pi)) (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    values (filledPhysicalCircleCoordinateTrace hk hR (filledDoublingA d+3,θ0) ZB CB CZB n ((SB).val i)) θ=
      (k^n)⁻¹*values (U.val i)
        (halfLineRetraction (filledDoublingA d) (filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R).1,
          ((filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R).2 : AddCircle (2*Real.pi))) := by
  let p := filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R
  have hp : filledDoublingA d≤p.1 := by
    change filledDoublingA d≤filledDoublingA d+R*1*circleCosine (2*Real.pi) 1 θ/k
    rw [mul_one]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hR hcos) hk.le)
  let z : filledDoublingComplexEndDomain d k (filledDoublingA d+3,θ0) := ⟨holePolarPoint R 1 θ,CB θ⟩
  have hs : ((filledDoublingPhysicalEndCylinderMap d k (filledDoublingA d+3,θ0) z).1.val-3,
      (filledDoublingPhysicalEndCylinderMap d k (filledDoublingA d+3,θ0) z).2)=
      (p.1,(p.2 : AddCircle (2*Real.pi))) := by
    apply Prod.ext
    · change filledDoublingA d+3+(R*1*circleCosine (2*Real.pi) 1 θ)/k-3=
        filledDoublingA d+(R*1*circleCosine (2*Real.pi) 1 θ)/k
      ring
    · rfl
  let t : Ici (filledDoublingA d) := ⟨p.1,hp⟩
  have hr : halfLineRetraction (filledDoublingA d) p.1=t := Subtype.ext (halfLineRetraction_eq hp)
  unfold filledPhysicalCircleCoordinateTrace
  rw [holePhysicalCircleTraceCLM_values,sourceRestriction_values,filledPhysicalCoordinateSource_values,
    filledShiftedNeumannJet_values]
  change (k^n)⁻¹*values (filledNeumannReflectedCoordinates hα U hB i)
    ((filledDoublingPhysicalEndCylinderMap d k (filledDoublingA d+3,θ0) z).1.val-3,
      (filledDoublingPhysicalEndCylinderMap d k (filledDoublingA d+3,θ0) z).2)=_
  rw [hs]
  have he := filledNeumannReflectedCoordinates_restrict hα U hB i t (p.2 : AddCircle (2*Real.pi))
  rw [hr]
  exact congrArg (fun v : ℝ => (k^n)⁻¹*v) he

theorem filledBoundaryCircleValueJet_restrict (θ : AddCircle (2*Real.pi))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    (filledBoundaryCircleValueJet hk hklo hR hR1 θ0 hα hα1 U hB).val.1 θ=
      filledUnitCoordinateLift U 0 0 (filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R) := by
  change values (filledPhysicalCircleCoordinateTrace hk hR (filledDoublingA d+3,θ0) ZB CB CZB 0 ((SB).val 0)) θ=_
  rw [filledBoundaryCircleCoordinateTrace_restrict hk hklo hR hR1 θ0 hα U hB 0 0 θ hcos]
  simp only [pow_zero,inv_one,one_mul,filledUnitCoordinateLift,zero_add]

theorem filledBoundaryCircleNormalJet_restrict (θ : AddCircle (2*Real.pi))
    (hcos : 0≤circleCosine (2*Real.pi) 1 θ) :
    values (filledBoundaryCircleNormalJet hk hklo hR hR1 θ0 hα hα1 U hB).val.1 θ=
      (R/k)*(circleCosine (2*Real.pi) 1 θ*
        filledUnitCoordinateLift U 0 1 (filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R)+
        circleSine (2*Real.pi) 1 θ*
        filledUnitCoordinateLift U 0 2 (filledPhysicalRadialCurve k (filledDoublingA d,θ0) θ R)) := by
  change values (filledPhysicalCircleNormalTrace hk hR (filledDoublingA d+3,θ0) hα1 ZB CB CZB SB) θ=_
  rw [filledPhysicalCircleNormalTrace_values,
    filledBoundaryCircleCoordinateTrace_restrict hk hklo hR hR1 θ0 hα U hB 1 1 θ hcos,
    filledBoundaryCircleCoordinateTrace_restrict hk hklo hR hR1 θ0 hα U hB 1 2 θ hcos]
  simp only [pow_one,filledUnitCoordinateLift,zero_add]
  ring

end
end Steklov.Realization.Analytic
