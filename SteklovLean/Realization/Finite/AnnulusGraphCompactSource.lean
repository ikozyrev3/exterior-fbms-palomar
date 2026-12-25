module

public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Realization.Finite.AnnulusGraphReference

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField
namespace SteklovLean.Realization.Finite.RegularField
end SteklovLean.Realization.Finite.RegularField

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ForceBallField RegularField ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
local notation "Plane" => ℝ × ℝ

def auxSource (c : ℝ) (f : Plane → ℝ) (t θ r : ℝ) :=
  let n := referenceNormal c f t θ
  articleSectionTwoAuxiliaryAmbientOmega (auxSheet c f (t,θ)) * r^2 *
    jetTrace (jet n (auxSheet c f) t θ 1)

theorem compare_source :
    ∃ δ K : ℝ, 0 < δ ∧ 1 ≤ K ∧
    ∀ {S : Set Plane} {c t θ r α M a : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → 1/2 ≤ annulusRadius c t → ‖annulusPosition c t θ‖ ≤ 4 →
      IsOpen S → (t,θ) ∈ closure S → r ≤ 1 → ContDiffAt ℝ 2 u (t,θ) →
      let f := a • u
      ContDiffAt ℝ 2 (correction (normalPhase c) f) (t,θ) →
      MemScaledHolder S 2 α r f → scaledHolderNorm S 2 α r f ≤ r →
      |f (t,θ)| ≤ 1/4 →
      MemScaledHolder S 2 α r (correction (normalPhase c) f) →
      scaledHolderNorm S 2 α r (correction (normalPhase c) f) ≤ M → M < δ*r →
      let n := referenceNormal c f t θ
      let y := jet n (auxSheet c f) t θ r
      0 < detJet y ∧ 0 < inner ℝ (oriented y) n ∧
      |auxSource c f t θ r| ≤ K*(M+|source c (fun x y => u (x,y)) t θ
        (fderiv ℝ u (t,θ) (1,0)) (fderiv ℝ u (t,θ) (0,1)) a r|) := by
  obtain ⟨δ,L,hδ,hL,h⟩ := sheet_transfer
  obtain ⟨K,hK,hw⟩ := omega_comparison
  refine ⟨δ,K*(L+1),hδ,by nlinarith,?_⟩
  intro S c t θ r α M a u hc hc1 hl hp ho ht hr1 hu f hdiff hf hn hv hm hb hsmall n y
  obtain ⟨hd,_,_,_,hpos,hb'⟩ := h hc hc1 hl hp ho ht hr1 (hu.const_smul a) hdiff hf hn hv hm hb hsmall
  refine ⟨hd,hpos,?_⟩
  rw [← reference_source hc hc1 hl hu hv]
  let x := sheet c f (t,θ)
  let z := auxSheet c f (t,θ)
  let w := articleSectionTwoAuxiliaryAmbientOmega
  let U := r^2 * jetTrace (jet n (auxSheet c f) t θ 1)
  let V := r^2 * jetTrace (jet n (sheet c f) t θ 1)
  have hm0 : 0 ≤ M := (ENNReal.toReal_nonneg).trans hb
  have hU : |U| ≤ L*M + |V| := by
    have hh : |U-V| ≤ L*M := hb'
    linarith [abs_sub_abs_le_abs_sub U V]
  have hpz := articleSectionTwoAuxiliaryAmbientOmega_pos z
  have hpx := articleSectionTwoAuxiliaryAmbientOmega_pos x
  change |w z * r^2 * _| ≤ K*(L+1)*(M+|w x*r^2*_|)
  rw [mul_assoc (w z),mul_assoc (w x),abs_mul,abs_mul (w x),abs_of_pos hpz,abs_of_pos hpx]
  calc
    w z * |U| ≤ w z * (L*M+|V|) := mul_le_mul_of_nonneg_left hU hpz.le
    _ ≤ K * (L*M) + K * w x * |V| := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (hw z x).1 (by positivity))
        (mul_le_mul_of_nonneg_right (hw z x).2 (abs_nonneg _))
    _ ≤ K*(L+1)*(M+w x*|V|) := by
      have hh : 0 < w x := hpx
      nlinarith [show 0 ≤ K*M by positivity, show 0 ≤ K*L*w x*|V| by positivity]


