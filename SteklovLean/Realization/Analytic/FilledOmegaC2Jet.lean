module

public import SteklovLean.Realization.Analytic.FilledCylinderRadialC2Jet
public import SteklovLean.Realization.Analytic.FilledOmegaRadialDerivatives

@[expose] public section

/-! The actual article Omega is a compatible complete cylinder C2 Holder
jet, with a bound independent of d and the Holder exponent in [0,1]. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def filledOmegaMode (d : ℝ) (n : Fin 4) : ℝ → ℝ :=
  ![filledOmegaRadial d,filledOmegaRadialFirst d,filledOmegaRadialSecond d,filledOmegaRadialThird d] n

def filledOmegaModeBound (n : Fin 4) : ℝ :=
  ![1,filledOmegaDerivativeBound1,filledOmegaDerivativeBound1^2+filledOmegaDerivativeBound2,
    filledOmegaDerivativeBound1^3+3*filledOmegaDerivativeBound1*filledOmegaDerivativeBound2+
      filledOmegaDerivativeBound3] n

theorem filledOmegaModeBound_nonneg (n : Fin 4) : 0≤filledOmegaModeBound n := by
  fin_cases n <;> dsimp [filledOmegaModeBound,filledOmegaDerivativeBound1,
    filledOmegaDerivativeBound2,filledOmegaDerivativeBound3] <;>
    positivity [articleOmegaLogProfileBound_nonneg 1,articleOmegaLogProfileBound_nonneg 2,
      articleOmegaLogProfileBound_nonneg 3]

theorem abs_filledOmegaMode_le {d t : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (ht : filledDoublingA d≤t) (n : Fin 4) : |filledOmegaMode d n t|≤filledOmegaModeBound n := by
  have h := filledOmegaRadial_uniform_derivative_bounds hd0 hd ht
  fin_cases n
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem filledOmegaMode_hasDerivAt {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (n : Fin 3) (t : ℝ) : HasDerivAt (filledOmegaMode d n.castSucc)
      (filledOmegaMode d (⟨n.val+1,by omega⟩ : Fin 4) t) t := by
  fin_cases n
  · exact filledOmegaRadial_hasDerivAt hd0 hd t
  · exact filledOmegaRadialFirst_hasDerivAt hd0 hd t
  · exact filledOmegaRadialSecond_hasDerivAt hd0 hd t

theorem filledOmegaMode_lipschitz {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2)
    (n : Fin 3) (p q : FilledCylinder (filledDoublingA d)) :
    |filledOmegaMode d n.castSucc p.1.val-filledOmegaMode d n.castSucc q.1.val|≤
      filledOmegaModeBound (⟨n.val+1,by omega⟩ : Fin 4)*dist p q := by
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x∈Ici (filledDoublingA d)) => (filledOmegaMode_hasDerivAt hd0 hd n x).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs] using abs_filledOmegaMode_le hd0 hd hx (⟨n.val+1,by omega⟩ : Fin 4))
    (convex_Ici (filledDoublingA d)) q.1.property p.1.property
  exact (show |filledOmegaMode d n.castSucc p.1.val-filledOmegaMode d n.castSucc q.1.val|≤
      filledOmegaModeBound (⟨n.val+1,by omega⟩ : Fin 4)*|p.1.val-q.1.val| by
        simpa only [Real.norm_eq_abs] using he).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (filledOmegaModeBound_nonneg _))

def filledOmegaSource {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (n : Fin 3) : FilledCylinderSource (filledDoublingA d) α :=
  boundedLipschitzHolderSource hα1
    ⟨fun p => filledOmegaMode d n.castSucc p.1.val,
      (continuous_iff_continuousAt.mpr (fun t => (filledOmegaMode_hasDerivAt hd0 hd n t).continuousAt)).comp
        (continuous_subtype_val.comp continuous_fst)⟩
    (filledOmegaModeBound n.castSucc) (filledOmegaModeBound (⟨n.val+1,by omega⟩ : Fin 4))
    (fun p => abs_filledOmegaMode_le hd0 hd p.1.property n.castSucc)
    (filledOmegaModeBound_nonneg (⟨n.val+1,by omega⟩ : Fin 4)) (filledOmegaMode_lipschitz hd0 hd n)

theorem norm_filledOmegaSource_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (n : Fin 3) :
    ‖filledOmegaSource hd0 hd hα1 n‖≤max (2*filledOmegaModeBound n.castSucc)
      (filledOmegaModeBound (⟨n.val+1,by omega⟩ : Fin 4)) := by
  unfold filledOmegaSource
  apply norm_boundedLipschitzHolderSource_le
  exact filledOmegaModeBound_nonneg _

def filledOmegaC2Jet {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) : FilledC2HolderJet (filledDoublingA d) α :=
  filledCylinderRadialC2Jet (filledOmegaSource hd0 hd hα1 0) (filledOmegaSource hd0 hd hα1 1)
    (filledOmegaSource hd0 hd hα1 2) (filledOmegaMode d 0) (filledOmegaMode d 1) (filledOmegaMode d 2)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun t _ => (filledOmegaMode_hasDerivAt hd0 hd 0 t).hasDerivWithinAt)
    (fun t _ => (filledOmegaMode_hasDerivAt hd0 hd 1 t).hasDerivWithinAt)

theorem filledOmegaC2Jet_value {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) (p : FilledCylinder (filledDoublingA d)) (θ : ℝ) :
    values ((filledOmegaC2Jet hd0 hd hα1).val 0) p=filledDoublingArticleOmega d (p.1.val,θ) :=
  filledOmegaRadial_eq_articleOmega hd0 hd p.1.val θ

def filledOmegaC2JetBound : ℝ :=
  max (max (2*filledOmegaModeBound 0) (filledOmegaModeBound 1))
    (max (max (2*filledOmegaModeBound 1) (filledOmegaModeBound 2))
      (max (2*filledOmegaModeBound 2) (filledOmegaModeBound 3)))

theorem norm_filledOmegaC2Jet_le {d : ℝ} (hd0 : FilledRange d) (hd : d≤1/2) {α : ℝ≥0}
    (hα1 : (α : ℝ)≤1) : ‖filledOmegaC2Jet hd0 hd hα1‖≤filledOmegaC2JetBound := by
  apply norm_filledCylinderRadialC2Jet_le
  · exact ((mul_nonneg (by norm_num : (0 : ℝ)≤2) (filledOmegaModeBound_nonneg 0)).trans
      (le_max_left _ _)).trans (le_max_left _ _)
  · exact (norm_filledOmegaSource_le hd0 hd hα1 0).trans (le_max_left _ _)
  · exact (norm_filledOmegaSource_le hd0 hd hα1 1).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (norm_filledOmegaSource_le hd0 hd hα1 2).trans ((le_max_right _ _).trans (le_max_right _ _))

end Steklov.Realization.Analytic
