module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ShrinkingLemma
public import SteklovLean.Realization.Finite.BoundaryCollarJets
public import SteklovLean.Realization.Finite.BulkReflection
public import SteklovLean.Realization.Finite.NativeFieldReflection

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- A uniform summable majorant for all actual mixed reflected modes with
half a unit of combined separation from the physical boundary. -/
theorem greenReflectedMixedTerm_half_gap_majorant (m r l : ℕ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ c : ℝ, 0 < c → c < 1 → ∀ k : ℕ,
      ∀ t s phi : ℝ, 0 ≤ t → 0 ≤ s → (1/2:ℝ) ≤ t+s-2*Real.artanh c →
        ‖greenReflectedMixedTerm m r l c (k+2) t s phi‖ ≤ b k := by
  obtain ⟨C,hC,hbound⟩ := greenReflectedMixedTerm_bound m r
  let N := m+r+l+4
  let b := fun k : ℕ => C*(((k+2:ℕ):ℝ)^N)*Real.exp (-((k:ℝ)+2)/2)
  have hq : ‖Real.exp (-(1/2:ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one N hq).mul_left C).comp_injective
    (show Function.Injective (fun k : ℕ => k+2) from fun i j h => Nat.add_right_cancel h)
  have hb : Summable b := by
    convert hs using 1 <;> first | rfl |
      (funext k; dsimp [b,Function.comp_def];
        rw [show -((k:ℝ)+2)/2 = ((k+2:ℕ):ℝ)*(-(1/2:ℝ)) by push_cast; ring,
          Real.exp_nat_mul]; ring)
  refine ⟨b,hb,?_⟩
  intro c hc hc1 k t s phi ht hs hgap
  have hn : 0 ≤ ((k+2:ℕ):ℝ) := by positivity
  have he : Real.exp (-((k+2:ℕ):ℝ)*(t+s-2*Real.artanh c)) ≤
      Real.exp (-((k:ℝ)+2)/2) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have hh := mul_nonneg hn (show 0 ≤ t+s-2*Real.artanh c-1/2 by linarith)
    nlinarith
  rw [Real.norm_eq_abs]
  calc
    _ ≤ C*((k+2:ℕ):ℝ)^(m+r+l+4)*
        Real.exp (-((k+2:ℕ):ℝ)*(t+s-2*Real.artanh c)) :=
      hbound l c hc hc1 (k+2) (by omega) t s phi ht hs
    _ ≤ C*((k+2:ℕ):ℝ)^(m+r+l+4)*Real.exp (-((k:ℝ)+2)/2) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = b k := rfl

/-- The mode and derivative series converge absolutely at the half-gap. -/
theorem greenReflectedMixedTerm_summable_norm_half_gap (m r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hgap : (1/2:ℝ) ≤ t+s-2*Real.artanh c) (phi : ℝ) :
    Summable (fun k : ℕ => ‖greenReflectedMixedTerm m r l c (k+2) t s phi‖) := by
  obtain ⟨b,hb,hbound⟩ := greenReflectedMixedTerm_half_gap_majorant m r l
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    (fun k => hbound c hc hc1 k t s phi ht hs hgap) hb

variable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
include ha hb

theorem greenReflectedMixedJetSeries_joint_hasFDerivAt_halfGap (m r l : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hg : (1/2:ℝ) ≤ a+b-2*Real.artanh c) (p : (ℝ × ℝ) × ℝ)
    (ht : a < p.1.1) (hs : b < p.1.2) :
    HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r l c q.1.1 q.1.2 q.2)
      (threeCoordinateGradient
        (greenReflectedMixedJetSeries (m+1) r l c p.1.1 p.1.2 p.2)
        (greenReflectedMixedJetSeries m (r+1) l c p.1.1 p.1.2 p.2)
        (greenReflectedMixedJetSeries m r (l+1) c p.1.1 p.1.2 p.2)) p := by
  let P1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let P2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let P3 := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  let F := fun (k : ℕ) (q : (ℝ × ℝ) × ℝ) => greenReflectedMixedTerm m r l c (k+2) q.1.1 q.1.2 q.2
  let R := fun (k : ℕ) (q : (ℝ × ℝ) × ℝ) => greenReflectedMixedTerm (m+1) r l c (k+2) q.1.1 q.1.2 q.2
  let S := fun (k : ℕ) (q : (ℝ × ℝ) × ℝ) => greenReflectedMixedTerm m (r+1) l c (k+2) q.1.1 q.1.2 q.2
  let A := fun (k : ℕ) (q : (ℝ × ℝ) × ℝ) => greenReflectedMixedTerm m r (l+1) c (k+2) q.1.1 q.1.2 q.2
  let G := fun k q => R k q • P1+S k q • P2+A k q • P3
  have hder (k : ℕ) (q : (ℝ × ℝ) × ℝ) : HasFDerivAt (F k) (G k q) q := by
    have hcos : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (((k+2 : ℕ) : ℝ)*t)) := by fun_prop
    have hr := (ContDiff.differentiable_iteratedDeriv' m
      ((greenDecayingMode_contDiff c (k+2)).of_le (by simp)) q.1.1).hasDerivAt
    have hs := (ContDiff.differentiable_iteratedDeriv' r
      ((greenDecayingMode_contDiff c (k+2)).of_le (by simp)) q.1.2).hasDerivAt
    have ha := (ContDiff.differentiable_iteratedDeriv' l (hcos.of_le (by simp)) q.2).hasDerivAt
    have hfst : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => z.1)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) q := hasFDerivAt_fst
    have h1 : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => z.1.1) P1 q :=
      hasFDerivAt_fst.comp q hfst
    have h2 : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => z.1.2) P2 q :=
      hasFDerivAt_snd.comp q hfst
    have h3 : HasFDerivAt (fun z : (ℝ × ℝ) × ℝ => z.2) P3 q := hasFDerivAt_snd
    have hh := ((((hr.comp_hasFDerivAt q h1).const_mul
      (greenModeReflection c (k+2)/(2*((k+2 : ℕ) : ℝ)*(((k+2 : ℕ) : ℝ)^2-1)))).mul
        (hs.comp_hasFDerivAt q h2)).mul (ha.comp_hasFDerivAt q h3))
    convert! hh using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [G,R,S,A,P1,P2,P3,greenReflectedMixedTerm,iteratedDeriv_succ]
    ring
  obtain ⟨br,hbr,hbrbound⟩ := greenReflectedMixedTerm_half_gap_majorant (m+1) r l
  obtain ⟨bs,hbs,hbsbound⟩ := greenReflectedMixedTerm_half_gap_majorant m (r+1) l
  obtain ⟨ba,hba,hbabound⟩ := greenReflectedMixedTerm_half_gap_majorant m r (l+1)
  let U := (Ioi a ×ˢ Ioi b) ×ˢ (univ : Set ℝ)
  have hnorm (k : ℕ) (q : (ℝ × ℝ) × ℝ) (hq : q ∈ U) : ‖G k q‖ ≤ br k+bs k+ba k := by
    have hr : ‖R k q‖ ≤ br k := hbrbound c hc hc1 k q.1.1 q.1.2 q.2 (ha.trans hq.1.1.le) (hb.trans hq.1.2.le) (hg.trans (sub_le_sub_right (add_le_add hq.1.1.le hq.1.2.le) _))
    have hs : ‖S k q‖ ≤ bs k := hbsbound c hc hc1 k q.1.1 q.1.2 q.2 (ha.trans hq.1.1.le) (hb.trans hq.1.2.le) (hg.trans (sub_le_sub_right (add_le_add hq.1.1.le hq.1.2.le) _))
    have ha : ‖A k q‖ ≤ ba k := hbabound c hc hc1 k q.1.1 q.1.2 q.2 (ha.trans hq.1.1.le) (hb.trans hq.1.2.le) (hg.trans (sub_le_sub_right (add_le_add hq.1.1.le hq.1.2.le) _))
    exact (threeCoordinateGradient_norm_le (R k q) (S k q) (A k q)).trans
      (by simpa only [Real.norm_eq_abs] using add_le_add (add_le_add hr hs) ha)
  have hp : p ∈ U := ⟨⟨ht,hs⟩,mem_univ _⟩
  have hsum := hasFDerivAt_tsum_of_isPreconnected ((hbr.add hbs).add hba)
    ((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ)
    (((convex_Ioi a).isPreconnected.prod (convex_Ioi b).isPreconnected).prod isPreconnected_univ)
    (fun k q _ => hder k q) hnorm hp
    (Summable.of_norm (greenReflectedMixedTerm_summable_norm_half_gap m r l hc hc1 (ha.trans ht.le) (hb.trans hs.le) (hg.trans (sub_le_sub_right (add_le_add ht.le hs.le) _)) p.2)) hp
  have hr : Summable (fun k => R k p) :=
    Summable.of_norm (greenReflectedMixedTerm_summable_norm_half_gap (m+1) r l hc hc1 (ha.trans ht.le) (hb.trans hs.le) (hg.trans (sub_le_sub_right (add_le_add ht.le hs.le) _)) p.2)
  have hs' : Summable (fun k => S k p) :=
    Summable.of_norm (greenReflectedMixedTerm_summable_norm_half_gap m (r+1) l hc hc1 (ha.trans ht.le) (hb.trans hs.le) (hg.trans (sub_le_sub_right (add_le_add ht.le hs.le) _)) p.2)
  have ha : Summable (fun k => A k p) :=
    Summable.of_norm (greenReflectedMixedTerm_summable_norm_half_gap m r (l+1) hc hc1 (ha.trans ht.le) (hb.trans hs.le) (hg.trans (sub_le_sub_right (add_le_add ht.le hs.le) _)) p.2)
  dsimp only [G] at hsum
  rw [((hr.smul_const P1).add (hs'.smul_const P2)).tsum_add (ha.smul_const P3),
    (hr.smul_const P1).tsum_add (hs'.smul_const P2),hr.tsum_smul_const,hs'.tsum_smul_const,ha.tsum_smul_const] at hsum
  exact hsum

/-- Actual JOINT C-infinity of EVERY reflected mixed jet, on its original
open gap rectangle and the entire angular lift. -/
theorem greenReflectedMixedJetSeries_joint_contDiffOn_halfGap (m r l : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hg : (1/2:ℝ) ≤ a+b-2*Real.artanh c) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r l c p.1.1 p.1.2 p.2)
      ((Ioi a ×ˢ Ioi b) ×ˢ (univ : Set ℝ)) := by
  let U := (Ioi a ×ˢ Ioi b) ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := (isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ
  have hd (m r l : ℕ) (p : (ℝ × ℝ) × ℝ) (hp : p ∈ U) :=
    greenReflectedMixedJetSeries_joint_hasFDerivAt_halfGap ha hb m r l hc hc1 hg p hp.1.1 hp.1.2
  have hall : ∀ n : ℕ, ∀ m r l : ℕ, ContDiffOn ℝ n
      (fun p : (ℝ × ℝ) × ℝ => greenReflectedMixedJetSeries m r l c p.1.1 p.1.2 p.2) U := by
    intro n
    induction n with
    | zero =>
      intro m r l
      exact contDiffOn_zero.mpr (fun p hp => (hd m r l p hp).continuousAt.continuousWithinAt)
    | succ n ih =>
      intro m r l
      rw [show ((n+1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω)+1 by simp]
      apply (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
      refine ⟨fun p hp => (hd m r l p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
      have hh : ContDiffOn ℝ n (fun p : (ℝ × ℝ) × ℝ => threeCoordinateGradient
          (greenReflectedMixedJetSeries (m+1) r l c p.1.1 p.1.2 p.2)
          (greenReflectedMixedJetSeries m (r+1) l c p.1.1 p.1.2 p.2)
          (greenReflectedMixedJetSeries m r (l+1) c p.1.1 p.1.2 p.2)) U := by
        unfold threeCoordinateGradient
        exact (((ih (m+1) r l).smul contDiffOn_const).add
          ((ih m (r+1) l).smul contDiffOn_const)).add ((ih m r (l+1)).smul contDiffOn_const)
      apply hh.congr
      intro p hp
      exact (hd m r l p hp).fderiv
  exact contDiffOn_infty.mpr (fun n => hall n m r l)


omit ha hb in
/-- The reflected Green series is smooth at every positive pair of heights
with strictly more than half a unit of combined boundary separation. -/
theorem greenReflectedSeries_joint_contDiffAt_halfGap {c t s φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 < t) (hs : 0 < s)
    (hgap : (1/2:ℝ) < t+s-2*Real.artanh c) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => greenReflectedSeries c q.1.2 (q.1.1,q.2))
      ((t,s),φ) := by
  let ε := min t (min s (t+s-2*Real.artanh c-1/2))/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεt : ε ≤ t/4 := by dsimp [ε]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hεs : ε ≤ s/4 := by
    dsimp [ε]
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hεg : ε ≤ (t+s-2*Real.artanh c-1/2)/4 := by
    dsimp [ε]
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have ha : 0 ≤ t-ε := by linarith
  have hb : 0 ≤ s-ε := by linarith
  have hg : (1/2:ℝ) ≤ (t-ε)+(s-ε)-2*Real.artanh c := by linarith
  have H := (greenReflectedMixedJetSeries_joint_contDiffOn_halfGap
    (a := t-ε) (b := s-ε) ha hb 0 0 0 hc hc1 hg).contDiffAt
      (((isOpen_Ioi.prod isOpen_Ioi).prod isOpen_univ).mem_nhds
        (show ((t,s),φ) ∈ (Ioi (t-ε) ×ˢ Ioi (s-ε)) ×ˢ (univ : Set ℝ) from
          ⟨⟨by change t-ε < t; linarith,by change s-ε < s; linarith⟩,mem_univ _⟩))
  simpa only [greenReflectedMixedJetSeries_zero] using H

omit ha hb in
/-- The original interior-pole extension has a smooth ambient germ at the
physical boundary, even when its height is exactly one unit away. -/
theorem interiorPole_extension_smooth_boundary {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c)
    (hp : Real.artanh c+1 ≤ ((p.1.1):ℝ)) (φ : ℝ) :
    ContDiffAt ℝ ∞ (BulkInterior.extensionField c p.1.1) (Real.artanh c,φ) := by
  have hcpos : 0 < Real.artanh c := Real.artanh_pos ⟨hc,hc1⟩
  have hs : 0 < ((p.1.1):ℝ) := by linarith
  have hgap : (1/2:ℝ) < Real.artanh c+(p.1.1:ℝ)-2*Real.artanh c := by linarith
  have hR := greenReflectedSeries_joint_contDiffAt_halfGap hc hc1 hcpos hs hgap
    (φ := φ)
  have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.1,(p.1.1:ℝ)),q.2)) := by fun_prop
  have hR' : ContDiffAt ℝ ∞ (greenReflectedSeries c p.1.1) (Real.artanh c,φ) := by
    have hh := hR.comp (Real.artanh c,φ) hmap.contDiffAt
    simpa only [Function.comp_def] using hh
  have hF := BulkInterior.field_smooth hc hc1 hd
    (le_refl |c⁻¹-Real.artanh c|) hcpos.le hp φ
  exact hF.sub (contDiffAt_const.mul hR')

omit ha hb in
/-- The constructed smooth germ equals the original interior pole on a
whole one-sided neighborhood of the actual boundary point. -/
theorem interiorPole_pullback_smooth_boundary_germ {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (p : InteriorCylinderPole c) (hp : Real.artanh c+1 ≤ ((p.1.1):ℝ)) (φ : ℝ) :
    ∃ F : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ F (Real.artanh c,φ) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (Real.artanh c,φ), Real.artanh c ≤ q.1 →
        F q = interiorCylinderPolePullback c p q.1 q.2 := by
  refine ⟨BulkInterior.extensionField c p.1.1,
    interiorPole_extension_smooth_boundary hc hc1 hd p hp φ,?_⟩
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds p.2] with q hq hqt
  have hnq : twoPointNativeEvaluation c p.1.2 q.1 hqt q.2 ≠ p.1 := by
    intro he
    exact hq.ne (congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) he)
  have hpole : twoPointNativePole c p.1.2 p.1.1 p.2 = p := rfl
  have hnq' : twoPointNativeEvaluation c p.1.2 q.1 hqt q.2 ≠
      (twoPointNativePole c p.1.2 p.1.1 p.2).1 := by simpa only [hpole] using hnq
  rw [BulkInterior.extension_eq hc hc1 p.1.2 hqt hq,
    interiorCylinderTwoPointPullback,dite_eq_left p.2,dite_eq_left hqt,dite_eq_left hnq',
    interiorCylinderPolePullback,dite_eq_left hqt,interiorCylinderPoleFieldExtension]
  have hnq'' : (⟨q.1,hqt⟩,p.1.2+(q.2 : AddCircle (2*Real.pi))) ≠ p.1 := hnq
  rw [dite_eq_right hnq'']
  rfl

omit ha hb in
/-- Every original boundary pole has a smooth ambient germ on the closed
physical side at any separated boundary angle, without an angular cut. -/
theorem boundaryPole_pullback_smooth_boundary_germ {c φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (v : AddCircle (2*Real.pi))
    (hφ : (φ : Real.Angle) ≠ 0) :
    ∃ F : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ F (Real.artanh c,φ) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (Real.artanh c,φ), Real.artanh c ≤ q.1 →
        F q = boundaryCylinderPolePullback c v q.1 q.2 := by
  obtain ⟨r,hr,hrep⟩ := angle_exists_positive_representative (φ : Real.Angle) hφ
  let shift : ℝ × ℝ → ℝ × ℝ := fun q => (q.1,r+(q.2-φ))
  let F : ℝ × ℝ → ℝ := fun q => BoundaryCollar.field c (shift q).1 (shift q).2
  have hshift : ContDiff ℝ ∞ shift := by dsimp [shift]; fun_prop
  have hshift0 : shift (Real.artanh c,φ) = (Real.artanh c,r) := by simp [shift]
  have hs := (BoundaryCollar.smooth_extension hc hc1 le_rfl (fun _ => hr) v).1
  have hF : ContDiffAt ℝ ∞ F (Real.artanh c,φ) := by
    have hh : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => BoundaryCollar.field c q.1 q.2)
        (shift (Real.artanh c,φ)) := by simpa only [hshift0] using hs
    exact hh.comp _ hshift.contDiffAt
  refine ⟨F,hF,?_⟩
  have hangle : ∀ᶠ q : ℝ × ℝ in 𝓝 (Real.artanh c,φ), r+(q.2-φ) ∈ Ioo (0:ℝ) (2*Real.pi) := by
    have h : Continuous (fun q : ℝ × ℝ => r+(q.2-φ)) := by fun_prop
    have hh : Tendsto (fun q : ℝ × ℝ => r+(q.2-φ))
        (𝓝 (Real.artanh c,φ)) (𝓝 r) := by simpa using h.continuousAt.tendsto (x := (Real.artanh c,φ))
    exact hh.eventually (isOpen_Ioo.mem_nhds hr)
  filter_upwards [hangle] with q hq ht
  have hrep' : (r : AddCircle (2*Real.pi)) = (φ : AddCircle (2*Real.pi)) := hrep
  have he : (((r+(q.2-φ):ℝ) : AddCircle (2*Real.pi))) = (q.2 : AddCircle (2*Real.pi)) := by
    rw [AddCircle.coe_add,AddCircle.coe_sub,hrep']
    abel
  have hpull : boundaryCylinderPolePullback c v q.1 (r+(q.2-φ)) =
      boundaryCylinderPolePullback c v q.1 q.2 := by
    rw [boundaryCylinderPolePullback,dite_eq_left ht,
      boundaryCylinderPolePullback,dite_eq_left ht]
    change boundaryCylinderPoleFieldExtension c v
      (⟨q.1,ht⟩,v+((r+(q.2-φ):ℝ) : AddCircle (2*Real.pi))) =
      boundaryCylinderPoleFieldExtension c v (⟨q.1,ht⟩,v+(q.2 : AddCircle (2*Real.pi)))
    rw [he]
  calc
    F q = boundaryCylinderPolePullback c v q.1 (r+(q.2-φ)) :=
      BoundaryCollar.closed_eq hc hc1 ht (fun _ => hq) v
    _ = _ := hpull

omit ha hb in
/-- The complete actual finite native field has one smooth ambient germ on
the physical side near every separated boundary point. -/
theorem articleNativeFieldLift_smooth_boundary_germ {c θ : ℝ} {I J : Type*}
    [Fintype I] [Fintype J] (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (p : I → InteriorCylinderPole c) (v : J → AddCircle (2*Real.pi))
    (w : I → ℝ) (z : J → ℝ) (b : ℝ)
    (hp : ∀ i, Real.artanh c+1 ≤ ((p i).1.1:ℝ))
    (hsep : ∀ j, (θ : AddCircle (2*Real.pi)) ≠ v j) :
    ∃ F : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ F (Real.artanh c,θ) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (Real.artanh c,θ), Real.artanh c ≤ q.1 →
        F q = articleNativeFieldLift p v w z b q := by
  classical
  let α := fun j => Real.Angle.toReal (v j : Real.Angle)
  let β := fun i => Real.Angle.toReal (((p i).1.2) : Real.Angle)
  have hi (i : I) := interiorPole_pullback_smooth_boundary_germ hc hc1 hd (p i) (hp i) (θ-β i)
  choose Fi hFi hFi_eq using hi
  have hsep' (j : J) : ((θ-α j : ℝ) : Real.Angle) ≠ 0 := by
    change ((θ-α j : ℝ) : AddCircle (2*Real.pi)) ≠ 0
    have ha : ((α j : ℝ) : AddCircle (2*Real.pi)) = v j := Real.Angle.coe_toReal _
    rw [AddCircle.coe_sub,ha]
    exact sub_ne_zero.mpr (hsep j)
  have hj (j : J) := boundaryPole_pullback_smooth_boundary_germ hc hc1 (v j) (hsep' j)
  choose Fj hFj hFj_eq using hj
  let shiftI : I → ℝ × ℝ → ℝ × ℝ := fun i q => (q.1,q.2-β i)
  let shiftJ : J → ℝ × ℝ → ℝ × ℝ := fun j q => (q.1,q.2-α j)
  let F : ℝ × ℝ → ℝ := fun q => b*upsilon c q.1 +
    (∑ i, w i * Fi i (shiftI i q)) + ∑ j, z j * Fj j (shiftJ j q)
  have hI (i : I) : ContDiffAt ℝ ∞ (fun q => Fi i (shiftI i q)) (Real.artanh c,θ) := by
    apply (hFi i).comp (Real.artanh c,θ)
    dsimp [shiftI]
    fun_prop
  have hJ (j : J) : ContDiffAt ℝ ∞ (fun q => Fj j (shiftJ j q)) (Real.artanh c,θ) := by
    apply (hFj j).comp (Real.artanh c,θ)
    dsimp [shiftJ]
    fun_prop
  have hF : ContDiffAt ℝ ∞ F (Real.artanh c,θ) := by
    dsimp only [F]
    exact ((contDiffAt_const.mul ((upsilon_contDiff c).contDiffAt.comp _ contDiffAt_fst)).add
      (ContDiffAt.sum (fun i _ => contDiffAt_const.mul (hI i)))).add
      (ContDiffAt.sum (fun j _ => contDiffAt_const.mul (hJ j)))
  refine ⟨F,hF,?_⟩
  have hnearI (i : I) : ∀ᶠ q : ℝ × ℝ in 𝓝 (Real.artanh c,θ),
      Real.artanh c ≤ q.1 → Fi i (shiftI i q) = interiorCylinderPolePullback c (p i) q.1 (q.2-β i) := by
    have ht : Tendsto (shiftI i) (𝓝 (Real.artanh c,θ)) (𝓝 (Real.artanh c,θ-β i)) := by
      have h : Continuous (shiftI i) := by dsimp [shiftI]; fun_prop
      simpa [shiftI] using h.continuousAt.tendsto
    filter_upwards [ht.eventually (hFi_eq i)] with q hq hqt
    exact hq hqt
  have hnearJ (j : J) : ∀ᶠ q : ℝ × ℝ in 𝓝 (Real.artanh c,θ),
      Real.artanh c ≤ q.1 → Fj j (shiftJ j q) = boundaryCylinderPolePullback c (v j) q.1 (q.2-α j) := by
    have ht : Tendsto (shiftJ j) (𝓝 (Real.artanh c,θ)) (𝓝 (Real.artanh c,θ-α j)) := by
      have h : Continuous (shiftJ j) := by dsimp [shiftJ]; fun_prop
      simpa [shiftJ] using h.continuousAt.tendsto
    filter_upwards [ht.eventually (hFj_eq j)] with q hq hqt
    exact hq hqt
  filter_upwards [Filter.eventually_all.mpr hnearI,Filter.eventually_all.mpr hnearJ] with q hI' hJ' hqt
  simp only [F,articleNativeFieldLift,dite_eq_left hqt,articleNativeFiniteField]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hI' i hqt,interiorPolePullback_absolute (p i) hqt]
  · apply Finset.sum_congr rfl
    intro j _
    rw [hJ' j hqt,boundaryPolePullback_absolute (v j) hqt]

end SteklovLean.Realization.Finite


