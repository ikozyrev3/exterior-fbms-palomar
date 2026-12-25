module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Finite.ScaledHolderIsometry
public import SteklovLean.Realization.Finite.ScaledHolderProductBound

@[expose] public section

noncomputable section
open Set
open scoped ENNReal NNReal Topology BigOperators ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.ScaledHolder
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The FOUR literal original chart domains at their outer physical scale.
This records source GEOMETRY only, with no field or estimate as a premise. -/
def IsChartDomain (s : Set Plane) (r : ℝ) : Prop :=
  s = Metric.closedBall 0 r ∨ s = closedHalfDisk r ∨
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ (s = closedAnnulus ρ r ∨ s = closedHalfAnnulus ρ r)

theorem IsChartDomain.uniqueDiffOn {s : Set Plane} {r : ℝ} (hc : IsChartDomain s r) (hr : 0 < r) :
    UniqueDiffOn ℝ s := by
  rcases hc with h|h|⟨ρ,hρ,hρr,h|h⟩ <;> subst s
  · exact closedBall_uniqueDiffOn 0 hr
  · exact closedHalfDisk_uniqueDiffOn hr
  · exact closedAnnulus_uniqueDiffOn hρ hρr
  · exact closedHalfAnnulus_uniqueDiffOn hρ hρr


/-- Actual all-lower-jet control on ALL four domains, including original
one-sided boundaries and nonconvex annuli. All geometry is discharged. -/
theorem IsChartDomain.lower_jet_holder_bound {s : Set Plane} {r a : ℝ}
    (hc : IsChartDomain s r) (hr : 0 < r) {u : Plane → F} {k j : ℕ}
    (hu : ContDiffOn ℝ k u s) (hj : j < k) (ha : a ≤ 1)
    (hfinite : eSupNormOn s (iteratedFDerivWithin ℝ (j+1) u s) < ⊤) :
    eHolderSeminormOn s a (iteratedFDerivWithin ℝ j u s) ≤
      ENNReal.ofReal ((eSupNormOn s (iteratedFDerivWithin ℝ (j+1) u s)).toReal*
        (1+Real.pi)*(2*r)^(1-a)) := by
  have hconvex (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
      (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) :=
    _root_.SteklovLean.Realization.Finite.ScaledHolder.lower_jet_holder_bound s hs huq hu hj ha (by linarith : 0 < 2*r) hd hfinite
  rcases hc with h|h|⟨ρ,hρ,hρr,h|h⟩ <;> subst s
  · apply (hconvex (convex_closedBall 0 r) (closedBall_uniqueDiffOn 0 hr)
      (fun _ hx _ hy => closedBall_dist_le_twice_radius 0 hx hy)).trans
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg (mul_nonneg
      (show 0 ≤ (eSupNormOn (Metric.closedBall 0 r)
        (iteratedFDerivWithin ℝ (j+1) u (Metric.closedBall 0 r))).toReal from ENNReal.toReal_nonneg)
      (Real.rpow_nonneg (by positivity : 0 ≤ 2*r) (1-a))) Real.pi_pos.le]
  · apply (hconvex (closedHalfDisk_convex r) (closedHalfDisk_uniqueDiffOn hr)
      (fun _ hx _ hy => closedBall_dist_le_twice_radius 0 hx.1 hy.1)).trans
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg (mul_nonneg
      (show 0 ≤ (eSupNormOn (closedHalfDisk r)
        (iteratedFDerivWithin ℝ (j+1) u (closedHalfDisk r))).toReal from ENNReal.toReal_nonneg)
      (Real.rpow_nonneg (by positivity : 0 ≤ 2*r) (1-a))) Real.pi_pos.le]
  · exact euclideanAnnulus_lower_jet_holder_bound hρ hρr hu hj ha hfinite
  · exact euclideanHalfAnnulus_lower_jet_holder_bound hρ hρr hu hj ha hfinite

/-- Exact cancellation of physical scale on ALL four actual domains.
The remaining constant depends only on alpha, never on radius or order. -/
theorem MemScaledHolder.chart_weighted_lower_jet_holder_le {s : Set Plane} {k : ℕ} {a r : ℝ}
    {u : Plane → F} (hu : MemScaledHolder s k a r u) (hc : IsChartDomain s r)
    {j : ℕ} (hj : j < k) :
    ENNReal.ofReal (r^((j : ℝ)+a))*eHolderSeminormOn s a (iteratedFDerivWithin ℝ j u s) ≤
      ENNReal.ofReal ((1+Real.pi)*(2 : ℝ)^(1-a))*eScaledHolderNorm s k a r u := by
  let S := eSupNormOn s (iteratedFDerivWithin ℝ (j+1) u s)
  have hfinite : S < ⊤ := hu.jet_sup_lt_top (Nat.succ_le_of_lt hj)
  have h := hc.lower_jet_holder_bound hu.2.2.1 hu.2.2.2.1 hj hu.2.1.le hfinite
  calc
    _ ≤ ENNReal.ofReal (r^((j : ℝ)+a))*ENNReal.ofReal (S.toReal*(1+Real.pi)*(2*r)^(1-a)) :=
      mul_le_mul' le_rfl h
    _ = ENNReal.ofReal ((1+Real.pi)*(2 : ℝ)^(1-a))*(ENNReal.ofReal (r^(j+1))*S) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hu.2.2.1 _).le]
      have he : r^((j : ℝ)+a)*(S.toReal*(1+Real.pi)*(2*r)^(1-a)) =
          ((1+Real.pi)*(2 : ℝ)^(1-a))*(r^(j+1)*S.toReal) := by
        calc
          _ = (r^((j : ℝ)+a)*(2*r)^(1-a))*(S.toReal*(1+Real.pi)) := by ring
          _ = _ := by rw [radius_holder_weight_identity hu.2.2.1]; ring
      rw [he,ENNReal.ofReal_mul (by positivity : 0 ≤ (1+Real.pi)*(2 : ℝ)^(1-a)),
        ENNReal.ofReal_mul (pow_nonneg hu.2.2.1.le _),ENNReal.ofReal_toReal hfinite.ne]
    _ ≤ _ := mul_le_mul' le_rfl
      (weighted_jet_sup_le_eScaledHolderNorm s k (j+1) a r u (Nat.succ_le_of_lt hj))

/-- One fixed numerical order-reduction constant for the FOUR actual
source domains, uniform in both radii, all orders and alpha in (0,1). -/
theorem MemScaledHolder.chart_eNorm_lower_order_le {s : Set Plane} {k m : ℕ} {a r : ℝ}
    {u : Plane → F} (hu : MemScaledHolder s k a r u) (hc : IsChartDomain s r) (hm : m < k) :
    eScaledHolderNorm s m a r u ≤ 11*eScaledHolderNorm s k a r u := by
  have hpow : (2 : ℝ)^(1-a) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hu.1])
      _ = _ := Real.rpow_one _
  have hC : ENNReal.ofReal ((1+Real.pi)*(2 : ℝ)^(1-a)) ≤ 10 := by
    rw [ENNReal.ofReal_le_ofNat]
    nlinarith [Real.pi_lt_four,mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 1+Real.pi)]
  have hH := (hu.chart_weighted_lower_jet_holder_le hc hm).trans (mul_le_mul' hC le_rfl)
  calc
    _ ≤ eScaledHolderNorm s k a r u + 10*eScaledHolderNorm s k a r u :=
      add_le_add (partial_jet_sum_le_eScaledHolderNorm s k m a r u hm.le) hH
    _ = _ := by ring


/-- Finite ORIGINAL classes drop order on the genuine nonconvex chart
domains, with every needed finiteness derived from the original full norm. -/
theorem MemScaledHolder.of_order_le_chart {s : Set Plane} {k m : ℕ} {a r : ℝ}
    {u : Plane → F} (hu : MemScaledHolder s k a r u) (hc : IsChartDomain s r) (hm : m ≤ k) :
    MemScaledHolder s m a r u := by
  by_cases he : m=k
  · simpa only [he] using hu
  refine ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1.of_le (by exact_mod_cast hm),?_⟩
  exact lt_of_le_of_lt (hu.chart_eNorm_lower_order_le hc (lt_of_le_of_ne hm he))
    (ENNReal.mul_lt_top (by norm_num) hu.2.2.2.2)

/-- Original finite classes are closed under every actual continuous
bilinear operator at EVERY order on all FOUR literal chart domains. -/
theorem memScaledHolder_bilinear_chart {s : Set Plane} {r : ℝ} (hc : IsChartDomain s r)
    (k : ℕ) (B : F →L[ℝ] G →L[ℝ] H) {a : ℝ} {f : Plane → F} {g : Plane → G}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    MemScaledHolder s k a r (fun x => B (f x) (g x)) := by
  have huq := hc.uniqueDiffOn hf.2.2.1
  induction k generalizing F G H with
  | zero =>
    have hSf : eSupNormOn s f < ⊤ := by
      simpa only [eSupNormOn_jet_zero] using hf.jet_sup_lt_top (le_refl 0)
    have hSg : eSupNormOn s g < ⊤ := by
      simpa only [eSupNormOn_jet_zero] using hg.jet_sup_lt_top (le_refl 0)
    have hHf : eHolderSeminormOn s a f < ⊤ := by
      simpa only [eHolderSeminormOn_jet_zero] using hf.top_holder_lt_top
    have hHg : eHolderSeminormOn s a g < ⊤ := by
      simpa only [eHolderSeminormOn_jet_zero] using hg.top_holder_lt_top
    apply (memScaledHolder_iff_components s _ 0 a r).mpr
    refine ⟨hf.1,hf.2.1,hf.2.2.1,?_,?_,?_⟩
    · exact B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.2.2.2.1.prodMk hg.2.2.2.1)
    · intro j hj
      have he : j = 0 := by omega
      subst j
      rw [eSupNormOn_jet_zero]
      exact lt_of_le_of_lt (eSupNormOn_bilinear_le s B f g)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hSf hSg))
    · rw [eHolderSeminormOn_jet_zero]
      exact lt_of_le_of_lt (eHolderSeminormOn_bilinear_le s a B f g)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hSf hHg,ENNReal.mul_lt_top hHf hSg⟩))
  | succ k ih =>
    have hfk : MemScaledHolder s k a r f := hf.of_order_le_chart hc (Nat.le_succ k)
    have hgk : MemScaledHolder s k a r g := hg.of_order_le_chart hc (Nat.le_succ k)
    have hDf := hf.fderivWithin huq
    have hDg := hg.fderivWithin huq
    have hR : MemScaledHolder s k a r (fun x => B.precompR Plane (f x) (_root_.fderivWithin ℝ g s x)) :=
      ih (B.precompR Plane) hfk hDg
    have hL : MemScaledHolder s k a r (fun x => B.precompL Plane (_root_.fderivWithin ℝ f s x) (g x)) :=
      ih (B.precompL Plane) hDf hgk
    have hsum := hR.add hL huq
    have he : EqOn (fun x => B.precompR Plane (f x) (_root_.fderivWithin ℝ g s x) +
        B.precompL Plane (_root_.fderivWithin ℝ f s x) (g x))
        (_root_.fderivWithin ℝ (fun x => B (f x) (g x)) s) s := by
      intro x hx
      exact (B.fderivWithin_of_bilinear (hf.2.2.2.1.differentiableOn (by norm_num) x hx)
        (hg.2.2.2.1.differentiableOn (by norm_num) x hx) (huq x hx)).symm
    apply (memScaledHolder_succ_iff s huq _ k a hf.2.2.1).mpr
    refine ⟨?_,?_,hsum.congr he⟩
    · exact (B.isBoundedBilinearMap.contDiff.comp_contDiffOn
        (hf.2.2.2.1.prodMk hg.2.2.2.1)).differentiableOn (by norm_num)
    · have hSf : eSupNormOn s f < ⊤ := by
        simpa only [eSupNormOn_jet_zero] using hf.jet_sup_lt_top (Nat.zero_le (k+1))
      have hSg : eSupNormOn s g < ⊤ := by
        simpa only [eSupNormOn_jet_zero] using hg.jet_sup_lt_top (Nat.zero_le (k+1))
      exact lt_of_le_of_lt (eSupNormOn_bilinear_le s B f g)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hSf hSg))


theorem MemScaledHolder.mul_chart {s : Set Plane} {k : ℕ} {a r : ℝ} (hc : IsChartDomain s r)
    {f g : Plane → ℝ} (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    MemScaledHolder s k a r (fun x => f x*g x) :=
  memScaledHolder_bilinear_chart hc k (ContinuousLinearMap.mul ℝ ℝ) hf hg


/-- A fixed explicit product constant for the FOUR actual chart domains,
uniform in radii, inner radii, all fields and alpha in (0,1). -/
def chartProductConstant : ℕ → ℕ
  | 0 => 1
  | k+1 => 1+22*chartProductConstant k

theorem chartProductConstant_pos (k : ℕ) : 0 < chartProductConstant k := by
  cases k <;> simp only [chartProductConstant] <;> omega

/-- FULL quantitative original bilinear norm estimate at EVERY order,
including genuine nonconvex annuli and one-sided half-annuli. -/
theorem eScaledHolderNorm_bilinear_chart_le {s : Set Plane} {r : ℝ} (hc : IsChartDomain s r)
    (k : ℕ) (B : F →L[ℝ] G →L[ℝ] H) {a : ℝ} {f : Plane → F} {g : Plane → G}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    eScaledHolderNorm s k a r (fun x => B (f x) (g x)) ≤
      (chartProductConstant k : ℝ≥0∞)*ENNReal.ofReal ‖B‖*eScaledHolderNorm s k a r f*eScaledHolderNorm s k a r g := by
  have huq := hc.uniqueDiffOn hf.2.2.1
  induction k generalizing F G H with
  | zero => simpa only [chartProductConstant,Nat.cast_one,one_mul] using eScaledHolderNorm_zero_bilinear_le s a r B f g
  | succ k ih =>
    have hD : 0 < 2*r := by linarith [hf.2.2.1]
    have hfk := hf.of_order_le_chart hc (Nat.le_succ k)
    have hgk := hg.of_order_le_chart hc (Nat.le_succ k)
    have hDf := hf.fderivWithin huq
    have hDg := hg.fderivWithin huq
    letI : NormedAddCommGroup (Plane →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (Plane →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (Plane →L[ℝ] G) := inferInstance
    letI : NormedSpace ℝ (Plane →L[ℝ] G) := inferInstance
    letI : NormedAddCommGroup (Plane →L[ℝ] H) := inferInstance
    letI : NormedSpace ℝ (Plane →L[ℝ] H) := inferInstance
    let BR : F →L[ℝ] (Plane →L[ℝ] G) →L[ℝ] (Plane →L[ℝ] H) := B.precompR Plane
    let BL : (Plane →L[ℝ] F) →L[ℝ] G →L[ℝ] (Plane →L[ℝ] H) := B.precompL Plane
    let R := fun x => B.precompR Plane (f x) (_root_.fderivWithin ℝ g s x)
    let L := fun x => B.precompL Plane (_root_.fderivWithin ℝ f s x) (g x)
    have hR : MemScaledHolder s k a r R := memScaledHolder_bilinear_chart hc k (B.precompR Plane) hfk hDg
    have hL : MemScaledHolder s k a r L := memScaledHolder_bilinear_chart hc k (B.precompL Plane) hDf hgk
    have he : EqOn (_root_.fderivWithin ℝ (fun x => B (f x) (g x)) s) (fun x => R x+L x) s := by
      intro x hx
      exact B.fderivWithin_of_bilinear (hf.2.2.2.1.differentiableOn (by norm_num) x hx)
        (hg.2.2.2.1.differentiableOn (by norm_num) x hx) (huq x hx)
    have hpreR : ENNReal.ofReal ‖BR‖ ≤ ENNReal.ofReal ‖B‖ :=
      ENNReal.ofReal_le_ofReal (show ‖BR‖ ≤ ‖B‖ from ContinuousLinearMap.norm_precompR_le Plane B)
    have hpreL : ENNReal.ofReal ‖BL‖ ≤ ENNReal.ofReal ‖B‖ :=
      ENNReal.ofReal_le_ofReal (show ‖BL‖ ≤ ‖B‖ from ContinuousLinearMap.norm_precompL_le Plane B)
    have hRw : ENNReal.ofReal r * eScaledHolderNorm s k a r R ≤
        (11*(chartProductConstant k : ℝ≥0∞)) * ENNReal.ofReal ‖B‖ *
          eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g := by
      calc
        _ ≤ ENNReal.ofReal r * ((chartProductConstant k : ℝ≥0∞) * ENNReal.ofReal ‖BR‖ *
            eScaledHolderNorm s k a r f * eScaledHolderNorm s k a r (_root_.fderivWithin ℝ g s)) :=
          mul_le_mul' le_rfl (ih BR hfk hDg)
        _ = (chartProductConstant k : ℝ≥0∞) * ENNReal.ofReal ‖BR‖ * eScaledHolderNorm s k a r f *
            (ENNReal.ofReal r * eScaledHolderNorm s k a r (_root_.fderivWithin ℝ g s)) := by ring
        _ ≤ (chartProductConstant k : ℝ≥0∞) * ENNReal.ofReal ‖B‖ * (11*eScaledHolderNorm s (k+1) a r f) *
            eScaledHolderNorm s (k+1) a r g :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hpreR)
            (hf.chart_eNorm_lower_order_le hc (Nat.lt_succ_self k)))
            (eScaledHolderNorm_weighted_derivative_le s huq g k a hf.2.2.1)
        _ = _ := by ring
    have hLw : ENNReal.ofReal r * eScaledHolderNorm s k a r L ≤
        (11*(chartProductConstant k : ℝ≥0∞)) * ENNReal.ofReal ‖B‖ *
          eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g := by
      calc
        _ ≤ ENNReal.ofReal r * ((chartProductConstant k : ℝ≥0∞) * ENNReal.ofReal ‖BL‖ *
            eScaledHolderNorm s k a r (_root_.fderivWithin ℝ f s) * eScaledHolderNorm s k a r g) :=
          mul_le_mul' le_rfl (ih BL hDf hgk)
        _ = (chartProductConstant k : ℝ≥0∞) * ENNReal.ofReal ‖BL‖ *
            (ENNReal.ofReal r * eScaledHolderNorm s k a r (_root_.fderivWithin ℝ f s)) * eScaledHolderNorm s k a r g := by ring
        _ ≤ (chartProductConstant k : ℝ≥0∞) * ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f *
            (11*eScaledHolderNorm s (k+1) a r g) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hpreL)
            (eScaledHolderNorm_weighted_derivative_le s huq f k a hf.2.2.1))
            (hg.chart_eNorm_lower_order_le hc (Nat.lt_succ_self k))
        _ = _ := by ring
    have hSup : eSupNormOn s (fun x => B (f x) (g x)) ≤
        ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g :=
      (eSupNormOn_bilinear_le s B f g).trans (by
        rw [← mul_assoc]
        exact mul_le_mul' (mul_le_mul' le_rfl (eSupNormOn_le_eScaledHolderNorm s (k+1) a r f))
          (eSupNormOn_le_eScaledHolderNorm s (k+1) a r g))
    rw [eScaledHolderNorm_succ s huq _ k a hf.2.2.1,eScaledHolderNorm_congr s k a r he]
    calc
      _ ≤ (ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g) +
          ENNReal.ofReal r * (eScaledHolderNorm s k a r R + eScaledHolderNorm s k a r L) :=
        add_le_add hSup (mul_le_mul' le_rfl (eScaledHolderNorm_add_le s huq k a r hR.2.2.2.1 hL.2.2.2.1))
      _ ≤ (ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g) +
          ((11*(chartProductConstant k : ℝ≥0∞)) * ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g +
          (11*(chartProductConstant k : ℝ≥0∞)) * ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g) := by
        rw [mul_add]
        exact add_le_add le_rfl (add_le_add hRw hLw)
      _ = _ := by simp only [chartProductConstant,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]; ring


/-- The SAME all-order estimate for genuine finite REAL norms. -/
theorem scaledHolderNorm_bilinear_chart_le {s : Set Plane} {r : ℝ} (hc : IsChartDomain s r)
    (k : ℕ) (B : F →L[ℝ] G →L[ℝ] H) {a : ℝ} {f : Plane → F} {g : Plane → G}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    scaledHolderNorm s k a r (fun x => B (f x) (g x)) ≤
      (chartProductConstant k : ℝ)*‖B‖*scaledHolderNorm s k a r f*scaledHolderNorm s k a r g := by
  have hfinite : (chartProductConstant k : ℝ≥0∞) * ENNReal.ofReal ‖B‖ *
      eScaledHolderNorm s k a r f * eScaledHolderNorm s k a r g < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) hf.2.2.2.2) hg.2.2.2.2
  have h := ENNReal.toReal_mono hfinite.ne (eScaledHolderNorm_bilinear_chart_le hc k B hf hg)
  simpa only [scaledHolderNorm,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (norm_nonneg B)] using h

theorem eScaledHolderNorm_mul_chart_le {s : Set Plane} {r : ℝ} (hc : IsChartDomain s r)
    (k : ℕ) {a : ℝ} {f g : Plane → ℝ} (hf : MemScaledHolder s k a r f)
    (hg : MemScaledHolder s k a r g) :
    eScaledHolderNorm s k a r (fun x => f x*g x) ≤
      (chartProductConstant k : ℝ≥0∞) * eScaledHolderNorm s k a r f * eScaledHolderNorm s k a r g := by
  have h := eScaledHolderNorm_bilinear_chart_le hc k (ContinuousLinearMap.mul ℝ ℝ) hf hg
  have hc : ENNReal.ofReal ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le _ _)
  exact h.trans (by
    simpa only [mul_one] using
      (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc) (le_refl (eScaledHolderNorm s k a r f)))
        (le_refl (eScaledHolderNorm s k a r g))))

theorem scaledHolderNorm_mul_chart_le {s : Set Plane} {r : ℝ} (hc : IsChartDomain s r)
    (k : ℕ) {a : ℝ} {f g : Plane → ℝ} (hf : MemScaledHolder s k a r f)
    (hg : MemScaledHolder s k a r g) :
    scaledHolderNorm s k a r (fun x => f x*g x) ≤
      (chartProductConstant k : ℝ) * scaledHolderNorm s k a r f * scaledHolderNorm s k a r g := by
  have hfinite : (chartProductConstant k : ℝ≥0∞) * eScaledHolderNorm s k a r f * eScaledHolderNorm s k a r g < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hf.2.2.2.2) hg.2.2.2.2
  have h := ENNReal.toReal_mono hfinite.ne (eScaledHolderNorm_mul_chart_le hc k hf hg)
  simpa only [scaledHolderNorm,ENNReal.toReal_mul,ENNReal.toReal_natCast] using h


end SteklovLean.Realization.Finite.ScaledHolder


