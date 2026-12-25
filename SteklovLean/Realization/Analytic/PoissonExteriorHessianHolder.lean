module

public import SteklovLean.Realization.Analytic.HalfLiftHessianHolder
public import SteklovLean.Realization.Analytic.PoissonExteriorHessianPointBound

@[expose] public section

/-! Genuine global two-point Holder control of the Poisson Hessian on
EVERY closed exterior radius, retaining its physical scale factors. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_401c433e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem holePoisson_closed_hessian_annulus_holder {R s : ℝ} (hR : 0<R) (hs : R≤s)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (p q : ℂ) (hp0 : s≤‖p‖) (hp1 : ‖p‖≤2*s) (hq0 : s≤‖q‖) (hq1 : ‖q‖≤2*s) :
    s^(α : ℝ)*s^3*‖holePoissonClosedHessian R f (Complex.equivRealProdCLM p)-
      holePoissonClosedHessian R f (Complex.equivRealProdCLM q)‖≤
      3145728*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖*dist p q^(α : ℝ) := by
  have hs0 := hR.trans_le hs
  let r : HoleClosedRadialInterval := ⟨‖p‖/s,⟨(one_le_div hs0).mpr hp0,(div_le_iff₀ hs0).mpr hp1⟩⟩
  let t : HoleClosedRadialInterval := ⟨‖q‖/s,⟨(one_le_div hs0).mpr hq0,(div_le_iff₀ hs0).mpr hq1⟩⟩
  have hep : s • realPolarPoint r.val p.arg=Complex.equivRealProdCLM p := by
    apply Prod.ext
    · change s*(‖p‖/s*Real.cos p.arg)=p.re
      rw [← mul_assoc,mul_div_cancel₀ _ hs0.ne']
      exact Complex.norm_mul_cos_arg p
    · change s*(‖p‖/s*Real.sin p.arg)=p.im
      rw [← mul_assoc,mul_div_cancel₀ _ hs0.ne']
      exact Complex.norm_mul_sin_arg p
  have heq : s • realPolarPoint t.val q.arg=Complex.equivRealProdCLM q := by
    apply Prod.ext
    · change s*(‖q‖/s*Real.cos q.arg)=q.re
      rw [← mul_assoc,mul_div_cancel₀ _ hs0.ne']
      exact Complex.norm_mul_cos_arg q
    · change s*(‖q‖/s*Real.sin q.arg)=q.im
      rw [← mul_assoc,mul_div_cancel₀ _ hs0.ne']
      exact Complex.norm_mul_sin_arg q
  have hd : dist (holePhysicalAnnulusHomeomorph hs0 (r,(p.arg : AddCircle (2*Real.pi))))
      (holePhysicalAnnulusHomeomorph hs0 (t,(q.arg : AddCircle (2*Real.pi))))=dist p q := by
    rw [Subtype.dist_eq,holePhysicalAnnulusPoint_eq_encodeScaledPolar,holePhysicalAnnulusPoint_eq_encodeScaledPolar]
    simp only [hep,heq,ContinuousLinearEquiv.symm_apply_apply]
  have hh := holePoisson_all_closed_hessian_holder hR hs hα hα1 f hf r t p.arg q.arg
  rw [hep,heq,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hd] at hh
  let B := 3145728*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖*dist p q^(α : ℝ)
  have hh' : s^(α : ℝ)*(s^2*‖holePoissonClosedHessian R f (Complex.equivRealProdCLM p)-
      holePoissonClosedHessian R f (Complex.equivRealProdCLM q)‖)≤B/s :=
    hh.trans_eq (by dsimp only [B]; ring)
  have hm := (le_div_iff₀ hs0).mp hh'
  dsimp only [B] at hm
  calc
    _ = (s^(α : ℝ)*(s^2*‖holePoissonClosedHessian R f (Complex.equivRealProdCLM p)-
        holePoissonClosedHessian R f (Complex.equivRealProdCLM q)‖))*s := by ring
    _ ≤ _ := hm

theorem holePoisson_closed_hessian_global_holder {R b : ℝ} (hR : 0<R) (hb : R≤b)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0)
    (p q : ℂ) (hp : b≤‖p‖) (hq : b≤‖q‖) :
    b^(α : ℝ)*b^3*‖holePoissonClosedHessian R f (Complex.equivRealProdCLM p)-
      holePoissonClosedHessian R f (Complex.equivRealProdCLM q)‖≤
      6291456*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖*dist p q^(α : ℝ) := by
  have hb0 := hR.trans_le hb
  have hP : 0≤poissonC2HolderConstant α := (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  let B := 3145728*(1+Real.pi^(α : ℝ))*poissonC2HolderConstant α*R*‖f‖
  have hB : 0≤B := by dsimp only [B]; positivity
  have hbase : 3145728*poissonC2HolderConstant α*R*‖f‖≤B := by
    dsimp only [B]
    calc
      _ = 3145728*1*poissonC2HolderConstant α*R*‖f‖ := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (Real.rpow_nonneg Real.pi_pos.le (α : ℝ))
  have hpoint (z : ℂ) (hz : b≤‖z‖) :
      ‖holePoissonClosedHessian R f (Complex.equivRealProdCLM z)‖*b^3≤B := by
    have h := holePoisson_closed_hessian_exterior_bound hR hb hα hα1 f hf z hz
    have h' : ‖holePoissonClosedHessian R f (Complex.equivRealProdCLM z)‖≤
        (3145728*poissonC2HolderConstant α*R*‖f‖)/b^3 := h.trans_eq (by ring)
    exact ((le_div_iff₀ (pow_pos hb0 3)).mp h').trans hbase
  have ordered (x y : ℂ) (hx : b≤‖x‖) (hy : b≤‖y‖) (hxy : ‖x‖≤‖y‖) :
      b^(α : ℝ)*b^3*‖holePoissonClosedHessian R f (Complex.equivRealProdCLM x)-
        holePoissonClosedHessian R f (Complex.equivRealProdCLM y)‖≤2*B*dist x y^(α : ℝ) := by
    by_cases hnear : ‖y‖≤2*‖x‖
    · have hh := holePoisson_closed_hessian_annulus_holder hR (hb.trans hx) hα hα1 f hf x y
        le_rfl (by linarith [norm_nonneg x]) hxy hnear
      have hpow := Real.rpow_le_rpow hb0.le hx α.coe_nonneg
      have hcub : b^3≤‖x‖^3 := by gcongr
      have hm := mul_le_mul hpow hcub (pow_nonneg hb0.le 3) (Real.rpow_nonneg (norm_nonneg x) _)
      have hl := mul_le_mul_of_nonneg_right hm
        (norm_nonneg (holePoissonClosedHessian R f (Complex.equivRealProdCLM x)-holePoissonClosedHessian R f (Complex.equivRealProdCLM y)))
      have hpos := mul_nonneg hB (Real.rpow_nonneg (dist_nonneg : 0≤dist x y) (α : ℝ))
      exact (hl.trans hh).trans (by change B*dist x y^(α : ℝ)≤2*B*dist x y^(α : ℝ); nlinarith only [hpos])
    · have hdist : b≤dist x y := by
        have ht := norm_sub_norm_le y x
        rw [← dist_eq_norm,dist_comm y x] at ht
        linarith
      have hn := mul_le_mul_of_nonneg_right
        (norm_sub_le (holePoissonClosedHessian R f (Complex.equivRealProdCLM x))
          (holePoissonClosedHessian R f (Complex.equivRealProdCLM y))) (pow_nonneg hb0.le 3)
      have h3 : ‖holePoissonClosedHessian R f (Complex.equivRealProdCLM x)-
          holePoissonClosedHessian R f (Complex.equivRealProdCLM y)‖*b^3≤2*B := by
        have hsum : (‖holePoissonClosedHessian R f (Complex.equivRealProdCLM x)‖+
            ‖holePoissonClosedHessian R f (Complex.equivRealProdCLM y)‖)*b^3≤B+B := by
          simpa only [add_mul] using add_le_add (hpoint x hx) (hpoint y hy)
        exact hn.trans (hsum.trans_eq (by ring))
      have hm := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hb0.le (α : ℝ))
      have ht := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb0.le hdist α.coe_nonneg)
        (mul_nonneg (by norm_num : (0 : ℝ)≤2) hB)
      calc
        _ = b^(α : ℝ)*(‖holePoissonClosedHessian R f (Complex.equivRealProdCLM x)-
            holePoissonClosedHessian R f (Complex.equivRealProdCLM y)‖*b^3) := by ring
        _ ≤ b^(α : ℝ)*(2*B) := hm
        _ = (2*B)*b^(α : ℝ) := by ring
        _ ≤ _ := ht
  by_cases hpq : ‖p‖≤‖q‖
  · exact (ordered p q hp hq hpq).trans_eq (by dsimp only [B]; ring)
  · have h := ordered q p hq hp (le_of_not_ge hpq)
    rw [norm_sub_rev,dist_comm q p] at h
    exact h.trans_eq (by dsimp only [B]; ring)

end Steklov.Realization.Analytic
