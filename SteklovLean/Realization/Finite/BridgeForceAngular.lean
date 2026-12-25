module

public import SteklovLean.Realization.Finite.BridgeForceCat
public import SteklovLean.Realization.Finite.BridgeVerticalProfile

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1800000

def angularFactor (Y : ForceParams → ℝ) (z : ForceParams × ForceParams) : ℝ :=
  let q := z.1.1.1
  let y := Y z.1
  let T := Real.sqrt (y^2-q^2)
  z.2.1.2.1*(forceCorrection Y z.1-q/(T+y)) +
    z.2.1.2.2.1*q*T/y^2 + z.2.1.2.2.2*T^2/y^2

def angularProfile (half : Bool) (Y : ForceParams → ℝ) (z : (ForceParams × ForceParams) × ℂ) :=
  angularFactor Y (ringForceArgs half (z.1.1,z.2),ringForceArgs half (z.1.2,z.2))

theorem angular_bound {Y : ForceParams → ℝ} {ε α : ℝ} (half : Bool)
    (he : 0 < ε) (hu : ε ≤ 1/4) (ha : 0 < α) (ha1 : α < 1)
    (hY : ∀ p : ForceParams, ‖p‖ < ε → ContDiffAt ℝ 6 Y p ∧ 1/2 < Y p) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p : ForceParams, ‖p‖ ≤ δ →
      ∀ v : ForceParams, ‖v‖ ≤ 1 →
      let f := fun x => angularProfile half Y ((p,v),x)
      MemScaledHolder (matchingRing half 1) 4 α 1 f ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 f ≤ C := by
  obtain ⟨δ,hd,h⟩ := ring_args_small half he
  let K := Metric.closedBall (0:ForceParams) δ ×ˢ Metric.closedBall (0:ForceParams) 1
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hf (p) (hp : p ∈ K) (x) (hx : x ∈ matchingRing half 1) :
      ContDiffAt ℝ 5 (angularProfile half Y) (p,x) := by
    let w := ringForceArgs half (p.1,x)
    let v := ringForceArgs half (p.2,x)
    have hw : ‖w‖ < ε := h p.1 hp.1 x hx
    obtain ⟨hy,hy'⟩ := hY w hw
    have hq : |w.1.1| < ε := by
      simp only [Prod.norm_def,max_lt_iff,Real.norm_eq_abs] at hw
      exact hw.1.1
    have hs : 0 < (Y w)^2-w.1.1^2 := by nlinarith [sq_abs w.1.1,abs_nonneg w.1.1]
    have hl : 0 < Y w+Real.sqrt ((Y w)^2-w.1.1^2) := by linarith [Real.sqrt_nonneg ((Y w)^2-w.1.1^2)]
    have ht : 0 < Real.sqrt ((Y w)^2-w.1.1^2)+Y w := by linarith
    have hy0 : Y w ≠ 0 := by linarith
    have hcy : ContDiffAt ℝ 6 (forceCorrection Y) w := by
      unfold forceCorrection
      dsimp only
      fun_prop (disch := first | exact hs.ne' | exact hl.ne' | exact hy0 | exact pow_ne_zero _ hy0)
    have hcf : ContDiffAt ℝ 6 (angularFactor Y) (w,v) := by
      unfold angularFactor
      dsimp only
      fun_prop (disch := first | exact hs.ne' | exact ht.ne' | exact pow_ne_zero _ hy0)
    have h1 := (ring_args_smooth p.1 hx).of_le (by simp : (5 : WithTop ℕ∞) ≤ ∞)
    have h2 := (ring_args_smooth p.2 hx).of_le (by simp : (5 : WithTop ℕ∞) ≤ ∞)
    exact (hcf.of_le (by norm_num)).comp (p,x)
      ((h1.comp (p,x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).prodMk
        (h2.comp (p,x) (contDiffAt_fst.snd.prodMk contDiffAt_snd)))
  obtain ⟨C,hC,hb⟩ := matching_ring_norm half hk _ ha ha1 hf
  exact ⟨δ,C,hd,hC,fun p hp v hv => hb (p,v) ⟨by simpa using hp,by simpa using hv⟩⟩

def angularError (half : Bool) (a k s φ r : ℝ) :=
  let A := if half then articleBridgeHalfA φ else 0
  let E := if half then articleBridgeHalfE φ else 0
  a^2*(A*Real.cosh s + E/Real.cosh s + (k/4*Real.cos (2*φ))*Real.tanh s)*Real.tanh s - a*r*A

def angularDir (k : ℝ) : ForceParams :=
  ((0,1/(1+|k|),k/(1+|k|)/4,0),0,0)

theorem angular_dir_norm (k : ℝ) : ‖angularDir k‖ ≤ 1 := by
  have h : 0 < 1+|k| := by positivity
  simp only [angularDir,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_div,abs_one,
    abs_of_pos h,abs_zero,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have h1 : |k|/(1+|k|) ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  have h2 : 1/(1+|k|) ≤ 1 := (div_le_iff₀ h).mpr (by linarith [abs_nonneg k])
  constructor <;> repeat' first | constructor | linarith

theorem angular_identity {Y : ForceParams → ℝ} {a r k : ℝ} (half : Bool) (p : ForceParams)
    (x : ℂ) (hx : 0 < ‖x‖) (ha : 0 < a) (hr : 0 < r)
    (hq : (ringForceArgs half (p,x)).1.1 = a/r)
    (hy : a/r < Y (ringForceArgs half (p,x)))
    (hf : forceRadial (ringForceArgs half (p,x),Y (ringForceArgs half (p,x))) = 1) :
    angularError half a k (Real.arcosh (Y (ringForceArgs half (p,x))*r/a)) x.arg r =
      a^2*(1+|k|)*angularProfile half Y ((p,angularDir k),x) := by
  let w := ringForceArgs half (p,x)
  let y := Y w
  let q := a/r
  let T := Real.sqrt (y^2-q^2)
  have hq0 : 0 < q := div_pos ha hr
  have hl : q < y := hy
  have typ := hq0.trans hl
  have harg : 1 < y*r/a := (lt_div_iff₀ ha).mpr (by
    rw [one_mul]; exact (div_lt_iff₀ hr).mp hl)
  let s := Real.arcosh (y*r/a)
  have hT : T^2 = y^2-q^2 := Real.sq_sqrt (by nlinarith)
  have htan : Real.tanh s = T/y := by
    unfold s
    rw [Real.tanh_arcosh harg.le,
      show (y*r/a)^2-1 = (r/a)^2 * (y^2-q^2) by unfold q; field_simp,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    unfold T
    field_simp
  have hP : y-1 = q*forceCorrection Y w := by
    rw [force_correction_eq (Y := Y) (p := w) hf]
    exact congrArg (· * forceCorrection Y w) hq
  let A := if half then articleBridgeHalfA x.arg else 0
  let E := if half then articleBridgeHalfE x.arg else 0
  have hdir : (ringForceArgs half (angularDir k,x)).1.2 =
      (A/(1+|k|),E/(1+|k|),k/(1+|k|)/4*Real.cos (2*x.arg)) := by
    have hh := harmonic_angle hx
    rw [← Real.Angle.coe_nsmul,Real.Angle.cos_coe,two_nsmul,← two_mul] at hh
    cases half <;> simp [ringForceArgs,angularDir,A,E,hh]
    constructor <;> ring
  change angularError half a k s x.arg r = _
  unfold angularError angularProfile angularFactor
  dsimp only
  rw [htan,show Real.cosh s = y*r/a from Real.cosh_arcosh harg.le,
    vertical_identity ha hr typ (show 0 ≤ T from Real.sqrt_nonneg _) rfl hT hP,hdir,hq]
  change a^2*(A*(forceCorrection Y w-q/(T+y))+E*q*T/y^2+
    k/4*Real.cos (2*x.arg)*T^2/y^2) =
    a^2*(1+|k|)*(A/(1+|k|)*(forceCorrection Y w-q/(T+y))+
    E/(1+|k|)*q*T/y^2+k/(1+|k|)/4*Real.cos (2*x.arg)*T^2/y^2)
  have hp : 0 < 1+|k| := by positivity
  have hty : 0 < T+y := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) typ
  field_simp


theorem force_angular_shift {χ : ℝ → ℝ} {C α : ℝ}
    (he : ∀ x, χ (-x) = χ x)
    (hC : ∀ s : ℝ, 1 ≤ s →
      forceW χ s = (Real.sinh s + s / Real.cosh s)/(4*Real.pi) + C / Real.cosh s)
    (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ (a k b c R sign : ℝ), 0 < a → 0 < R →
      |sign| = 1 →
      let p := ringForceParams a (sign*k) b c (4*Real.pi*C) R
      ‖p‖ ≤ δ → ∃ E : ℂ → ℝ,
        MemScaledHolder (matchingRing half R) 4 α R E ∧
        scaledHolderNorm (matchingRing half R) 4 α R E ≤ a^2*(1+|sign*k|)*L ∧
        ∀ x ∈ matchingRing half R, ∃ s : ℝ, 1 < s ∧
          forcedRadius half χ a k b c x.arg (sign*s) = ‖x‖ ∧
          angularError half a (sign*k) s x.arg ‖x‖ = E x := by
  obtain ⟨Y,ε,hε,hu,hY⟩ := force_inverse_order 6
  obtain ⟨d,hd,h⟩ := ring_args_small half hε
  obtain ⟨δ,L,hδ,hL,hl⟩ := angular_bound (Y := Y) half hε hu ha ha1
    (fun p hp => ⟨(hY p hp).1,(hY p hp).2.1⟩)
  have hc := Real.cosh_pos 1
  refine ⟨min d (min δ (1/(2*Real.cosh 1))),L,by positivity,hL,?_⟩
  intro a k b c R sign hp hr hs p hm
  obtain ⟨hd',hδ',hq⟩ := (show ‖p‖ ≤ d ∧ ‖p‖ ≤ δ ∧ ‖p‖ ≤ 1/(2*Real.cosh 1) by
    simpa only [le_min_iff] using hm)
  let f := fun x => angularProfile half Y ((p,angularDir (sign*k)),x)
  let m := a^2*(1+|sign*k|)
  have hm0 : 0 < m := by unfold m; positivity
  let E := fun x : ℂ => m * f (R⁻¹ • x)
  obtain ⟨hf,hn⟩ := hl p hδ' _ (angular_dir_norm (sign*k))
  have hS := matching_unique half hr
  have ht := matching_unique half one_pos
  have hdil : (fun x : ℂ => E (R • x)) = m • f := by
    funext x
    change m * f (R⁻¹ • R • x) = m * f x
    rw [inv_smul_smul₀ hr.ne']
  have hm' := memScaledHolder_dilation_iff _ hS E hr 4 α
  rw [matching_dilate half hr,hdil] at hm'
  have hmem := hm'.mp (hf.const_smul ht m)
  refine ⟨E,hmem,?_,?_⟩
  · have hb := scaledHolderNorm_dilation _ hS E hr 4 α hmem
    rw [matching_dilate half hr,hdil,scaledHolderNorm_smul _ ht hf m,
      Real.norm_eq_abs,abs_of_pos hm0] at hb
    rw [← hb]
    exact mul_le_mul_of_nonneg_left hn hm0.le
  intro x hx
  let z := R⁻¹ • x
  have hz : R • z = x := smul_inv_smul₀ hr.ne' _
  have hz' : z ∈ matchingRing half 1 := by
    rw [← matching_dilate half hr,mem_preimage,hz]
    exact hx
  have hxR : R ≤ ‖x‖ := by
    rw [← hz,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact le_mul_of_one_le_right hr.le (matching_norm hz').1
  have hx0 := hr.trans_le hxR
  have hq' : a/‖x‖ ≤ 1/(2*Real.cosh 1) := by
    apply (div_le_div_of_nonneg_left hp.le hr hxR).trans
    apply le_trans _ hq
    simp only [p,ringForceParams,Prod.norm_def,Real.norm_eq_abs]
    exact (le_abs_self _).trans ((le_max_left _ _).trans (le_max_left _ _))
  let w := ringForceArgs half (p,z)
  have hw : w = forceInputs half a (sign*k) b c (4*Real.pi*C) (a/‖x‖) x.arg := by
    unfold w p
    rw [ring_args_eq _ _ _ _ _ _ _ hp hr hz',hz]
  obtain ⟨_,hy,hy',_⟩ := hY w (h p (by simpa using hd') z hz')
  obtain ⟨hlt,_,hs'⟩ := force_tail_parameter hp hx0 rfl hq' hy
  refine ⟨_,hs',?_,?_⟩
  · rw [forced_reflect he _ _ _ _ _ _ _ _ hs,force_restore hC _ _ _ _ hp hx0 hlt hs'.le,
      ← hw,hy',mul_one]
  · have hang : z.arg = x.arg := by
      unfold z
      rw [Complex.real_smul,Complex.arg_real_mul _ (inv_pos.mpr hr)]
    rw [← hang]
    exact angular_identity (Y := Y) half p z (one_pos.trans_le (matching_norm hz').1)
      hp hx0 (by change w.1.1 = _; rw [hw]; rfl) hlt hy'


