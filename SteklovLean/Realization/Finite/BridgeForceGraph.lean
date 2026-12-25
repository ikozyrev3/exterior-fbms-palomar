module

public import SteklovLean.Realization.Finite.BridgeForceAngular
public import SteklovLean.Realization.Finite.BridgeForceTiltPhysical
public import SteklovLean.Realization.Finite.BridgeForceTransport

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 2500000

def sphericalTail (half : Bool) (a : ℝ) (x : ℂ) :=
  if half then a*‖x‖*articleBridgeHalfA x.arg else 0

theorem raw_signed_height (half : Bool) (a k s sign : ℝ) (hs : |sign| = 1)
    (B : ℝ → ℝ → ℝ) {x : ℂ} (hx : 0 < ‖x‖) :
    rawPoint half a k B (sign*s) x.arg 2 =
      B (a*Real.cosh s*Real.cos x.arg) (a*Real.cosh s*Real.sin x.arg) +
      sign*(a*s+sphericalTail half a x+angularError half a (sign*k) s x.arg ‖x‖) := by
  cases half
  · change articleFullBridgeMap _ _ _ _ _ = _
    rw [full_signed_height hs B hx]
    have hh := harmonic_angle hx
    rw [← Real.Angle.coe_nsmul,Real.Angle.cos_coe,two_nsmul,← two_mul] at hh
    have hcos : Real.cosh (sign*s) = Real.cosh s := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with h | h <;> simp [h]
    simp [hh,hcos,angularError,sphericalTail]
    left
    ring
  · simp only [rawPoint,ite_true,articleHalfBridgeRaw_coord2]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with h | h <;>
      simp [h,angularError,sphericalTail,articleBridgeSphereCorrection,
        Real.tanh_eq_sinh_div_cosh] <;> ring

def forceGraphSize (a k b c R : ℝ) (P : ForceParams × ℝ) :=
  a*R*‖P.1-passive P.1‖ + a^2/R*‖P.1-passive P.1‖ +
    a^2*(1+|k|) + a*‖(b,c)‖*‖P‖

theorem force_graph {χ : ℝ → ℝ} {α M : ℝ} (hM : 0 < M)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ J K δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ (a k b c R sign : ℝ), 0 < a → 0 < R →
      |sign| = 1 → a*(14+3*|k|/4) ≤ 1/4 → |b|+|c| ≤ 1/24 →
      a*(Real.cosh 1+1) ≤ R →
      let P := (ringForceParams a (sign*k) b c J R,a/R*(K-Real.log (a/R)))
      ‖P‖ ≤ δ →
      ∀ B : ℝ × ℝ → ℝ, MemScaledHolder (Metric.ball 0 (16*R)) 6 α (16*R) B →
      scaledHolderNorm (Metric.ball 0 (16*R)) 6 α (16*R) B ≤ M*(16*R)^2 →
      ∃ E : ℂ → ℝ, MemScaledHolder (matchingRing half R) 4 α R E ∧
        scaledHolderNorm (matchingRing half R) 4 α R E ≤ L*forceGraphSize a k b c R P ∧
        ∀ x ∈ matchingRing half R, ∃ σ : ℝ, 1 < sign*σ ∧
          forcedRadius half χ a k b c x.arg σ = ‖x‖ ∧
          (∀ t, 0 ≤ sign*t → forcedRadius half χ a k b c x.arg t = ‖x‖ → t = σ) ∧
          let X := rawPoint half a k (fun u v => B (u,v)) σ x.arg + forceVector χ a b c σ x.arg
          X 0 = x.re ∧ X 1 = x.im ∧
          X 2 = B (x.re,x.im) + sign*(a*Real.arcosh (‖x‖/a) + sphericalTail half a x +
            (b*x.re+c*x.im)) + E x := by
  obtain ⟨C,hC⟩ := force_W_tail hc he hs hm
  obtain ⟨e,A,he',hA,hf⟩ := force_transport hM he hC half ha ha1
  obtain ⟨d,D,hd,hD,hg⟩ := force_cat_shift he hC half ha ha1
  obtain ⟨v,V,hv,hV,hi⟩ := force_angular_shift he hC half ha ha1
  obtain ⟨K,t,T,ht,hT,hj⟩ := physical_tilt_error hc he hs hm hC half ha ha1
  let L := A+D+V+T
  refine ⟨4*Real.pi*C,K,min e (min d (min v t)),L,by positivity,by unfold L; positivity,?_⟩
  intro a k b c R sign hp hr hsign hk hb hR P hP B hB hN
  have h₁ : ‖P.1‖ ≤ ‖P‖ := by rw [Prod.norm_def P]; exact le_max_left _ _
  simp only [le_min_iff] at hP
  have hbc : ‖(b,c)‖ ≤ 1 := by
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    constructor <;> linarith [abs_nonneg b,abs_nonneg c]
  obtain ⟨f,mf,nf,xf⟩ := hf a k b c R sign hp hr hsign (h₁.trans hP.1) B hB hN
  obtain ⟨g,mg,ng,xg⟩ := hg a k b c R sign hp hr hsign (h₁.trans hP.2.1)
  obtain ⟨i,mi,ni,xi⟩ := hi a k b c R sign hp hr hsign (h₁.trans hP.2.2.1)
  obtain ⟨j,mj,nj,xj⟩ := hj a k b c R sign hp hr hsign hP.2.2.2 hbc
  have hu := matching_unique half hr
  have ms := (mg.add mi hu).const_smul hu sign
  have mf' := mf.add ms hu
  refine ⟨_,mf'.add mj hu,?_,?_⟩
  · have ns := add_estimate hu mf ms
    rw [scaledHolderNorm_smul _ hu (mg.add mi hu) sign,Real.norm_eq_abs,hsign,one_mul] at ns
    rw [abs_mul,hsign,one_mul] at ni
    apply (add_estimate hu mf' mj).trans
    apply (add_le_add (ns.trans (add_le_add nf ((add_estimate hu mg mi).trans
      (add_le_add ng ni)))) nj).trans
    change A*a*R*‖P.1-passive P.1‖ + (a^2/R*(D*‖P.1-passive P.1‖) +
      a^2*(1+|k|)*V) + a*(T*‖(b,c)‖*‖P‖) ≤ _
    unfold forceGraphSize
    have hA' : A ≤ L := by unfold L; linarith
    have hD' : D ≤ L := by unfold L; linarith
    have hV' : V ≤ L := by unfold L; linarith
    have hT' : T ≤ L := by unfold L; linarith
    calc
      _ ≤ L*a*R*‖P.1-passive P.1‖ + (a^2/R*(L*‖P.1-passive P.1‖) +
          a^2*(1+|k|)*L) + a*(L*‖(b,c)‖*‖P‖) := by gcongr
      _ = _ := by ring
  intro x hx
  have hxR : R ≤ ‖x‖ := by
    cases half
    · exact hx.1
    · exact hx.1.1
  have hx0 := hr.trans_le hxR
  have hφ : half = true → |x.arg| ≤ Real.pi/2 := by
    rintro rfl
    exact Complex.abs_arg_le_pi_div_two_iff.mpr hx.2
  obtain ⟨σ,hσ,hrad,_,huniq,hxy⟩ := forced_inverse hc he hs hn hm hp hk hb hφ (hR.trans hxR) hsign
  obtain ⟨s,hs',hsr,hsf⟩ := xf x hx
  obtain ⟨u,hu',hur,hug⟩ := xg x hx
  obtain ⟨w,hw',hwr,hwi⟩ := xi x hx
  obtain ⟨z,hz',hzr,hzj⟩ := xj x hx
  have hsq : sign*sign = 1 := by nlinarith [sq_abs sign]
  have heq (y : ℝ) (hy : 1 < y) (hy' : forcedRadius half χ a k b c x.arg (sign*y) = ‖x‖) :
      sign*y = σ := huniq _ (by rw [← mul_assoc,hsq,one_mul]; linarith) hy'
  have hst := heq s hs' hsr
  have hsame (y : ℝ) (hy : 1 < y) (hy' : forcedRadius half χ a k b c x.arg (sign*y) = ‖x‖) :
      y = s := mul_left_cancel₀ (show sign ≠ 0 by intro h; simp [h] at hsign)
        ((heq y hy hy').trans hst.symm)
  rw [hsame u hu' hur] at hug
  rw [hsame w hw' hwr] at hwi
  rw [hsame z hz' hzr] at hzj
  obtain ⟨h0,h1⟩ := hxy (fun u v => B (u,v))
  rw [Complex.cos_arg (norm_pos_iff.mp hx0),mul_div_cancel₀ _ hx0.ne'] at h0
  rw [Complex.sin_arg,mul_div_cancel₀ _ hx0.ne'] at h1
  refine ⟨σ,hσ,hrad,huniq,h0,h1,?_⟩
  rw [← hst,PiLp.add_apply,raw_signed_height _ _ _ _ _ hsign _ hx0]
  dsimp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [hsf,hwi,sub_eq_iff_eq_add.mp hug,sub_eq_iff_eq_add.mp hzj]
  ring


