module

public import SteklovLean.Realization.Finite.AnnulusGraphJacobiHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 1600000

/-- Inputs p,q are scaled by r and U,V,Z by r². The cubic term has its
own scalar coefficient so no inverse power of the scale enters the numerator. -/
def scaledPieces (L k h v p q r a b e : ℝ) (T A X R N U V Z : E) : ℝ :=
  let w := v*k
  let W := (L^2*(1-(a*w)^2)) • N -
    (b*p*(1-a*w)) • T - (b*q*(1+a*w)) • A
  let J := -(r*a*L^2*w^2) • N - (p*(1-a*w)) • T - (q*(1+a*w)) • A
  let B := L^2 • (((2*p-4*r*v*h)*k) • T - (2*q*k) • A)
  let C := quadratic L w p q X U V R
  let D := cubic L (r*w) p q U V Z
  (inner ℝ J B + inner ℝ W (C + e • D)) / ‖W‖^3

theorem scaled_pieces_eq (c t θ v p q r a : ℝ) (hr : 0 < r) (R U V Z : E) :
    let L := annulusRadius c t
    let k := curvature c t
    let w := v*k
    let T := annulusTimeVector c t θ
    let A := annulusAngleVector c t θ
    let X := radial c t θ
    let N := annulusNormal t θ
    let W := areaNormal c t θ (a*w) (a*p) (a*q)
    let J := normalIncrement c t θ w p q a
    let B := L^2 • (((2*p-4*v*Real.tanh t)*k) • T - (2*q*k) • A)
    let C := quadratic L w p q X U V R
    let D := cubic L w p q U V Z
    r^2 * (a^2 * (inner ℝ J B + inner ℝ W (C + a • D)) / ‖W‖^3) =
      a^2 * scaledPieces L k (Real.tanh t) v (r*p) (r*q) r a (a/r) (a/r^2)
        T A X R N (r^2 • U) (r^2 • V) (r^2 • Z) := by
  intro L k w T A X N W J B C D
  have hj : -(r*a*L^2*w^2) • N - (r*p*(1-a*w)) • T - (r*q*(1+a*w)) • A = r • J := by
    unfold J normalIncrement L N T A
    module
  have hb : L^2 • (((2*(r*p)-4*r*v*Real.tanh t)*k) • T - (2*(r*q)*k) • A) = r • B := by
    unfold B
    module
  have hc : quadratic L w (r*p) (r*q) X (r^2 • U) (r^2 • V) R = r^2 • C := by
    unfold C quadratic
    module
  have hd : cubic L (r*w) (r*p) (r*q) (r^2 • U) (r^2 • V) (r^2 • Z) = r^4 • D := by
    unfold D cubic
    module
  have he : (a/r^2) • (r^4 • D) = r^2 • (a • D) := by
    rw [smul_smul,smul_smul,show a/r^2*r^4 = r^2*a by field_simp]
  have hw : (L^2*(1-(a*w)^2)) • N - (a/r*(r*p)*(1-a*w)) • T -
      (a/r*(r*q)*(1+a*w)) • A = W := by
    rw [show a/r*(r*p) = a*p by field_simp,show a/r*(r*q) = a*q by field_simp]
    rfl
  unfold scaledPieces
  dsimp only
  rw [hw,hj,hb,hc,hd,he,← smul_add,real_inner_smul_left,real_inner_smul_right _ _ r,
    real_inner_smul_right _ _ (r^2)]
  ring

def scaledFormula (c r a : ℝ) (u : Plane → ℝ) (x : Plane) : ℝ :=
  let Y := variationJet u x
  scaledPieces (annulusRadius c x.1) (curvature c x.1) (Real.tanh x.1) (u x)
    (r*fderiv ℝ u x (1,0)) (r*fderiv ℝ u x (0,1)) r a (a/r) (a/r^2)
    (annulusTimeVector c x.1 x.2) (annulusAngleVector c x.1 x.2) (radial c x.1 x.2)
    (deriv (fun s => annulusAngleVector c s x.2) x.1) (annulusNormal x.1 x.2)
    (r^2 • Y.2.2.2.1) (r^2 • Y.2.2.2.2.1) (r^2 • Y.2.2.2.2.2)

theorem scaled_formula_general {c t θ a r : ℝ} {u : Plane → ℝ} (hc : 0 < c) (hc1 : c < 1)
    (h : ContDiffAt ℝ 2 u (t,θ)) (hl : 1/2 ≤ annulusRadius c t)
    (he : deriv (deriv (fun s => u (s,θ))) t + deriv (deriv (fun y => u (t,y))) θ +
      2*u (t,θ)*(Real.cosh t)⁻¹ ^ 2 = 0) (hr : 0 < r) (hs : |a*u (t,θ)| ≤ 1/4) :
    r^2 * euclideanTrace c (a • u) (t,θ) = a^2 * scaledFormula c r a u (t,θ) := by
  have ht (x : ℝ) := (hasDerivAt_id' x).prodMk (hasDerivAt_const x θ)
  have ha (x y : ℝ) := (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have nt : ‖((1,0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have na : ‖((0,1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have hn := (h.eventually (by simp)).mono (fun _ h' => h'.differentiableAt (by simp))
  have ht' := (ht t).continuousAt.eventually hn
  have ha' := (ha t θ).continuousAt.eventually hn
  obtain ⟨hp,hp'⟩ := direction (h.differentiableAt (by simp)) (ht t) rfl nt
  obtain ⟨hq,hq'⟩ := direction (h.differentiableAt (by simp)) (ha t θ) rfl na
  obtain ⟨htt,htt'⟩ := second_direction h (ht t) rfl nt nt
    (b := deriv fun x => u (x,θ)) (ht'.mono fun x h' => (direction h' (ht x) rfl nt).1.deriv)
  obtain ⟨haa,haa'⟩ := second_direction h (ha t θ) rfl na na
    (b := deriv fun y => u (t,y)) (ha'.mono fun y h' => (direction h' (ha t y) rfl na).1.deriv)
  obtain ⟨hm,hm'⟩ := second_direction h (ht t) rfl nt na
    (b := fun x => deriv (fun y => u (x,y)) θ)
    (ht'.mono fun x h' => (direction h' (ha x θ) rfl na).1.deriv)
  have h₁ := ht'.mono fun x h' => (direction h' (ht x) rfl nt).1.differentiableAt
  have h₂ := ha'.mono fun y h' => (direction h' (ha t y) rfl na).1.differentiableAt
  have h₃ := ht'.mono fun x h' => (direction h' (ha x θ) rfl na).1.differentiableAt
  let f := fun x y => u (x,y)
  obtain ⟨U,V,R,Z,hu,hv,hz,hform⟩ := jacobi_remainder (f := f)
    hc hc1 hp hq h₁ h₂ h₃ hm htt haa he
  have hR : deriv (fun x => annulusAngleVector c x θ) t = R := by
    have h0 := hz 0
    have he : (fun x => deriv (graph c (fun u v => 0*f u v) x) θ) =
        fun x => annulusAngleVector c x θ := by
      funext x
      change deriv (fun y => graph c (fun u v => 0*f u v) x y) θ = _
      simp only [graph,zero_mul,zero_smul,add_zero]
      exact (annulus_angle_derivative c x θ).deriv
    rwa [he,zero_smul,add_zero] at h0
  have h1 : graph c (fun u v => 1*f u v) = graph c f := by simp
  have hu' := hu 1
  have hv' := hv 1
  have hz' := hz 1
  rw [h1,one_smul] at hu' hv' hz'
  have hb := linear_tangent (f := f) hc hc1 hp hq h₁ h₂ htt haa he hu' hv'
  have hd : ContDiffAt ℝ 2 (normalPhase c) (t,θ) :=
    (global_phase_smooth c (t,θ)).of_le (by simp)
  have hjet := affine_jet hd.fst (h.smul hd.snd) (annulusNormal t θ) 1
  rw [one_smul,one_smul] at hjet
  change jet _ (fun x : Plane => graph c f x.1 x.2) t θ 1 =
    baseJet c (t,θ) + variationJet u (t,θ) at hjet
  have h0 : deriv (deriv (fun s => annulusPosition c s θ)) t = radial c t θ := by
    rw [show deriv (fun s => annulusPosition c s θ) = fun s => annulusTimeVector c s θ
      from funext fun s => (annulus_time_derivative c s θ).deriv]
    exact (time_second c t θ).deriv
  have h1' : deriv (deriv (annulusPosition c t)) θ = -radial c t θ := by
    rw [show deriv (annulusPosition c t) = annulusAngleVector c t
      from funext fun y => (annulus_angle_derivative c t y).deriv]
    exact (angle_second c t θ).deriv
  have hmix : (fun s => deriv (annulusPosition c s) θ) = fun s => annulusAngleVector c s θ :=
    funext fun s => (annulus_angle_derivative c s θ).deriv
  have hcomp := congrArg (fun y : SurfaceJet => y.2.2.2) hjet
  simp only [baseJet,jet,surfaceJet,Prod.snd_add,one_smul,hu',hv',hz',h0,h1',
    hmix,hR] at hcomp
  have hu0 : U = (variationJet u (t,θ)).2.2.2.1 := add_left_cancel (congrArg Prod.fst hcomp)
  have hv0 : V = (variationJet u (t,θ)).2.2.2.2.1 :=
    add_left_cancel (congrArg (fun y => y.2.1) hcomp)
  have hz0 : Z = (variationJet u (t,θ)).2.2.2.2.2 :=
    add_left_cancel (congrArg (fun y => y.2.2) hcomp)
  unfold euclideanTrace scaledFormula
  dsimp only at hb hform ⊢
  rw [(affine_trace hc hc1 hl h hs).2,hform a,hb,hR,← hu0,← hv0,← hz0]
  exact scaled_pieces_eq _ _ _ _ _ _ _ _ hr _ _ _ _

theorem scaled_formula {c t θ a r : ℝ} {u : Plane → ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hj : JacobiAt c u (t,θ)) (hr : 0 < r) (hs : |a*u (t,θ)| ≤ 1/4) :
    r^2 * euclideanTrace c (a • u) (t,θ) = a^2 * scaledFormula c r a u (t,θ) := by
  exact scaled_formula_general hc hc1 hj.1 hj.2.1 hj.2.2.2 hr hs


