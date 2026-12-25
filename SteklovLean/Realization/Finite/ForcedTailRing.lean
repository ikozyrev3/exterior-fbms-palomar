module

public import SteklovLean.Realization.Finite.NearTailCurvature

@[expose] public section

/-!
# The forced tails on the matching ring

The tail of a bridge with its force profile is a smooth graph over the matching ring of radius `√t`,
at scaled distance `C t²` from the exact forced tail.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
set_option maxHeartbeats 1000000

section Smooth
variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ)

include hc in
theorem force_smooth_at (a b c s : ℝ) {x : ℂ} (h : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => forceHeight χ a b c p.2 p.1.arg) (x,s) := by
  have hn : ∀ᶠ p : ℂ × ℝ in 𝓝 (x,s), p.1 ≠ 0 := continuousAt_fst.eventually_ne h
  have re : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.1.re) (x,s) :=
    Complex.reCLM.contDiff.contDiffAt.comp (x,s) contDiffAt_fst
  have im : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.1.im) (x,s) :=
    Complex.imCLM.contDiff.contDiffAt.comp (x,s) contDiffAt_fst
  have nm : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖p.1‖) (x,s) := contDiffAt_fst.norm ℝ h
  have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have w : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => forceW χ p.2) (x,s) :=
    (force_W_smooth hc).contDiffAt.comp (x,s) contDiffAt_snd
  have := w.mul ((contDiffAt_const (c := 4*Real.pi*a)).mul
    (((contDiffAt_const (c := b)).mul (re.div nm n0)).add
      ((contDiffAt_const (c := c)).mul (im.div nm n0))))
  refine this.congr_of_eventuallyEq (hn.mono fun p hp => ?_)
  simp only [forceHeight,forceAngle,Complex.cos_arg hp,Complex.sin_arg]
  rfl

variable (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
  (hm : 0 < forceMass χ)

include hc he hs hn hm in
/-- The derivative of the forced radius does not vanish on either tail. -/
theorem forced_deriv_ne {half : Bool} {a k b c σ φ sign : ℝ} (ha : 0 < a)
    (hk : a*(14+3*|k|/4) ≤ 1/4) (hb : |b|+|c| ≤ 1/24) (hφ : half = true → |φ| ≤ Real.pi/2)
    (hsg : |sign| = 1) (hσ : 1 < sign*σ) :
    deriv (forcedRadius half χ a k b c φ) σ ≠ 0 := by
  have dd : sign*sign = 1 := by nlinarith [sq_abs sign]
  have hk' : a*(14+3*|sign*k|/4) ≤ 1/4 := by rwa [abs_mul,hsg,one_mul]
  have e : forcedRadius half χ a k b c φ =
      fun t => forcedRadius half χ a (sign*k) b c φ (sign*t) := by
    funext t
    have := forced_reflect he half a k b c φ (sign*t) sign hsg
    rwa [← mul_assoc,dd,one_mul] at this
  have lo := forced_deriv_lower (half := half) (φ := φ) hc he hs hn hm ha hk' hb hφ hσ.le
  have hp := Real.sinh_pos_iff.mpr (show 0 < sign*σ by linarith)
  have pos : 0 < deriv (forcedRadius half χ a (sign*k) b c φ) (sign*σ) :=
    lt_of_lt_of_le (by positivity) lo
  rw [e,deriv_comp_mul_left,smul_eq_mul]
  refine mul_ne_zero (fun h => ?_) pos.ne'
  rw [h] at dd; norm_num at dd

include hc he hs hn hm in
/-- A function which is the height of the forced tail over an open set is smooth there. -/
theorem forced_tail_smooth (half : Bool) {a k b c sign : ℝ} (ha : 0 < a)
    (hk : a*(14+3*|k|/4) ≤ 1/4) (hb : |b|+|c| ≤ 1/24) (hsg : |sign| = 1)
    {B : ℝ × ℝ → ℝ} {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hg : ∀ x ∈ U, good half x)
    (h : ∀ x ∈ U, ∃ σ : ℝ, 1 < sign*σ ∧ forcedRadius half χ a k b c x.arg σ = ‖x‖ ∧
      (∀ t, 0 ≤ sign*t → forcedRadius half χ a k b c x.arg t = ‖x‖ → t = σ) ∧
      ContDiffAt ℝ ∞ B (a*Real.cosh σ*Real.cos x.arg,a*Real.cosh σ*Real.sin x.arg) ∧
      f x = (rawPoint half a k (fun u v => B (u,v)) σ x.arg+forceVector χ a b c σ x.arg) 2) :
    ContDiffOn ℝ ∞ f U := by
  intro x hx
  obtain ⟨σ,h₁,h₂,_,h₄,h₅⟩ := h x hx
  have hφ : half = true → |x.arg| ≤ Real.pi/2 := fun e =>
    Complex.abs_arg_le_pi_div_two_iff.mpr ((hg x hx).2 e).le
  have ch : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => Real.cosh p.2) (x,σ) :=
    Real.contDiff_cosh.contDiffAt.comp (x,σ) contDiffAt_snd
  have sh : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => Real.sinh p.2) (x,σ) :=
    Real.contDiff_sinh.contDiffAt.comp (x,σ) contDiffAt_snd
  have c0 := (Real.cosh_pos σ).ne'
  have fh := force_smooth_at hc a b c σ (hg x hx).1
  let G : ℂ × ℝ → ℝ := fun p => forcedRadius half χ a k b c p.1.arg p.2-‖p.1‖
  have hG : ContDiffAt ℝ ∞ G (x,σ) :=
    ((radius_smooth half a k σ (hg x hx)).sub (fh.div ch c0)).sub
      (contDiffAt_fst.norm ℝ (hg x hx).1)
  have dr : DifferentiableAt ℝ (forcedRadius half χ a k b c x.arg) σ :=
    ((forced_radius_smooth hc half a k b c).comp
      (contDiff_id.prodMk (contDiff_const (c := x.arg)))).differentiable (by simp) σ
  obtain ⟨g,cg,g0,eg⟩ := implicit_scalar hG (dr.hasDerivAt.sub_const ‖x‖)
    (forced_deriv_ne hc he hs hn hm ha hk hb hφ hsg h₁)
  have G0 : G (x,σ) = 0 := by simp [G,h₂]
  have pos : ∀ᶠ y in 𝓝 x, 0 ≤ sign*g y := by
    have : ContinuousAt (fun y => sign*g y) x := continuousAt_const.mul cg.continuousAt
    exact (this.eventually_const_lt (by rw [g0]; linarith : (0:ℝ) < sign*g x)).mono fun _ h => h.le
  let H : ℂ × ℝ → ℝ := fun p => rawPoint half a k (fun u v => B (u,v)) p.2 p.1.arg 2+
    forceHeight χ a b c p.2 p.1.arg*(Real.sinh p.2/Real.cosh p.2)
  have eH (y : ℂ) (s : ℝ) : (rawPoint half a k (fun u v => B (u,v)) s y.arg+
      forceVector χ a b c s y.arg) 2 = H (y,s) := by
    simp [H,forceVector,Real.tanh_eq_sinh_div_cosh]
  have ef : f =ᶠ[𝓝 x] fun y => H (y,g y) := by
    filter_upwards [pos,eg,hU.mem_nhds hx] with y p e hy
    obtain ⟨τ,_,_,u,_,r⟩ := h y hy
    rw [G0] at e
    rw [u (g y) p (by simp only [G] at e; linarith),← eH]
    exact r
  have cH : ContDiffAt ℝ ∞ H (x,σ) :=
    (height_smooth half a k σ (hg x hx) h₄).add (fh.mul (sh.div ch c0))
  rw [← g0] at cH
  exact ((cH.comp x (contDiffAt_id.prodMk cg)).congr_of_eventuallyEq ef).contDiffWithinAt
end Smooth

/-- The size of the graph error in terms of the waist alone. -/
theorem force_size_waist {a k b c U R : ℝ} {P : ForceParams × ℝ} (ha : 0 < a) (hR : 0 < R)
    (hr : R ≤ 1) (hq : a/R ≤ 1) (hk : |k| ≤ U) (hb : |b|+|c| ≤ U*a) (hp : ‖P‖ ≤ 1)
    (hd : ‖P.1-passive P.1‖ ≤ U*a) : forceGraphSize a k b c R P ≤ (1+4*U)*a^2 := by
  have hu := (abs_nonneg _).trans hk
  have hbc : ‖(b,c)‖ ≤ U*a := by
    simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    constructor <;> linarith [abs_nonneg b,abs_nonneg c]
  have hq' : a^2/R ≤ a := by
    rw [sq,mul_div_assoc]
    exact mul_le_of_le_one_right ha.le hq
  have h1 := mul_le_mul (mul_le_of_le_one_right ha.le hr) hd (norm_nonneg _) ha.le
  have h2 := mul_le_mul hq' hd (norm_nonneg _) ha.le
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_right hk 1) (sq_nonneg a)
  have h4 := (mul_le_of_le_one_right (by positivity : 0 ≤ a*‖(b,c)‖) hp).trans
    (mul_le_mul_of_nonneg_left hbc ha.le)
  unfold forceGraphSize
  exact (add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans (le_of_eq (by ring))

/-- **The forced tails on the ring of radius `R`**, `a ≤ ε R`. For gradients `|β| ≤ U a` and middle
graphs of quadratic size, each tail of the forced bridge is over `R ≤ |x| ≤ 4R` the graph of a function
`f = B ± (𝔥₀+𝔥₁+β·x) + E` with `‖E‖_{4,α;R} ≤ C a²`, smooth in the interior. -/
theorem forced_tail_at {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α M U : ℝ}
    (hM : 0 < M) (hU : 1 ≤ U) (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ R a k b c sign : ℝ, 0 < R → R ≤ 1 → 0 < a → a ≤ ε*R → |k| ≤ U →
      |b|+|c| ≤ U*a → |sign| = 1 → ∀ B : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ B (Metric.ball 0 (16*R)) →
      MemScaledHolder (Metric.ball 0 (16*R)) 6 α (16*R) B →
      scaledHolderNorm (Metric.ball 0 (16*R)) 6 α (16*R) B ≤ M*(16*R)^2 →
      ∃ E : ℂ → ℝ, MemScaledHolder (matchingRing half R) 4 α R E ∧
        scaledHolderNorm (matchingRing half R) 4 α R E ≤ C*a^2 ∧
        ContDiffOn ℝ ∞ (fun x => forcedTail half a b c sign B x+E x) (ringP half R) ∧
        ∀ x ∈ matchingRing half R, ∃ σ : ℝ, 1 < sign*σ ∧
          forcedRadius half χ a k b c x.arg σ = ‖x‖ ∧
          (∀ s, 0 ≤ sign*s → forcedRadius half χ a k b c x.arg s = ‖x‖ → s = σ) ∧
          let X := rawPoint half a k (fun u v => B (u,v)) σ x.arg+forceVector χ a b c σ x.arg
          X 0 = x.re ∧ X 1 = x.im ∧ X 2 = forcedTail half a b c sign B x+E x := by
  obtain ⟨J,K,δ,L,hδ,hL,graph⟩ := force_graph hM hc he hs hn hm half ha ha1
  obtain ⟨ε₀,hε₀,small⟩ := force_parameters_small J K hδ hU
  have U0 : 0 < U := by linarith
  refine ⟨min ε₀ 1,L*(1+4*U),by positivity,by positivity,?_⟩
  intro R a k b c sign hR R1 hp haR hk hbc hsg B hBs mB nB
  have qε : a/R ≤ min ε₀ 1 := (div_le_iff₀ hR).mpr haR
  have aε : a ≤ min ε₀ 1 := haR.trans (mul_le_of_le_one_right (by positivity) R1)
  obtain ⟨p₁,p₂,p₃,p₄,p₅,p₆⟩ := small a k b c R sign hp hR hsg (aε.trans (min_le_left _ _))
    (qε.trans (min_le_left _ _)) hk hbc
  obtain ⟨E,mE,nE,g⟩ := graph a k b c R sign hp hR hsg p₁ p₂ p₃ p₄ B mB nB
  have sz := force_size_waist hp hR R1 (qε.trans (min_le_right _ _)) hk hbc p₅ p₆
  have nE' : scaledHolderNorm (matchingRing half R) 4 α R E ≤ L*(1+4*U)*a^2 := by
    refine nE.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left sz hL.le
  refine ⟨E,mE,nE',?_,g⟩
  refine forced_tail_smooth hc he hs hn hm half hp p₁ p₂ hsg (B := B) (k := k) (b := b) (c := c)
    (ringP_open half hR) (fun x hx => ⟨norm_pos_iff.mp (hR.trans hx.1),hx.2.2⟩) fun x hx => ?_
  have hx' : x ∈ matchingRing half R := by
    have e : (∀ h : half = true, 0 ≤ x.re) := fun h => (hx.2.2 h).le
    have h₁ := hx.1.le
    have h₂ := hx.2.1.le
    cases half
    · exact ⟨h₁,h₂⟩
    · exact ⟨⟨h₁,h₂⟩,e rfl⟩
  obtain ⟨σ,s₁,s₂,s₃,_,_,s₄⟩ := g x hx'
  refine ⟨σ,s₁,s₂,s₃,hBs.contDiffAt (Metric.isOpen_ball.mem_nhds ?_),s₄.symm⟩
  have hφ : half = true → |x.arg| ≤ Real.pi/2 := fun e =>
    Complex.abs_arg_le_pi_div_two_iff.mpr (hx.2.2 e).le
  obtain ⟨τ,u₁,u₂,u₃,_,_⟩ := forced_inverse (half := half) (k := k) hc he hs hn hm hp p₁ p₂ hφ
    (p₃.trans hx.1.le) hsg
  have eτ : τ = σ := s₃ τ (by linarith) u₂
  rw [eτ] at u₃
  have aR : a ≤ R := by
    have := (div_le_iff₀ hR).mp (qε.trans (min_le_right _ _)); linarith
  have small' : a*Real.cosh σ < 16*R := by
    have h := (abs_le.mp u₃).1
    have h₁ : a^2*(10+|k|/4) ≤ a*(1/4) := by
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg k]) hp.le
    have h₂ : 2*a*(|b|+|c|) ≤ 2*a*(1/24) := mul_le_mul_of_nonneg_left p₂ (by positivity)
    linarith [hx.2.1]
  have c0 : 0 ≤ a*Real.cosh σ := by positivity
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
  refine max_lt ?_ ?_ <;> rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg c0]
  · exact (mul_le_of_le_one_right c0 (Real.abs_cos_le_one _)).trans_lt small'
  · exact (mul_le_of_le_one_right c0 (Real.abs_sin_le_one _)).trans_lt small'

/-- **The forced tails on the matching ring.** For waists `a ≤ U t`, gradients `|β| ≤ U a` and middle
graphs of quadratic size, each tail of the forced bridge is over `√t ≤ |x| ≤ 4√t` the graph of a
function `f = B ± (𝔥₀+𝔥₁+β·x) + E` with `‖E‖_{4,α;√t} ≤ C t²`, smooth in the interior. -/
theorem forced_tail_ring {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {α M U : ℝ}
    (hM : 0 < M) (hU : 1 ≤ U) (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t a k b c sign : ℝ, 0 < t → t ≤ ε → 0 < a → a ≤ U*t → |k| ≤ U →
      |b|+|c| ≤ U*a → |sign| = 1 → ∀ B : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ B (Metric.ball 0 (16*Real.sqrt t)) →
      MemScaledHolder (Metric.ball 0 (16*Real.sqrt t)) 6 α (16*Real.sqrt t) B →
      scaledHolderNorm (Metric.ball 0 (16*Real.sqrt t)) 6 α (16*Real.sqrt t) B ≤
        M*(16*Real.sqrt t)^2 →
      ∃ E : ℂ → ℝ, MemScaledHolder (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t) E ∧
        scaledHolderNorm (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t) E ≤ C*t^2 ∧
        ContDiffOn ℝ ∞ (fun x => forcedTail half a b c sign B x+E x) (ringP half (Real.sqrt t)) ∧
        ∀ x ∈ matchingRing half (Real.sqrt t), ∃ σ : ℝ, 1 < sign*σ ∧
          forcedRadius half χ a k b c x.arg σ = ‖x‖ ∧
          (∀ s, 0 ≤ sign*s → forcedRadius half χ a k b c x.arg s = ‖x‖ → s = σ) ∧
          let X := rawPoint half a k (fun u v => B (u,v)) σ x.arg+forceVector χ a b c σ x.arg
          X 0 = x.re ∧ X 1 = x.im ∧ X 2 = forcedTail half a b c sign B x+E x := by
  obtain ⟨ε,C,hε,hC,tail⟩ := forced_tail_at hc he hs hn hm hM hU half ha ha1
  have U0 : 0 < U := by linarith
  refine ⟨min 1 ((ε/U)^2),C*U^2,by positivity,by positivity,?_⟩
  intro t a k b c sign ht htε hp hau hk hbc hsg B hBs mB nB
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have Rε : Real.sqrt t ≤ ε/U := Real.sqrt_le_iff.mpr ⟨by positivity,htε.trans (min_le_right _ _)⟩
  have haR : a ≤ ε*Real.sqrt t := by
    have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ U0).mp Rε) hR.le
    rw [mul_right_comm,Real.mul_self_sqrt ht.le,mul_comm t U] at h
    exact hau.trans h
  obtain ⟨E,mE,nE,g⟩ := tail (Real.sqrt t) a k b c sign hR
    (Real.sqrt_le_one.mpr (htε.trans (min_le_left _ _))) hp haR hk hbc hsg B hBs mB nB
  refine ⟨E,mE,nE.trans ?_,g⟩
  calc C*a^2 ≤ C*(U*t)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hau 2) hC.le
    _ = C*U^2*t^2 := by ring

end SteklovLean.Realization.Finite.BridgeTail
