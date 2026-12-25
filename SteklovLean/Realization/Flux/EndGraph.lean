module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import SteklovLean.Realization.Flux.EndDecay

@[expose] public section

/-!
# Ends as graphs over the complement of a disk

`polar_graph`: if the horizontal part of an end is `ρ e^{t+iθ}(1+q)` and its height is `μt + ζ + p` with `q`, `p` decaying in
`C^{k+1,α}`, then outside a compact set the end is a graph `x₃ = f(x₁,x₂)` over the complement of a disk, and
`f = μ log r + ζ - μ log ρ + O_{k+1,α}(r^{-δ})`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SteklovLean.Realization.Flux.EndDecay
local notation "Plane" => ℝ × ℝ

/-- The point `e^{s+iθ}` of the horizontal plane. -/
def polar (x : Plane) : ℂ := Complex.exp (x.1+x.2*Complex.I)

theorem norm_polar (x : Plane) : ‖polar x‖ = Real.exp x.1 := by simp [polar,Complex.norm_exp]

theorem polar_surj {Z : ℂ} (hZ : Z ≠ 0) : ∃ x : Plane, x.1 = Real.log ‖Z‖ ∧ polar x = Z := by
  refine ⟨(Real.log ‖Z‖,Z.arg),rfl,?_⟩
  unfold polar
  rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr hZ),Complex.norm_mul_exp_arg_mul_I]

theorem polar_inj {x y : Plane} (h : polar x = polar y) : ∃ n : ℤ, x = y+(0,n*(2*Real.pi)) := by
  obtain ⟨n,e⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have r := congrArg Complex.re e
  have i := congrArg Complex.im e
  simp at r i
  exact ⟨n,by ext <;> simp [r,i]⟩

/-- `f = μ log r + ζ + O_{k,α}(r^{-δ})` on the plane of `x₁ + i x₂`. The remainder is read in the coordinates `(log r, θ)`, in which
the scaled derivatives `r^j D^j` are the ordinary derivatives. -/
def logGraph (α δ : ℝ) (k : ℕ) (μ ζ : ℝ) (f : ℂ → ℝ) : Prop := dec α k δ fun x => f (polar x)-(μ*x.1+ζ)

/-- The part `t ≥ T` of the surface with horizontal part `z` and height `h` is, over `r > R`, the graph of `f`, covered once. -/
def graphOverExterior (z : Plane → ℂ) (h : Plane → ℝ) (T R : ℝ) (f : ℂ → ℝ) : Prop :=
  (∀ Z : ℂ, R < ‖Z‖ → ∃ x : Plane, T ≤ x.1 ∧ z x = Z) ∧
    ∀ x : Plane, T ≤ x.1 → R < ‖z x‖ → h x = f (z x) ∧
      ∀ y : Plane, T ≤ y.1 → z y = z x → ∃ n : ℤ, y = x+(0,n*(2*Real.pi))

/-- The graph of `f` in the coordinates `(log r, θ)` is a `C^k` reparametrization of the surface with horizontal part `z` and height
`h`, near infinity, and the horizontal radius grows like `e^t`. -/
def polarChart (k : ℕ) (z : Plane → ℂ) (h : Plane → ℝ) (f : ℂ → ℝ) : Prop :=
  ∃ (ψ : Plane → Plane) (C T : ℝ), ∀ y : Plane, T ≤ y.1 →
    y.1-C ≤ (ψ y).1 ∧ ContDiffAt ℝ k ψ y ∧ z (ψ y) = polar y ∧ h (ψ y) = f (polar y) ∧ Real.exp (y.1-C) ≤ ‖z y‖

theorem periodic_int {E : Type} {g : Plane → E} {T : ℝ} (per : ∀ s θ, T ≤ s → g (s,θ+2*Real.pi) = g (s,θ)) {x : Plane} (hx : T ≤ x.1)
    (n : ℤ) : g (x+(0,n*(2*Real.pi))) = g x := by
  have p : Function.Periodic (fun θ => g (x.1,θ)) (2*Real.pi) := fun θ => per x.1 θ hx
  have := p.int_mul n x.2
  rw [show x+(0,(n:ℝ)*(2*Real.pi)) = (x.1,x.2+n*(2*Real.pi)) by ext <;> simp]
  exact this

theorem polar_graph {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) {k : ℕ} {ρ μ ζ T₀ : ℝ} (hρ : 0 < ρ) {z q : Plane → ℂ}
    {h p : Plane → ℝ} (hz : ∀ x : Plane, T₀ ≤ x.1 → z x = ρ*polar x*(1+q x)) (hh : ∀ x : Plane, T₀ ≤ x.1 → h x = μ*x.1+ζ+p x)
    (pq : ∀ s θ, T₀ ≤ s → q (s,θ+2*Real.pi) = q (s,θ)) (pp : ∀ s θ, T₀ ≤ s → p (s,θ+2*Real.pi) = p (s,θ))
    (dq : dec α (k+1) δ q) (dp : dec α (k+1) δ p) :
    ∃ (f : ℂ → ℝ) (T₁ : ℝ), logGraph α δ (k+1) μ (ζ-μ*Real.log ρ) f ∧ polarChart (k+1) z h f ∧
      ∀ T, T₁ ≤ T → ∃ R, 0 < R ∧ graphOverExterior z h T R f := by
  classical
  -- the logarithm of the horizontal part
  let L : ℂ → Plane := fun w => ((Complex.log (1+w)).re,(Complex.log (1+w)).im)
  let g : Plane → Plane := fun x => L (q x)
  have sL : ContDiffAt ℝ ∞ L 0 := by
    have s₁ : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (1+w)) 0 := by
      have a : ContDiffAt ℂ ∞ Complex.log (1+0) := Complex.contDiffAt_log (by simp)
      exact (a.restrict_scalars ℝ).comp (0:ℂ) (f := fun w : ℂ => 1+w) (by fun_prop)
    exact (Complex.reCLM.contDiff.contDiffAt.comp _ s₁).prodMk (Complex.imCLM.contDiff.contDiffAt.comp _ s₁)
  have dg : dec α (k+1) δ g := dq.smooth hα hδ sL (by simp [L])
  obtain ⟨j,T₂,dj,tj,inv,uniq⟩ := dec_inverse hα hα1 hδ dg
  obtain ⟨T₃,-,small⟩ := dq.zero.small hδ (r := 1/2) (by norm_num)
  obtain ⟨Lj,T₄,Lj0,T₄0,bj⟩ := tj
  let Ta := max (max T₀ T₂) (max T₃ T₄)
  have a₀ : T₀ ≤ Ta := (le_max_left _ _).trans (le_max_left _ _)
  have a₂ : T₂ ≤ Ta := (le_max_right _ _).trans (le_max_left _ _)
  have a₃ : T₃ ≤ Ta := (le_max_left _ _).trans (le_max_right _ _)
  have a₄ : T₄ ≤ Ta := (le_max_right _ _).trans (le_max_right _ _)
  let l : Plane := (Real.log ρ,0)
  have zp (x : Plane) (hx : Ta ≤ x.1) : z x = polar (x+g x+l) := by
    have s := small x (a₃.trans hx)
    have ne : 1+q x ≠ 0 := by
      intro e
      have : q x = -1 := by linear_combination e
      rw [this] at s
      norm_num at s
    rw [hz x (a₀.trans hx)]
    unfold polar
    have e : ((x+g x+l).1:ℂ)+((x+g x+l).2:ℂ)*Complex.I = (Real.log ρ:ℂ)+((x.1:ℂ)+(x.2:ℂ)*Complex.I)+Complex.log (1+q x) := by
      conv_rhs => rw [← Complex.re_add_im (Complex.log (1+q x))]
      simp only [g,L,l,Prod.fst_add,Prod.snd_add,Complex.ofReal_add,Complex.ofReal_zero]
      ring
    have eρ : Complex.exp (Real.log ρ:ℂ) = ρ := by rw [← Complex.ofReal_exp,Real.exp_log hρ]
    rw [e,Complex.exp_add _ (Complex.log _),Complex.exp_log ne,Complex.exp_add (Real.log ρ:ℂ),eρ]
  have pg (x : Plane) (hx : Ta ≤ x.1) (n : ℤ) : g (x+(0,n*(2*Real.pi))) = g x :=
    periodic_int (g := g) (T := T₀) (fun s θ hs => by simp only [g,pq s θ hs]) (a₀.trans hx) n
  have ph (x : Plane) (hx : Ta ≤ x.1) (n : ℤ) : h (x+(0,n*(2*Real.pi))) = h x :=
    periodic_int (g := h) (T := T₀) (fun s θ hs => by rw [hh _ hs,hh _ hs,pp s θ hs]) (a₀.trans hx) n
  -- injectivity
  have inj (x y : Plane) (hx : Ta ≤ x.1) (hy : Ta ≤ y.1) (hx' : Ta ≤ (x+g x).1) (e : z y = z x) : ∃ n : ℤ, y = x+(0,n*(2*Real.pi)) := by
    rw [zp x hx,zp y hy] at e
    obtain ⟨n,en⟩ := polar_inj e
    refine ⟨n,?_⟩
    have en' : y+g y = x+g x+(0,n*(2*Real.pi)) := by
      have : y+g y+l = x+g x+(0,n*(2*Real.pi))+l := by rw [en]; abel
      exact add_right_cancel this
    let x' : Plane := x+(0,n*(2*Real.pi))
    have fx : x'.1 = x.1 := by simp [x']
    have ex : x'+g x' = x+g x+(0,n*(2*Real.pi)) := by
      rw [pg x hx n]
      simp only [x']
      abel
    have T' : T₂ ≤ (x+g x+(0,(n:ℝ)*(2*Real.pi))).1 := by
      rw [Prod.fst_add]
      simpa using a₂.trans hx'
    exact (uniq y _ (a₂.trans hy) T' en').trans (uniq x' _ (by rw [fx]; exact a₂.trans hx) T' ex).symm
  -- the function
  let f : ℂ → ℝ := fun Z => if e : ∃ x : Plane, Ta ≤ x.1 ∧ Ta ≤ (x+g x).1 ∧ z x = Z then h e.choose else 0
  have fv (x : Plane) (hx : Ta ≤ x.1) (hx' : Ta ≤ (x+g x).1) : f (z x) = h x := by
    have e : ∃ y : Plane, Ta ≤ y.1 ∧ Ta ≤ (y+g y).1 ∧ z y = z x := ⟨x,hx,hx',rfl⟩
    have c := e.choose_spec
    obtain ⟨n,en⟩ := inj x _ hx c.1 hx' c.2.2
    change dite _ _ _ = _
    rw [dite_eq_left e,en,ph x hx n]
  -- the inverse coordinates
  have back (y : Plane) (hy : Ta+Lj ≤ y.1) : Ta ≤ (y+j y).1 ∧ y+j y+g (y+j y) = y := by
    have b := (bj y y (by linarith) (by linarith)).1
    have := (abs_le.mp ((norm_fst_le (j y)).trans b)).1
    refine ⟨?_,inv y (by linarith)⟩
    rw [Prod.fst_add]
    linarith
  refine ⟨f,Ta,?_,?_,fun T hT => ?_⟩
  · -- the expansion
    have dw : dec α (k+1) δ fun y : Plane => μ*(j y).1+p (y+j y) :=
      (dj.clm (μ • ContinuousLinearMap.fst ℝ ℝ ℝ)).add (dp.comp hα ⟨Lj,T₄,Lj0,T₄0,bj⟩ (dj.mono hδ.le))
    have shift : tame fun _ : Plane => -l := ⟨‖l‖,0,norm_nonneg _,le_rfl,fun x y _ _ => by simp; positivity⟩
    refine (dw.comp hα shift (dec_const hα _ _)).congr (T := Ta+Lj+Real.log ρ) fun x hx => ?_
    let y := x+-l
    have y1 : y.1 = x.1-Real.log ρ := by simp [y,l,sub_eq_add_neg]
    obtain ⟨b₁,b₂⟩ := back y (by rw [y1]; linarith)
    have zx : z (y+j y) = polar x := by
      rw [zp _ b₁,b₂]
      simp [y]
    have v := fv (y+j y) b₁ (by rw [b₂,y1]; linarith)
    rw [zx,hh _ (a₀.trans b₁)] at v
    change μ*(j y).1+p (y+j y) = f (polar x)-(μ*x.1+(ζ-μ*Real.log ρ))
    rw [v,Prod.fst_add,y1]
    ring
  · -- the chart
    obtain ⟨T₅,cj⟩ := dj.contDiffAt hα
    have lρ := le_abs_self (Real.log ρ)
    refine ⟨fun x => x+-l+j (x+-l),Lj+|Real.log ρ|+1,max Ta T₅+Lj+|Real.log ρ|,fun x hx => ?_⟩
    have m₁ := le_max_left Ta T₅
    have m₂ := le_max_right Ta T₅
    let y := x+-l
    have y1 : y.1 = x.1-Real.log ρ := by simp [y,l,sub_eq_add_neg]
    obtain ⟨b₁,b₂⟩ := back y (by rw [y1]; linarith)
    have zx : z (y+j y) = polar x := by
      rw [zp _ b₁,b₂]
      simp [y]
    refine ⟨?_,?_,zx,?_,?_⟩
    · have b := (bj y y (by linarith) (by linarith)).1
      have := (abs_le.mp ((norm_fst_le (j y)).trans b)).1
      change _ ≤ (y+j y).1
      rw [Prod.fst_add]
      linarith
    · have s : ContDiffAt ℝ ((k+1 : ℕ) : WithTop ℕ∞) (fun x : Plane => x+-l) x := contDiffAt_id.add contDiffAt_const
      exact s.add ((cj y (by linarith)).comp x s)
    · change h (y+j y) = f (polar x)
      rw [← zx]
      exact (fv (y+j y) b₁ (by rw [b₂,y1]; linarith)).symm
    · have hx₀ : Ta ≤ x.1 := by linarith [abs_nonneg (Real.log ρ)]
      have s := small x (a₃.trans hx₀)
      have n : 1/2 ≤ ‖1+q x‖ := by
        have := norm_sub_norm_le (1:ℂ) (-q x)
        rw [norm_neg,norm_one,sub_neg_eq_add] at this
        linarith
      rw [hz x (a₀.trans hx₀),norm_mul,norm_mul,norm_polar,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
      have e₁ : Real.exp (x.1-(Lj+|Real.log ρ|+1)) ≤ Real.exp (Real.log ρ+x.1-1) :=
        Real.exp_le_exp.mpr (by linarith [neg_abs_le (Real.log ρ)])
      have e₂ : Real.exp (Real.log ρ+x.1-1) = ρ*Real.exp x.1*Real.exp (-1) := by
        rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_log hρ]
      have e₃ : Real.exp (-1) ≤ 1/2 := by
        rw [Real.exp_neg,one_div]
        exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
      rw [e₂] at e₁
      exact e₁.trans (mul_le_mul_of_nonneg_left (e₃.trans n) (by positivity))
  · -- the graph
    have R0 : 0 < 2*ρ*Real.exp (T+Lj+1) := by positivity
    have large (x : Plane) (hx : T ≤ x.1) (hR : 2*ρ*Real.exp (T+Lj+1) < ‖z x‖) : Ta ≤ (x+g x).1 := by
      have s := small x (a₃.trans (hT.trans hx))
      have n := zp x (hT.trans hx)
      rw [n,norm_polar] at hR
      have e : Real.exp (T+Lj+1+Real.log ρ) ≤ 2*ρ*Real.exp (T+Lj+1) := by
        rw [Real.exp_add,Real.exp_log hρ]
        nlinarith [mul_pos hρ (Real.exp_pos (T+Lj+1))]
      have := Real.exp_lt_exp.mp (e.trans_lt hR)
      have l1 : (x+g x+l).1 = (x+g x).1+Real.log ρ := by simp [l]
      rw [l1] at this
      linarith
    refine ⟨_,R0,fun Z hZ => ?_,fun x hx hR => ⟨(fv x (hT.trans hx) (large x hx hR)).symm,fun y hy e => ?_⟩⟩
    · obtain ⟨x,x1,ex⟩ := polar_surj (norm_pos_iff.mp (R0.trans hZ))
      have e : Real.exp (T+Lj+1+Real.log ρ) ≤ 2*ρ*Real.exp (T+Lj+1) := by
        rw [Real.exp_add,Real.exp_log hρ]
        nlinarith [mul_pos hρ (Real.exp_pos (T+Lj+1))]
      have lx : T+Lj+1+Real.log ρ < x.1 := by
        rw [x1]
        exact (Real.lt_log_iff_exp_lt (R0.trans hZ)).mpr (e.trans_lt hZ)
      let y := x+-l
      have y1 : y.1 = x.1-Real.log ρ := by simp [y,l,sub_eq_add_neg]
      obtain ⟨b₁,b₂⟩ := back y (by rw [y1]; linarith)
      refine ⟨y+j y,?_,?_⟩
      · have b := (bj y y (by linarith) (by linarith)).1
        have := (abs_le.mp ((norm_fst_le (j y)).trans b)).1
        rw [Prod.fst_add]
        linarith
      · rw [zp _ b₁,b₂,← ex]
        simp [y]
    · exact inj x y (hT.trans hx) (hT.trans hy) (large x hx hR) e

end SteklovLean.Realization.Flux.EndDecay
