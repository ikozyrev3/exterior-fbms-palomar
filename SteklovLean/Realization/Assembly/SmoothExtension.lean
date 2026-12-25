module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import SteklovLean.Realization.Assembly.BorelSeries

@[expose] public section

/-!
# Extension across the boundary

A function which is smooth on a closed half disc is, near the centre, the restriction of a smooth function (Borel, Seeley). A function whose normal
derivatives all vanish on the boundary extends by zero; `borel_series` gives a function with prescribed normal derivatives.
-/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ

/-- The closed half disc. -/
def halfDisc (x : Plane) (R : ℝ) : Set Plane := ball x R ∩ {y | 0 ≤ y.1}

/-- The derivative within `V` in the direction `e`. -/
def partialIn (V : Set Plane) (e : Plane) (f : Plane → ℝ) : Plane → ℝ := fun y => fderivWithin ℝ f V y e

section
variable {x : Plane} {R : ℝ}

theorem halfDisc_interior {y : Plane} (hy : y ∈ halfDisc x R) {r : ℝ} (hr : 0 < r) : ∃ z ∈ ball y r, z ∈ interior (halfDisc x R) := by
  obtain ⟨δ,hδ,s⟩ := Metric.isOpen_iff.mp (isOpen_ball (x := x) (ε := R)) y hy.1
  have o : IsOpen (ball x R ∩ {z : Plane | 0 < z.1}) := isOpen_ball.inter (isOpen_lt continuous_const continuous_fst)
  have m : 0 < min δ r := lt_min hδ hr
  have b : (y.1+min δ r/2,y.2) ∈ ball y (min δ r) := by
    rw [mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,add_sub_cancel_left,sub_self,abs_zero,abs_of_pos (by positivity)]
    exact max_lt (by linarith) m
  refine ⟨_,ball_subset_ball (min_le_right _ _) b,interior_maximal (show ball x R ∩ {z : Plane | 0 < z.1} ⊆ halfDisc x R from fun z hz => ⟨hz.1,le_of_lt (show 0 < z.1 from hz.2)⟩) o
    ⟨s (ball_subset_ball (min_le_left _ _) b),?_⟩⟩
  have := hy.2
  change 0 < y.1+min δ r/2
  have : 0 ≤ y.1 := this
  positivity

theorem halfDisc_closure {y : Plane} (hy : y ∈ halfDisc x R) : y ∈ closure (interior (halfDisc x R)) := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨z,h₁,h₂⟩ := halfDisc_interior hy hε
  exact ⟨z,h₂,by rw [dist_comm]; exact h₁⟩

theorem halfDisc_unique (x : Plane) (R : ℝ) : UniqueDiffOn ℝ (halfDisc x R) := by
  intro y hy
  have c : Convex ℝ (halfDisc x R) := (convex_ball x R).inter (convex_halfSpace_ge (ContinuousLinearMap.fst ℝ ℝ ℝ).isLinear 0)
  obtain ⟨z,_,h⟩ := halfDisc_interior hy one_pos
  exact uniqueDiffOn_convex c ⟨z,h⟩ y hy

theorem partialIn_smooth {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f (halfDisc x R)) (e : Plane) :
    ContDiffOn ℝ ∞ (partialIn (halfDisc x R) e f) (halfDisc x R) :=
  (hf.fderivWithin (halfDisc_unique x R) (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem partialIn_congr {f g : Plane → ℝ} (h : EqOn f g (halfDisc x R)) (e : Plane) :
    EqOn (partialIn (halfDisc x R) e f) (partialIn (halfDisc x R) e g) (halfDisc x R) := fun y hy => by
  unfold partialIn; rw [fderivWithin_congr h (h hy)]

theorem partialIn_comm {f : Plane → ℝ} (hf : ContDiffOn ℝ 2 f (halfDisc x R)) (e e' : Plane) :
    EqOn (partialIn (halfDisc x R) e (partialIn (halfDisc x R) e' f)) (partialIn (halfDisc x R) e' (partialIn (halfDisc x R) e f))
      (halfDisc x R) := fun y hy => by
  have u := halfDisc_unique x R
  have d : DifferentiableWithinAt ℝ (fderivWithin ℝ f (halfDisc x R)) (halfDisc x R) y :=
    (hf.fderivWithin u (m := 1) (by norm_num)).differentiableOn (by norm_num) y hy
  have a (e e' : Plane) : partialIn (halfDisc x R) e (partialIn (halfDisc x R) e' f) y =
      fderivWithin ℝ (fderivWithin ℝ f (halfDisc x R)) (halfDisc x R) y e e' := by
    unfold partialIn
    rw [(d.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const e' y _)).fderivWithin (u y hy)]
    simp
  rw [a,a]
  exact (hf y hy).isSymmSndFDerivWithinAt (by simp) u (halfDisc_closure hy) hy e e'

theorem iterate_smooth {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f (halfDisc x R)) (e : Plane) (k : ℕ) :
    ContDiffOn ℝ ∞ ((partialIn (halfDisc x R) e)^[k] f) (halfDisc x R) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact partialIn_smooth ih e

theorem iterate_comm {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f (halfDisc x R)) (e e' : Plane) (k : ℕ) :
    EqOn ((partialIn (halfDisc x R) e)^[k] (partialIn (halfDisc x R) e' f)) (partialIn (halfDisc x R) e' ((partialIn (halfDisc x R) e)^[k] f))
      (halfDisc x R) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact (partialIn_congr ih e).trans (partialIn_comm ((iterate_smooth hf e k).of_le (by simp)) e e')

/-- All normal derivatives vanish on the boundary. -/
def flatOn (x : Plane) (R : ℝ) (f : Plane → ℝ) : Prop := ∀ k, ∀ y ∈ ball x R, y.1 = 0 → (partialIn (halfDisc x R) (1,0))^[k] f y = 0

theorem tangential_zero {g : Plane → ℝ} (hg : DifferentiableOn ℝ g (halfDisc x R)) (z : ∀ y ∈ ball x R, y.1 = 0 → g y = 0) :
    ∀ y ∈ ball x R, y.1 = 0 → partialIn (halfDisc x R) (0,1) g y = 0 := by
  intro y hy h
  have hV : y ∈ halfDisc x R := ⟨hy,h.ge⟩
  let c : ℝ → Plane := fun t => y+t • (0,1)
  have c0 : c 0 = y := by simp [c]
  have cc : Continuous c := by fun_prop
  have dc : HasDerivAt c (0,1) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const ((0:ℝ),(1:ℝ))).const_add y
    rw [one_smul] at this
    exact this
  have near : ∀ᶠ t in 𝓝 (0:ℝ), c t ∈ ball x R := cc.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [c0]; exact hy))
  have on (t : ℝ) : (c t).1 = 0 := by simp [c,h]
  have d : HasFDerivWithinAt g (fderivWithin ℝ g (halfDisc x R) y) (halfDisc x R) (c 0) := by
    rw [c0]; exact (hg y hV).hasFDerivWithinAt
  have e₁ := d.comp_hasDerivWithinAt (s := c ⁻¹' ball x R) 0 dc.hasDerivWithinAt fun t ht => ⟨ht,(on t).ge⟩
  have e₂ := e₁.hasDerivAt near
  have e₃ : HasDerivAt (g ∘ c) 0 0 := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (by
    filter_upwards [near] with t ht using z _ ht (on t))
  exact e₂.unique e₃

/-- The extension by zero. -/
def zeroExt (f : Plane → ℝ) : Plane → ℝ := fun y => if 0 ≤ y.1 then f y else 0

/-- **A function with vanishing normal derivatives extends by zero.** -/
theorem zeroExt_smooth (n : ℕ) : ∀ f : Plane → ℝ, ContDiffOn ℝ ∞ f (halfDisc x R) → flatOn x R f → ContDiffOn ℝ n (zeroExt f) (ball x R) := by
  have ex (L : Plane →L[ℝ] ℝ) : L = L (1,0) • ContinuousLinearMap.fst ℝ ℝ ℝ+L (0,1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    ext <;> simp
  have der (f : Plane → ℝ) (hf : ContDiffOn ℝ ∞ f (halfDisc x R)) (fl : flatOn x R f) : ∀ y ∈ ball x R, HasFDerivAt (zeroExt f)
      (zeroExt (partialIn (halfDisc x R) (1,0) f) y • ContinuousLinearMap.fst ℝ ℝ ℝ+
        zeroExt (partialIn (halfDisc x R) (0,1) f) y • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
    intro y hy
    rcases lt_or_ge y.1 0 with h | h
    · have e : zeroExt f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with z hz
        exact ite_eq_right (not_le.mpr hz)
      have := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) y).congr_of_eventuallyEq e
      simpa [zeroExt,not_le.mpr h] using this
    · have hV : y ∈ halfDisc x R := ⟨hy,h⟩
      have d := ((hf.differentiableOn (by simp)) y hV).hasFDerivWithinAt
      rw [ex (fderivWithin ℝ f (halfDisc x R) y)] at d
      have d₁ : HasFDerivWithinAt (zeroExt f) (zeroExt (partialIn (halfDisc x R) (1,0) f) y • ContinuousLinearMap.fst ℝ ℝ ℝ+
        zeroExt (partialIn (halfDisc x R) (0,1) f) y • ContinuousLinearMap.snd ℝ ℝ ℝ) (halfDisc x R) y := by
        simp only [zeroExt,ite_eq_left h]
        exact d.congr (fun z hz => ite_eq_left hz.2) (ite_eq_left h)
      rcases h.eq_or_lt with h' | h'
      · have z₁ := fl 1 y hy h'.symm
        have z₂ := tangential_zero (hf.differentiableOn (by simp)) (fun z hz hz' => fl 0 z hz hz') y hy h'.symm
        have z₀ := fl 0 y hy h'.symm
        simp only [Function.iterate_one,Function.iterate_zero,id] at z₁ z₀
        have d₂ : HasFDerivWithinAt (zeroExt f) (zeroExt (partialIn (halfDisc x R) (1,0) f) y • ContinuousLinearMap.fst ℝ ℝ ℝ+
          zeroExt (partialIn (halfDisc x R) (0,1) f) y • ContinuousLinearMap.snd ℝ ℝ ℝ) {z : Plane | z.1 < 0} y := by
          simp only [zeroExt,ite_eq_left h,z₁,z₂,zero_smul,add_zero]
          exact (hasFDerivWithinAt_const (0:ℝ) y _).congr (fun z hz => ite_eq_right (not_le.mpr hz)) ((ite_eq_left h).trans z₀)
        refine (d₁.union d₂).hasFDerivAt ?_
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        rcases lt_or_ge z.1 0 with q | q
        exacts [Or.inr q,Or.inl ⟨hz,q⟩]
      · refine d₁.hasFDerivAt ?_
        filter_upwards [isOpen_ball.mem_nhds hy,(isOpen_lt continuous_const continuous_fst).mem_nhds h'] with z hz hz'
        exact ⟨hz,le_of_lt hz'⟩
  induction n with
  | zero => exact fun f hf fl => contDiffOn_zero.mpr fun y hy => (der f hf fl y hy).continuousAt.continuousWithinAt
  | succ n ih =>
    intro f hf fl
    have f₁ : flatOn x R (partialIn (halfDisc x R) (1,0) f) := fun k y hy h => by
      have := fl (k+1) y hy h; rwa [Function.iterate_succ_apply] at this
    have f₂ : flatOn x R (partialIn (halfDisc x R) (0,1) f) := fun k y hy h => by
      rw [iterate_comm hf (1,0) (0,1) k ⟨hy,h.ge⟩]
      exact tangential_zero ((iterate_smooth hf _ k).differentiableOn (by simp)) (fl k) y hy h
    rw [show ((n+1:ℕ):WithTop ℕ∞) = (n:WithTop ℕ∞)+1 by norm_cast]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).mpr ⟨fun y hy => (der f hf fl y hy).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp),?_⟩
    exact (((ih _ (partialIn_smooth hf _) f₁).smul contDiffOn_const).add ((ih _ (partialIn_smooth hf _) f₂).smul contDiffOn_const)).congr
      fun y hy => (der f hf fl y hy).fderiv

theorem iterate_full {E : Plane → ℝ} (hE : ContDiff ℝ ∞ E) (k : ℕ) : ∃ F : Plane → ℝ, ContDiff ℝ ∞ F ∧
    EqOn ((partialIn (halfDisc x R) (1,0))^[k] E) F (halfDisc x R) ∧ ∀ t s, iteratedDeriv k (fun t => E (t,s)) t = F (t,s) := by
  induction k with
  | zero => exact ⟨E,hE,fun _ _ => rfl,fun _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨F,hF,h₁,h₂⟩ := ih
    refine ⟨fun y => fderiv ℝ F y (1,0),(hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,fun y hy => ?_,fun t s => ?_⟩
    · rw [Function.iterate_succ_apply',partialIn_congr h₁ _ hy]
      unfold partialIn
      rw [fderivWithin_eq_fderiv (halfDisc_unique x R y hy) (hF.differentiable (by simp) y)]
    · rw [iteratedDeriv_succ,show iteratedDeriv k (fun t => E (t,s)) = fun t => F (t,s) from funext fun t => h₂ t s]
      have a := (hF.differentiable (by simp) (t,s)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
      exact a.deriv

theorem iterate_sub {f g : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f (halfDisc x R)) (hg : ContDiffOn ℝ ∞ g (halfDisc x R)) (e : Plane) (k : ℕ) :
    EqOn ((partialIn (halfDisc x R) e)^[k] (fun y => f y-g y))
      (fun y => (partialIn (halfDisc x R) e)^[k] f y-(partialIn (halfDisc x R) e)^[k] g y) (halfDisc x R) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro y hy
    simp only [Function.iterate_succ_apply']
    rw [partialIn_congr ih _ hy]
    unfold partialIn
    have d₁ := ((iterate_smooth hf e k).differentiableOn (by simp) y hy).hasFDerivWithinAt
    have d₂ := ((iterate_smooth hg e k).differentiableOn (by simp) y hy).hasFDerivWithinAt
    unfold partialIn at d₁ d₂
    rw [(d₁.fun_sub d₂).fderivWithin (halfDisc_unique x R y hy)]
    simp

/-- **Extension of a smooth function across the boundary.** -/
theorem smooth_extension (hR : 0 < R) (hx : x.1 = 0) {f : Plane → ℝ} (hf : ContDiffOn ℝ ∞ f (halfDisc x R)) :
    ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g (ball x (R/4)) ∧ EqOn g f (halfDisc x (R/4)) := by
  let φ : ContDiffBump x.2 := ⟨R/4,R/2,by positivity,by linarith⟩
  let N := partialIn (halfDisc x R) (1,0)
  let c (k : ℕ) (s : ℝ) : ℝ := φ s*N^[k] f (0,s)
  have inB {s : ℝ} (hs : s ∈ ball x.2 R) : ((0:ℝ),s) ∈ halfDisc x R := by
    refine ⟨?_,(le_rfl : (0:ℝ) ≤ 0)⟩
    rw [mem_ball,Prod.dist_eq,hx,dist_self]
    exact max_lt hR hs
  have sc (k : ℕ) : ContDiff ℝ ∞ (c k) := by
    refine contDiff_iff_contDiffAt.mpr fun s => ?_
    by_cases hs : s ∈ ball x.2 R
    · have a : ContDiffOn ℝ ∞ (fun s => N^[k] f (0,s)) (ball x.2 R) :=
        (iterate_smooth hf (1,0) k).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => inB ht
      exact φ.contDiffAt.mul (a.contDiffAt (isOpen_ball.mem_nhds hs))
    · have z : c k =ᶠ[𝓝 s] fun _ => 0 := by
        have : s ∉ tsupport φ := fun h => hs (by
          rw [φ.tsupport_eq] at h
          exact closedBall_subset_ball (show R/2 < R by linarith) h)
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds this] with t ht
        simp only [c]; rw [image_eq_zero_of_notMem_tsupport ht,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq z
  obtain ⟨E,hE,e⟩ := borel_series c sc fun k => φ.hasCompactSupport.mul_right
  have s : halfDisc x (R/4) ⊆ halfDisc x R := inter_subset_inter_left _ (ball_subset_ball (by linarith))
  -- the derivatives in the small half disc are those in the large one
  have loc {g : Plane → ℝ} (k : ℕ) : EqOn ((partialIn (halfDisc x (R/4)) (1,0))^[k] g) (N^[k] g) (halfDisc x (R/4)) := by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro y hy
      simp only [Function.iterate_succ_apply']
      rw [partialIn_congr ih _ hy]
      simp only [N,partialIn]
      congr 1
      refine fderivWithin_congr_set ?_
      filter_upwards [isOpen_ball.mem_nhds hy.1,isOpen_ball.mem_nhds (s hy).1] with z h₁ h₂
      exact propext ⟨fun h => ⟨h₂,h.2⟩,fun h => ⟨h₁,h.2⟩⟩
  have fl : flatOn x (R/4) (fun y => f y-E y) := by
    intro k y hy h
    have hy' : y ∈ halfDisc x (R/4) := ⟨hy,h.ge⟩
    rw [loc k hy',iterate_sub hf hE.contDiffOn (1,0) k (s hy')]
    obtain ⟨F,_,F₁,F₂⟩ := iterate_full (x := x) (R := R) hE k
    have ey : y = (0,y.2) := by ext <;> simp [h]
    have one : φ y.2 = 1 := φ.one_of_mem_closedBall (by
      have := (le_max_right _ _).trans_lt (mem_ball.mp hy)
      exact this.le)
    have := e k y.2
    rw [F₂ 0 y.2,← ey] at this
    simp only [c] at this
    rw [one,one_mul,← ey] at this
    change N^[k] f y-(partialIn (halfDisc x R) (1,0))^[k] E y = 0
    rw [F₁ (s hy'),this,sub_self]
  refine ⟨fun y => zeroExt (fun y => f y-E y) y+E y,?_,fun y hy => ?_⟩
  · exact (contDiffOn_infty.mpr fun n => zeroExt_smooth n _ ((hf.mono s).sub hE.contDiffOn) fl).add hE.contDiffOn
  · have : (0:ℝ) ≤ y.1 := hy.2
    simp [zeroExt,this]
end


end SteklovLean.Realization.Assembly
