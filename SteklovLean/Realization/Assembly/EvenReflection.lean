module

public import SteklovLean.Realization.Assembly.GraphJets
public import SteklovLean.Realization.Assembly.SmoothExtension

@[expose] public section

/-!
# The even reflection

`u ∈ C²` on a closed half disc with `u₁ = 0` on the boundary. Then `W(y) = u(|y₁|,y₂)` is of class `C²` on the disc, and it solves the reflected
equation of a graph if `u` solves the equation in the open half disc.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ
local notation "Jet" => Plane × ℝ × (Plane →L[ℝ] ℝ)
local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

/-- The reflection. -/
def mirror : Plane →L[ℝ] Plane := (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem mirror_apply (y : Plane) : mirror y = (-y.1,y.2) := rfl

theorem mirror_mem {R : ℝ} {y : Plane} : mirror y ∈ ball (0:Plane) R ↔ y ∈ ball (0:Plane) R := by
  rw [mem_ball_zero_iff,mem_ball_zero_iff,Prod.norm_def,Prod.norm_def]; simp

/-- The even (`s=1`) or odd (`s=-1`) extension. -/
def parity (s : ℝ) (f : Plane → ℝ) : Plane → ℝ := fun y => if 0 ≤ y.1 then f y else s*f (mirror y)

section
variable {R : ℝ}

theorem parity_left {s : ℝ} {f : Plane → ℝ} (b : ∀ y ∈ ball (0:Plane) R, y.1 = 0 → s*f y = f y) {y : Plane} (hy : y ∈ ball (0:Plane) R)
    (h : y.1 ≤ 0) : parity s f y = s*f (mirror y) := by
  rcases h.eq_or_lt with h | h
  · have m : mirror y = y := by ext <;> simp [h]
    rw [m,b y hy h]
    exact ite_eq_left h.ge
  · exact ite_eq_right (not_le.mpr h)

theorem cover : ball (0:Plane) R ∩ {z | 0 ≤ z.1} ∪ ball (0:Plane) R ∩ {z | z.1 ≤ 0} = ball (0:Plane) R := by
  ext z
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_total 0 z.1 with k | k
    exacts [Or.inl ⟨h,k⟩,Or.inr ⟨h,k⟩]

theorem parity_continuous {s : ℝ} {f : Plane → ℝ} (hf : ContinuousOn f (halfDisc 0 R))
    (b : ∀ y ∈ ball (0:Plane) R, y.1 = 0 → s*f y = f y) : ContinuousOn (parity s f) (ball (0:Plane) R) := by
  have c₁ : ContinuousOn (parity s f) (ball (0:Plane) R ∩ {z | 0 ≤ z.1}) := hf.congr fun z hz => ite_eq_left hz.2
  have c₂ : ContinuousOn (parity s f) (ball (0:Plane) R ∩ {z | z.1 ≤ 0}) := by
    have k : ContinuousOn (fun z => s*f (mirror z)) (ball (0:Plane) R ∩ {z | z.1 ≤ 0}) :=
      continuousOn_const.mul (hf.comp mirror.continuous.continuousOn fun z hz =>
        ⟨mirror_mem.mpr hz.1,(neg_nonneg.mpr hz.2 : 0 ≤ -z.1)⟩)
    exact k.congr fun z hz => parity_left b hz.1 hz.2
  intro y hy
  have a₁ : ContinuousWithinAt (parity s f) (ball (0:Plane) R ∩ {z | 0 ≤ z.1}) y := by
    by_cases h : 0 ≤ y.1
    · exact c₁ y ⟨hy,h⟩
    · refine continuousWithinAt_of_notMem_closure fun k => h ?_
      exact closure_minimal (inter_subset_right (s := ball (0:Plane) R)) (isClosed_le continuous_const continuous_fst) k
  have a₂ : ContinuousWithinAt (parity s f) (ball (0:Plane) R ∩ {z | z.1 ≤ 0}) y := by
    by_cases h : y.1 ≤ 0
    · exact c₂ y ⟨hy,h⟩
    · refine continuousWithinAt_of_notMem_closure fun k => h ?_
      exact closure_minimal (inter_subset_right (s := ball (0:Plane) R)) (isClosed_le continuous_fst continuous_const) k
  have := a₁.union a₂
  rwa [cover] at this

theorem dual_split (L : Plane →L[ℝ] ℝ) : L = L (1,0) • ContinuousLinearMap.fst ℝ ℝ ℝ+L (0,1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  ext <;> simp

/-- **The derivative of the extension.** -/
theorem parity_deriv {s : ℝ} {f : Plane → ℝ} (hf : DifferentiableOn ℝ f (halfDisc 0 R)) (b : ∀ y ∈ ball (0:Plane) R, y.1 = 0 → s*f y = f y)
    (b₁ : ∀ y ∈ ball (0:Plane) R, y.1 = 0 → -s*partialIn (halfDisc 0 R) (1,0) f y = partialIn (halfDisc 0 R) (1,0) f y)
    (b₂ : ∀ y ∈ ball (0:Plane) R, y.1 = 0 → s*partialIn (halfDisc 0 R) (0,1) f y = partialIn (halfDisc 0 R) (0,1) f y) :
    ∀ y ∈ ball (0:Plane) R, HasFDerivAt (parity s f) (parity (-s) (partialIn (halfDisc 0 R) (1,0) f) y • ContinuousLinearMap.fst ℝ ℝ ℝ+
      parity s (partialIn (halfDisc 0 R) (0,1) f) y • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
  intro y hy
  have dV {z : Plane} (hz : z ∈ halfDisc 0 R) : HasFDerivWithinAt f (partialIn (halfDisc 0 R) (1,0) f z • ContinuousLinearMap.fst ℝ ℝ ℝ+
      partialIn (halfDisc 0 R) (0,1) f z • ContinuousLinearMap.snd ℝ ℝ ℝ) (halfDisc 0 R) z := by
    have := (hf z hz).hasFDerivWithinAt
    rwa [dual_split (fderivWithin ℝ f (halfDisc 0 R) z)] at this
  have right (h : 0 ≤ y.1) : HasFDerivWithinAt (parity s f) (parity (-s) (partialIn (halfDisc 0 R) (1,0) f) y • ContinuousLinearMap.fst ℝ ℝ ℝ+
      parity s (partialIn (halfDisc 0 R) (0,1) f) y • ContinuousLinearMap.snd ℝ ℝ ℝ) (ball (0:Plane) R ∩ {z | 0 ≤ z.1}) y := by
    have e₁ : parity (-s) (partialIn (halfDisc 0 R) (1,0) f) y = partialIn (halfDisc 0 R) (1,0) f y := ite_eq_left h
    have e₂ : parity s (partialIn (halfDisc 0 R) (0,1) f) y = partialIn (halfDisc 0 R) (0,1) f y := ite_eq_left h
    rw [e₁,e₂]
    exact (dV ⟨hy,h⟩).congr (fun z hz => ite_eq_left hz.2) (ite_eq_left h)
  have left (h : y.1 ≤ 0) : HasFDerivWithinAt (parity s f) (parity (-s) (partialIn (halfDisc 0 R) (1,0) f) y • ContinuousLinearMap.fst ℝ ℝ ℝ+
      parity s (partialIn (halfDisc 0 R) (0,1) f) y • ContinuousLinearMap.snd ℝ ℝ ℝ) (ball (0:Plane) R ∩ {z | z.1 ≤ 0}) y := by
    rw [parity_left b₁ hy h,parity_left b₂ hy h]
    have m : mirror y ∈ halfDisc 0 R := ⟨mirror_mem.mpr hy,(neg_nonneg.mpr h : 0 ≤ -y.1)⟩
    have d := ((dV m).comp y mirror.hasFDerivAt.hasFDerivWithinAt (s := ball (0:Plane) R ∩ {z | z.1 ≤ 0}) fun z hz =>
      ⟨mirror_mem.mpr hz.1,(neg_nonneg.mpr hz.2 : 0 ≤ -z.1)⟩).const_mul s
    refine (d.congr (fun z hz => parity_left b hz.1 hz.2) (parity_left b hy h)).congr_fderiv ?_
    ext <;> simp
  rcases lt_trichotomy y.1 0 with h | h | h
  · refine (left h.le).hasFDerivAt ?_
    filter_upwards [isOpen_ball.mem_nhds hy,(isOpen_lt continuous_fst continuous_const).mem_nhds h] with z hz hz'
    exact ⟨hz,le_of_lt hz'⟩
  · have := (right h.ge).union (left h.le)
    rw [cover] at this
    exact this.hasFDerivAt (isOpen_ball.mem_nhds hy)
  · refine (right h.le).hasFDerivAt ?_
    filter_upwards [isOpen_ball.mem_nhds hy,(isOpen_lt continuous_const continuous_fst).mem_nhds h] with z hz hz'
    exact ⟨hz,le_of_lt hz'⟩

theorem parity_c1 {s : ℝ} {f : Plane → ℝ} (hf : ContDiffOn ℝ 1 f (halfDisc 0 R)) (b : ∀ y ∈ ball (0:Plane) R, y.1 = 0 → s*f y = f y)
    (b₁ : ∀ y ∈ ball (0:Plane) R, y.1 = 0 → -s*partialIn (halfDisc 0 R) (1,0) f y = partialIn (halfDisc 0 R) (1,0) f y)
    (b₂ : ∀ y ∈ ball (0:Plane) R, y.1 = 0 → s*partialIn (halfDisc 0 R) (0,1) f y = partialIn (halfDisc 0 R) (0,1) f y) :
    ContDiffOn ℝ 1 (parity s f) (ball (0:Plane) R) := by
  have d := parity_deriv (hf.differentiableOn (by norm_num)) b b₁ b₂
  have c (e : Plane) : ContinuousOn (partialIn (halfDisc 0 R) e f) (halfDisc 0 R) :=
    (hf.continuousOn_fderivWithin (halfDisc_unique 0 R) (by norm_num)).clm_apply continuousOn_const
  rw [show (1:WithTop ℕ∞) = 0+1 by norm_num]
  refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).mpr ⟨fun y hy => (d y hy).differentiableAt.differentiableWithinAt,
    fun h => absurd h (by simp),contDiffOn_zero.mpr ?_⟩
  exact (((parity_continuous (c _) b₁).smul continuousOn_const).add ((parity_continuous (c _) b₂).smul continuousOn_const)).congr
    fun y hy => (d y hy).fderiv

/-- **The even reflection is of class `C²`.** -/
theorem even_c2 {u : Plane → ℝ} (hu : ContDiffOn ℝ 2 u (halfDisc 0 R))
    (neu : ∀ y ∈ ball (0:Plane) R, y.1 = 0 → partialIn (halfDisc 0 R) (1,0) u y = 0) : ContDiffOn ℝ 2 (parity 1 u) (ball (0:Plane) R) := by
  have ud := halfDisc_unique (0:Plane) R
  have p (e : Plane) : ContDiffOn ℝ 1 (partialIn (halfDisc 0 R) e u) (halfDisc 0 R) :=
    (hu.fderivWithin ud (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have tan := tangential_zero ((p (1,0)).differentiableOn (by norm_num)) neu
  have d := parity_deriv (s := 1) (hu.differentiableOn (by norm_num)) (fun _ _ _ => one_mul _)
    (fun y hy h => by rw [neu y hy h]; ring) (fun _ _ _ => one_mul _)
  have c₁ := parity_c1 (s := -1) (p (1,0)) (fun y hy h => by rw [neu y hy h]; ring) (fun _ _ _ => by ring) fun y hy h => by rw [tan y hy h]; ring
  have c₂ := parity_c1 (s := 1) (p (0,1)) (fun _ _ _ => one_mul _) (fun y hy h => by
    rw [partialIn_comm hu (1,0) (0,1) (show y ∈ halfDisc 0 R from ⟨hy,h.ge⟩),tan y hy h]; ring) (fun _ _ _ => one_mul _)
  rw [show (2:WithTop ℕ∞) = 1+1 by norm_num]
  refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).mpr ⟨fun y hy => (d y hy).differentiableAt.differentiableWithinAt,
    fun h => absurd h (by simp),?_⟩
  exact ((c₁.smul contDiffOn_const).add (c₂.smul contDiffOn_const)).congr fun y hy => (d y hy).fderiv

theorem parity_even (u : Plane → ℝ) (y : Plane) : parity 1 u (mirror y) = parity 1 u y := by
  have mm : mirror (mirror y) = y := by ext <;> simp
  have e₀ : (mirror y).1 = -y.1 := rfl
  unfold parity
  rw [mm,e₀]
  rcases lt_trichotomy y.1 0 with h | h | h
  · rw [ite_eq_left (by linarith : 0 ≤ -y.1),ite_eq_right (not_le.mpr h),one_mul]
  · have m : mirror y = y := by ext <;> simp [h]
    simp [h,m]
  · rw [ite_eq_right (by linarith : ¬0 ≤ -y.1),ite_eq_left h.le,one_mul]

theorem even_first {u : Plane → ℝ} (hW : ContDiffOn ℝ 2 (parity 1 u) (ball (0:Plane) R)) (y : Plane) (hy : y ∈ ball (0:Plane) R) (v : Plane) :
    fderiv ℝ (parity 1 u) y v = fderiv ℝ (parity 1 u) (mirror y) (mirror v) := by
  let W := parity 1 u
  have d := ((hW.contDiffAt (isOpen_ball.mem_nhds (mirror_mem.mpr hy))).differentiableAt (by norm_num)).hasFDerivAt.comp y mirror.hasFDerivAt
  have e : W ∘ mirror = W := funext fun z => parity_even u z
  change HasFDerivAt (W ∘ mirror) _ y at d
  rw [e] at d
  rw [d.fderiv]; rfl

theorem even_second {u : Plane → ℝ} (hW : ContDiffOn ℝ 2 (parity 1 u) (ball (0:Plane) R)) (y : Plane) (hy : y ∈ ball (0:Plane) R) (v w : Plane) :
    D2 (parity 1 u) y v w = D2 (parity 1 u) (mirror y) (mirror v) (mirror w) := by
  let W := parity 1 u
  have c₁ : ContDiffOn ℝ 1 (fderiv ℝ W) (ball (0:Plane) R) := hW.fderiv_of_isOpen isOpen_ball (by norm_num)
  have dd (z : Plane) (hz : z ∈ ball (0:Plane) R) : HasFDerivAt (fderiv ℝ W) (D2 W z) z :=
    ((c₁.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have l := (dd y hy).clm_apply (hasFDerivAt_const w y)
  have r := ((dd _ (mirror_mem.mpr hy)).comp y mirror.hasFDerivAt).clm_apply (hasFDerivAt_const (mirror w) y)
  have e : (fun z => fderiv ℝ W z w) =ᶠ[𝓝 y] fun z => (fderiv ℝ W ∘ mirror) z (mirror w) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using even_first hW z hz w
  have := congrArg (fun T : Plane →L[ℝ] ℝ => T v) (l.unique (r.congr_of_eventuallyEq e))
  simpa using this

theorem form_continuous {W : Plane → ℝ} {U : Set Plane} (hU : IsOpen U) (hW : ContDiffOn ℝ 2 W U) :
    ContinuousOn (fun y => form (graphCoef (fderiv ℝ W y)) (D2 W y)) U := by
  have c₁ : ContDiffOn ℝ 1 (fderiv ℝ W) U := hW.fderiv_of_isOpen hU (by norm_num)
  have c₂ : ContinuousOn (D2 W) U := (c₁.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn
  have a (v : Plane) : ContinuousOn (fun y => fderiv ℝ W y v) U := c₁.continuousOn.clm_apply continuousOn_const
  have b (v w : Plane) : ContinuousOn (fun y => D2 W y v w) U := (c₂.clm_apply continuousOn_const).clm_apply continuousOn_const
  unfold form graphCoef
  fun_prop

/-- **The reflected equation.** -/
theorem even_equation {G : Jet → ℝ} (hG : ContDiff ℝ ∞ G) {u : Plane → ℝ} (hW : ContDiffOn ℝ 2 (parity 1 u) (ball (0:Plane) R))
    (eq : ∀ y ∈ ball (0:Plane) R, 0 < y.1 → form (graphCoef (fderiv ℝ u y)) (D2 u y) = G (y,u y,fderiv ℝ u y)) :
    graphEq G (fun y => (|y.1|,y.2)) (ball (0:Plane) R) (parity 1 u) := by
  let W := parity 1 u
  have pos : ∀ y ∈ ball (0:Plane) R, 0 < y.1 → form (graphCoef (fderiv ℝ W y)) (D2 W y) = G (y,W y,fderiv ℝ W y) := by
    intro y hy h
    have e : W =ᶠ[𝓝 y] u := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with z hz using ite_eq_left (le_of_lt hz)
    rw [e.fderiv.fderiv_eq,e.fderiv_eq,e.eq_of_nhds]
    exact eq y hy h
  have f₁ : ∀ y ∈ ball (0:Plane) R, ∀ v, fderiv ℝ W y v = fderiv ℝ W (mirror y) (mirror v) := even_first hW
  have f₂ : ∀ y ∈ ball (0:Plane) R, ∀ v w, D2 W y v w = D2 W (mirror y) (mirror v) (mirror w) := even_second hW
  -- off the axis
  have off : ∀ y ∈ ball (0:Plane) R, y.1 ≠ 0 → form (graphCoef (fderiv ℝ W y)) (D2 W y) = G ((|y.1|,y.2),W (|y.1|,y.2),fderiv ℝ W (|y.1|,y.2)) := by
    intro y hy h
    rcases lt_or_gt_of_ne h with h | h
    · have m : (|y.1|,y.2) = mirror y := by rw [abs_of_neg h]; rfl
      rw [m,← pos _ (mirror_mem.mpr hy) (neg_pos.mpr h : 0 < -y.1)]
      have m₁ : mirror (1,0) = -((1:ℝ),(0:ℝ)) := by ext <;> simp
      have m₂ : mirror (0,1) = ((0:ℝ),(1:ℝ)) := by ext <;> simp
      simp only [form,graphCoef,f₁ y hy,f₂ y hy,m₁,m₂,map_neg,neg_apply]
      ring
    · rw [abs_of_pos h]
      exact pos y hy h
  -- on the axis
  intro y hy
  by_cases h : y.1 = 0
  swap
  · exact off y hy h
  have c₁ := (form_continuous isOpen_ball hW).continuousAt (isOpen_ball.mem_nhds hy)
  have cσ : Continuous fun y : Plane => (|y.1|,y.2) := by fun_prop
  have sy : (|y.1|,y.2) = y := by ext <;> simp [h]
  have c₂ : ContinuousAt (fun y : Plane => G ((|y.1|,y.2),W (|y.1|,y.2),fderiv ℝ W (|y.1|,y.2))) y := by
    have w₀ : ContinuousAt W y := hW.continuousOn.continuousAt (isOpen_ball.mem_nhds hy)
    have w₁ : ContinuousAt (fderiv ℝ W) y :=
      (hW.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn.continuousAt (isOpen_ball.mem_nhds hy)
    have k₀ : ContinuousAt (fun y : Plane => W (|y.1|,y.2)) y := ContinuousAt.comp (g := W) (by rw [sy]; exact w₀) cσ.continuousAt
    have k₁ : ContinuousAt (fun y : Plane => fderiv ℝ W (|y.1|,y.2)) y :=
      ContinuousAt.comp (g := fderiv ℝ W) (by rw [sy]; exact w₁) cσ.continuousAt
    exact hG.continuous.continuousAt.comp (cσ.continuousAt.prodMk (k₀.prodMk k₁))
  have ne : NeBot (𝓝[{z : Plane | z.1 ≠ 0}] y) := by
    refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun δ hδ => ⟨(δ/2,y.2),(by positivity : δ/2 ≠ 0),?_⟩)
    rw [Prod.dist_eq,h,dist_self,Real.dist_eq,zero_sub,abs_neg,abs_of_pos (by positivity)]
    exact max_lt (by linarith) hδ
  refine tendsto_nhds_unique (c₁.tendsto.mono_left (nhdsWithin_le_nhds (s := {z : Plane | z.1 ≠ 0})))
    ((c₂.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hy),self_mem_nhdsWithin] with z hz hz'
  exact (off z hz hz').symm

/-- **Regularity of a graph with Neumann condition**: it extends to a smooth function. -/
theorem neumann_smooth (hR : 0 < R) {G : Jet → ℝ} (hG : ContDiff ℝ ∞ G) {u : Plane → ℝ} (hu : ContDiffOn ℝ 2 u (halfDisc 0 R))
    (neu : ∀ y ∈ ball (0:Plane) R, y.1 = 0 → partialIn (halfDisc 0 R) (1,0) u y = 0)
    (eq : ∀ y ∈ ball (0:Plane) R, 0 < y.1 → form (graphCoef (fderiv ℝ u y)) (D2 u y) = G (y,u y,fderiv ℝ u y)) :
    ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g (ball 0 (R/4)) ∧ EqOn g u (halfDisc 0 (R/4)) := by
  have c := even_c2 hu neu
  exact smooth_extension hR rfl ((graph_smooth_boundary hG c (even_equation hG c eq)).congr fun y hy => (ite_eq_left hy.2).symm)


end

end SteklovLean.Realization.Assembly
