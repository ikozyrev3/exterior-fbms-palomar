module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.BoundarySharpHeight
public import SteklovLean.Realization.Finite.StripJacobiField

@[expose] public section

/-!
# The boundary kernel and the sheet fields of the stacking in the plane

For the annulus with `c = 4/5` the boundary pole field has a smooth extension `wallKernel` across the
boundary, away from its pole. Its derivatives of order `n` at distance `δ ≤ 1` from the pole are at most
`C (3+|log δ|)/δⁿ`, and it satisfies the Jacobi equation up to the boundary. The same holds for finite
combinations `b υ + ∑ wⱼ P(t,θ-vⱼ)`, in particular for the sheet fields of the stacking.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open BoundaryCollar StripJacobi
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

theorem wall_pos : 0 ≤ T₀ := Real.artanh_nonneg (by norm_num)

theorem sqrt_wall : Real.sqrt (1-(4/5:ℝ)^2) = 3/5 := by
  rw [show (1:ℝ)-(4/5)^2 = (3/5)^2 by norm_num,Real.sqrt_sq (by norm_num)]

def wallKernel (z : Plane) : ℝ := field (4/5) z.1 z.2

/-- The jet bound `(3+|log δ|)/δⁿ`. -/
def sharp (δ : ℝ) (n : ℕ) : ℝ := (3+|Real.log δ|)/δ^n

theorem sharp_one {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (n : ℕ) : 1 ≤ sharp δ n := by
  unfold sharp
  rw [le_div_iff₀ (by positivity),one_mul]
  exact (pow_le_one₀ hd.le hd1).trans (by linarith [abs_nonneg (Real.log δ)])

theorem sharp_mono {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) {m n : ℕ} (h : m ≤ n) : sharp δ m ≤ sharp δ n :=
  div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_of_le_one hd.le hd1 h)

/-- **Sharp jets of the boundary kernel.** -/
theorem kernel_jets (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t θ δ : ℝ, T₀ ≤ t → 0 < δ → δ ≤ 1 →
    δ ≤ t-T₀+angleChord (θ : Real.Angle) →
    ContDiffAt ℝ ∞ wallKernel (t,θ) ∧ ‖iteratedFDeriv ℝ n wallKernel (t,θ)‖ ≤ C*sharp δ n := by
  choose C hC h using sharp_height
  obtain ⟨B,hB,hcoeff⟩ := coefficient_bound n
  have hB0 : 0 < B := by linarith
  let D := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*(4*B)*C (n-i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hC _).le
  refine ⟨4*B+(D+D),by positivity,?_⟩
  intro t θ δ ht hd hd1 hsep
  have ht0 := wall_pos.trans ht
  obtain ⟨φ,hφ,he,-⟩ := wrap hd hsep
  have hs : δ ≤ t-T₀+angleChord (φ : Real.Angle) := by rwa [he]
  refine ⟨?_,?_⟩
  · have hu := unit_of_gap (z := (Real.exp (-(t-T₀)),θ))
      (by positivity : 0 < δ^2/16) (chord_gap (sub_nonneg.mpr ht) hd hd1 hsep)
    exact field_smooth (by norm_num) (by norm_num) hu
  have heq : (fun z => wallKernel ((t,θ)+z)) = (fun z => wallKernel ((t,φ)+z)) := by
    funext z
    apply field_period
    simp only [Prod.snd_add,Real.Angle.coe_add,he]
  have hj := congrArg (fun f => iteratedFDeriv ℝ n f (0 : Plane)) heq
  rw [iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left,add_zero,add_zero] at hj
  rw [hj]
  let W := fun z : Plane => radialW z.1
  have sW : ContDiffAt ℝ ∞ W (t,φ) := by unfold W; fun_prop
  have jW (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i W (t,φ)‖ ≤ B :=
    (hcoeff (1/2) (by norm_num) t φ ht0 i hi).1
  -- the two weights are affine functions of `radialW`
  have aff (p q : ℝ) (hp : |p| ≤ 2) (hq : |q| ≤ 2) (i : ℕ) (hi : i ≤ n) :
      ContDiffAt ℝ ∞ (fun z => p • W z+q) (t,φ) ∧
        ‖iteratedFDeriv ℝ i (fun z => p • W z+q) (t,φ)‖ ≤ 4*B := by
    have s₁ : ContDiffAt ℝ ∞ (fun z => p • W z) (t,φ) := sW.const_smul p
    refine ⟨s₁.add contDiffAt_const,?_⟩
    rw [fun_iteratedFDeriv_add_apply (s₁.of_le (by simp)) contDiffAt_const,
      iteratedFDeriv_const_smul_apply' (sW.of_le (by simp))]
    refine (norm_add_le _ _).trans ?_
    have e₁ : ‖p • iteratedFDeriv ℝ i W (t,φ)‖ ≤ 2*B := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hp (jW i hi) (norm_nonneg _) (by norm_num)
    have e₂ : ‖iteratedFDeriv ℝ i (fun _ : Plane => q) (t,φ)‖ ≤ 2*B := by
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]; linarith
      · rw [iteratedFDeriv_const_of_ne hi'.ne']; simpa using (by positivity : 0 ≤ 2*B)
    linarith
  have prod (a : ℝ) (ha : -1/2 ≤ a) (f : Plane → ℝ)
      (hf : ∀ i ≤ n, ContDiffAt ℝ ∞ f (t,φ) ∧ ‖iteratedFDeriv ℝ i f (t,φ)‖ ≤ 4*B) :
      ContDiffAt ℝ ∞ (fun z => f z*heightKernel a T₀ z) (t,φ) ∧
      ‖iteratedFDeriv ℝ n (fun z => f z*heightKernel a T₀ z) (t,φ)‖ ≤ D*sharp δ n := by
    have hg := (h n a ha _ _ _ _ ht hφ hd hd1 hs).1
    refine ⟨(hf 0 (Nat.zero_le _)).1.mul hg,(iteratedFDeriv_mul_norm_bound_at _ _ _ n
      (hf 0 (Nat.zero_le _)).1 hg).trans ?_⟩
    unfold D
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hg' := (h (n-i) a ha _ _ _ _ ht hφ hd hd1 hs).2
    rw [mul_div_assoc] at hg'
    rw [mul_assoc _ (C (n-i))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf i (by simp at hi; omega)).2 (by positivity))
      (hg'.trans (mul_le_mul_of_nonneg_left (sharp_mono hd hd1 (by omega)) (hC _).le))
      (norm_nonneg _) (by positivity)
  have hm := prod (1/5) (by norm_num) (fun z => (5/6:ℝ) • W z+(-1/6)) fun i hi =>
    aff _ _ (by norm_num [abs_le]) (by norm_num [abs_le]) i hi
  have hp := prod (7/5) (by norm_num) (fun z => (-5/6:ℝ) • W z+7/6) fun i hi =>
    aff _ _ (by norm_num [abs_le]) (by norm_num [abs_le]) i hi
  have h0 := aff (-25/14) 0 (by norm_num [abs_le]) (by norm_num) n le_rfl
  have hsplit : wallKernel = fun z => ((-25/14:ℝ) • W z+0)+
      (((5/6:ℝ) • W z+(-1/6))*heightKernel (1/5) T₀ z+
        ((-5/6:ℝ) • W z+7/6)*heightKernel (7/5) T₀ z) := by
    funext z
    simp only [wallKernel,field,W,weight,sqrt_wall,heightKernel,criticality,smul_eq_mul]
    norm_num
    ring
  rw [hsplit,fun_iteratedFDeriv_add_apply (h0.1.of_le (by simp)) ((hm.1.add hp.1).of_le (by simp)),
    fun_iteratedFDeriv_add_apply (hm.1.of_le (by simp)) (hp.1.of_le (by simp))]
  have h₁ : 4*B ≤ 4*B*sharp δ n := le_mul_of_one_le_right (by positivity) (sharp_one hd hd1 n)
  have h₂ := norm_add_le (iteratedFDeriv ℝ n (fun z => (-25/14:ℝ) • W z+0) (t,φ))
    (iteratedFDeriv ℝ n (fun z => ((5/6:ℝ) • W z+(-1/6))*heightKernel (1/5) T₀ z) (t,φ)+
      iteratedFDeriv ℝ n (fun z => ((-5/6:ℝ) • W z+7/6)*heightKernel (7/5) T₀ z) (t,φ))
  have h₃ := norm_add_le
    (iteratedFDeriv ℝ n (fun z => ((5/6:ℝ) • W z+(-1/6))*heightKernel (1/5) T₀ z) (t,φ))
    (iteratedFDeriv ℝ n (fun z => ((-5/6:ℝ) • W z+7/6)*heightKernel (7/5) T₀ z) (t,φ))
  linarith [h0.2,hm.2,hp.2]

/-- The kernel is the native boundary pole field. -/
theorem kernel_native {t θ δ : ℝ} (ht : T₀ ≤ t) (hd : 0 < δ)
    (hs : δ ≤ t-T₀+angleChord (θ : Real.Angle)) (v : AddCircle (2*Real.pi)) :
    wallKernel (t,θ) = boundaryCylinderPolePullback (4/5) v t θ :=
  native_eq (by norm_num) (by norm_num) ht hd hs v

theorem jacobi_closed {f : Plane → ℝ} {t θ : ℝ} (h : ContDiffAt ℝ ∞ f (t,θ))
    (h' : ∀ᶠ r in 𝓝[>] t, cylinderJacobi (fun r y => f (r,y)) r θ = 0) : Solution t θ f :=
  ⟨h,tendsto_nhds_unique ((continuous_jacobi h).continuousWithinAt (s := Ioi t))
    (tendsto_const_nhds.congr' (h'.mono fun _ e => e.symm))⟩

/-- The Jacobi equation, up to the wall. -/
theorem kernel_solution {t θ δ : ℝ} (ht : T₀ ≤ t) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hs : δ ≤ t-T₀+angleChord (θ : Real.Angle)) : Solution t θ wallKernel := by
  obtain ⟨C,_,h⟩ := kernel_jets 0
  refine jacobi_closed (h t θ δ ht hd hd1 hs).1 ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : T₀ < r := ht.trans_lt hr
  have e : cylinderJacobi (fun r y => wallKernel (r,y)) r θ =
      cylinderJacobi (boundaryCylinderPolePullback (4/5) 0) r θ := by
    have h₁ : (fun s => wallKernel (s,θ)) =ᶠ[𝓝 r]
        fun s => boundaryCylinderPolePullback (4/5) 0 s θ := by
      filter_upwards [lt_mem_nhds hr'] with s hs
      exact field_eq (by norm_num) (by norm_num) hs 0 θ
    have h₂ : (fun y => wallKernel (r,y)) = boundaryCylinderPolePullback (4/5) 0 r :=
      funext fun y => field_eq (by norm_num) (by norm_num) hr' 0 y
    have h₃ : wallKernel (r,θ) = boundaryCylinderPolePullback (4/5) 0 r θ := h₁.eq_of_nhds
    change deriv (deriv fun s => wallKernel (s,θ)) r+deriv (deriv fun y => wallKernel (r,y)) θ+
      2/Real.cosh r^2*wallKernel (r,θ) = _
    rw [h₁.deriv.deriv_eq,h₂,h₃]
    rfl
  rw [e]
  exact boundary_pointwise (by norm_num) (by norm_num) (by norm_num [criticality]) 0 hr' θ

theorem upsilon_solution (t θ : ℝ) : Solution t θ (fun z => upsilon (4/5) z.1) := by
  refine ⟨by fun_prop,?_⟩
  have h := upsilon_equation (4/5) t
  unfold radialJacobi at h
  simpa [cylinderJacobi] using h

/-- Jets of the radial field `υ`: linear growth. -/
theorem upsilon_jets (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t θ : ℝ, 0 ≤ t →
    ‖iteratedFDeriv ℝ n (fun z : Plane => upsilon (4/5) z.1) (t,θ)‖ ≤ C*(1+t) := by
  obtain ⟨B,hB,hcoeff⟩ := coefficient_bound n
  have hB0 : 0 < B := by linarith
  let L : ℕ → ℝ := fun i => ‖iteratedFDeriv ℝ i (fun z : Plane => z.1) 0‖
  let D := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*L i*B
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => by positivity
  have T0 := wall_pos
  refine ⟨1+(2+T₀)*B+D,by positivity,?_⟩
  intro t θ ht
  let W := fun z : Plane => radialW z.1
  have sW : ContDiffAt ℝ ∞ W (t,θ) := by unfold W; fun_prop
  have jW (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i W (t,θ)‖ ≤ B :=
    (hcoeff (1/2) (by norm_num) t θ ht i hi).1
  let V := fun z : Plane => (z.1-t)*W z
  have sV : ContDiffAt ℝ ∞ V (t,θ) := by unfold V W; fun_prop
  have jV : ‖iteratedFDeriv ℝ n V (t,θ)‖ ≤ D := by
    refine (iteratedFDeriv_mul_norm_bound_at (fun z : Plane => z.1-t) W _ n (by fun_prop) sW).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    have e : ‖iteratedFDeriv ℝ i (fun z : Plane => z.1-t) (t,θ)‖ = L i := by
      have h : (fun z : Plane => ((t,θ)+z).1-t) = fun z => z.1 := by funext z; simp
      have := congrArg (fun f => iteratedFDeriv ℝ i f (0:Plane)) h
      rw [iteratedFDeriv_comp_add_left (f := fun z : Plane => z.1-t),add_zero] at this
      rw [this]
    rw [e]
    exact mul_le_mul_of_nonneg_left (jW _ (by omega)) (by positivity)
  let a := 8/5+7/25*(t-T₀)
  have ha : |a| ≤ (2+T₀)*(1+t) := by
    have : 0 ≤ T₀*t := by positivity
    rw [abs_le]; constructor <;> simp only [a] <;> linarith
  have e : (fun z : Plane => upsilon (4/5) z.1) = fun z => (-7/25:ℝ)+(a • W z+(7/25:ℝ) • V z) := by
    funext z
    simp only [upsilon,criticality,a,V,W,smul_eq_mul]
    ring
  have s₁ : ContDiffAt ℝ ∞ (fun z => a • W z) (t,θ) := sW.const_smul a
  have s₂ : ContDiffAt ℝ ∞ (fun z => (7/25:ℝ) • V z) (t,θ) := sV.const_smul _
  rw [e,fun_iteratedFDeriv_add_apply contDiffAt_const ((s₁.add s₂).of_le (by simp)),
    fun_iteratedFDeriv_add_apply (s₁.of_le (by simp)) (s₂.of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (sW.of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (sV.of_le (by simp))]
  have b₀ : ‖iteratedFDeriv ℝ n (fun _ : Plane => (-7/25:ℝ)) (t,θ)‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h,norm_iteratedFDeriv_zero]; norm_num [abs_le]
    · rw [iteratedFDeriv_const_of_ne h.ne']; simp
  have b₁ : ‖a • iteratedFDeriv ℝ n W (t,θ)‖ ≤ (2+T₀)*(1+t)*B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ha (jW n le_rfl) (norm_nonneg _) (by positivity)
  have b₂ : ‖(7/25:ℝ) • iteratedFDeriv ℝ n V (t,θ)‖ ≤ D := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans jV
  have b₃ := norm_add_le (iteratedFDeriv ℝ n (fun _ : Plane => (-7/25:ℝ)) (t,θ))
    (a • iteratedFDeriv ℝ n W (t,θ)+(7/25:ℝ) • iteratedFDeriv ℝ n V (t,θ))
  have b₄ := norm_add_le (a • iteratedFDeriv ℝ n W (t,θ)) ((7/25:ℝ) • iteratedFDeriv ℝ n V (t,θ))
  have b₅ : 0 ≤ (1+D)*t := by positivity
  linarith

/-- The field `b υ + ∑ wⱼ P(t,θ-vⱼ)` in the plane. -/
def wallField {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) (x : Plane) : ℝ :=
  b*upsilon (4/5) x.1+∑ j, w j*wallKernel (x.1,-v j+x.2)

/-- The points at distance at least `δ` from the poles, measured by height and chord. -/
def wallRegion {J : Type} (v : J → ℝ) (δ : ℝ) : Set Plane :=
  {x | T₀ ≤ x.1 ∧ ∀ j, δ ≤ x.1-T₀+angleChord ((-v j+x.2 : ℝ) : Real.Angle)}

theorem wallField_solution {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) {δ : ℝ} (hd : 0 < δ)
    (hd1 : δ ≤ 1) {x : Plane} (hx : x ∈ wallRegion v δ) : Solution x.1 x.2 (wallField b v w) := by
  have h₁ : Solution x.1 x.2 (fun z => b*upsilon (4/5) z.1) := by
    have := weighted_shift (t := x.1) (θ := x.2) b 0 (upsilon_solution x.1 (0+x.2))
    exact this
  exact add h₁ (sum _ fun j => weighted_shift (w j) (-v j) (kernel_solution hx.1 hd hd1 (hx.2 j)))

theorem wallField_jets (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ)
    {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ x ∈ wallRegion v δ, ContDiffAt ℝ ∞ (wallField b v w) x ∧
      ‖iteratedFDeriv ℝ n (wallField b v w) x‖ ≤ C*(|b| *(1+x.1)+∑ j, |w j|)*sharp δ n := by
  obtain ⟨C₁,h₁,k₁⟩ := kernel_jets n
  obtain ⟨C₂,h₂,k₂⟩ := upsilon_jets n
  refine ⟨C₁+C₂,by positivity,?_⟩
  intro J _ b v w δ hd hd1 x hx
  refine ⟨(wallField_solution b v w hd hd1 hx).1,?_⟩
  have x0 : 0 ≤ x.1 := wall_pos.trans hx.1
  have one := sharp_one hd hd1 n
  have term (j : J) : ContDiffAt ℝ ∞ (fun z : Plane => w j*wallKernel (z.1,-v j+z.2)) x ∧
      ‖iteratedFDeriv ℝ n (fun z : Plane => w j*wallKernel (z.1,-v j+z.2)) x‖ ≤
        |w j| *(C₁*sharp δ n) := by
    obtain ⟨s,b⟩ := k₁ x.1 (-v j+x.2) δ hx.1 hd hd1 (hx.2 j)
    have e : (fun z : Plane => wallKernel (z.1,-v j+z.2)) = fun z => wallKernel ((0,-v j)+z) := by
      funext z; congr 1; ext <;> simp
    have ex : ((0,-v j) : Plane)+x = (x.1,-v j+x.2) := by ext <;> simp
    have s' : ContDiffAt ℝ ∞ (fun z : Plane => wallKernel (z.1,-v j+z.2)) x :=
      ContDiffAt.comp x (g := wallKernel) (f := fun z : Plane => (z.1,-v j+z.2)) s (by fun_prop)
    refine ⟨contDiffAt_const.mul s',?_⟩
    change ‖iteratedFDeriv ℝ n (fun z : Plane => w j • wallKernel (z.1,-v j+z.2)) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (s'.of_le (by simp)),norm_smul,Real.norm_eq_abs,e,
      iteratedFDeriv_comp_add_left,ex]
    exact mul_le_mul_of_nonneg_left b (abs_nonneg _)
  have total (s : Finset J) :
      ContDiffAt ℝ ∞ (fun z : Plane => ∑ j ∈ s, w j*wallKernel (z.1,-v j+z.2)) x ∧
      ‖iteratedFDeriv ℝ n (fun z : Plane => ∑ j ∈ s, w j*wallKernel (z.1,-v j+z.2)) x‖ ≤
        (∑ j ∈ s, |w j|)*(C₁*sharp δ n) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,zero_mul]
      refine ⟨contDiffAt_const,?_⟩
      rw [show (fun _ : Plane => (0:ℝ)) = 0 from rfl]; simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(term i).1.add ih.1,?_⟩
      rw [fun_iteratedFDeriv_add_apply ((term i).1.of_le (by simp)) (ih.1.of_le (by simp)),add_mul]
      exact (norm_add_le _ _).trans (add_le_add (term i).2 ih.2)
  have s₁ : ContDiffAt ℝ ∞ (fun z : Plane => upsilon (4/5) z.1) x := by fun_prop
  have s₂ : ContDiffAt ℝ ∞ (fun z : Plane => b • upsilon (4/5) z.1) x := s₁.const_smul b
  obtain ⟨s₃,b₃⟩ := total Finset.univ
  change ‖iteratedFDeriv ℝ n (fun z : Plane => b • upsilon (4/5) z.1+
    ∑ j, w j*wallKernel (z.1,-v j+z.2)) x‖ ≤ _
  rw [fun_iteratedFDeriv_add_apply (s₂.of_le (by simp)) (s₃.of_le (by simp)),
    iteratedFDeriv_const_smul_apply' (s₁.of_le (by simp))]
  refine (norm_add_le _ _).trans ?_
  have b₁ : ‖b • iteratedFDeriv ℝ n (fun z : Plane => upsilon (4/5) z.1) x‖ ≤
      |b| *(C₂*(1+x.1)) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (k₂ x.1 x.2 x0) (abs_nonneg _)
  have p₀ : 0 ≤ |b| *(1+x.1) := by positivity
  have p₁ : |b| *(C₂*(1+x.1)) ≤ C₂*(|b| *(1+x.1))*sharp δ n := by
    rw [show |b| *(C₂*(1+x.1)) = C₂*(|b| *(1+x.1)) by ring]
    exact le_mul_of_one_le_right (by positivity) one
  have p₂ : 0 ≤ ∑ j, |w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have p₃ : 0 ≤ C₁*(|b| *(1+x.1))*sharp δ n := by positivity
  have p₄ : 0 ≤ C₂*(∑ j, |w j|)*sharp δ n := by positivity
  linarith

end SteklovLean.Realization.Finite.StackOuter
