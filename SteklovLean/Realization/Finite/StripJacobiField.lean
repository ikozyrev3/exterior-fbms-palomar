module

public import SteklovLean.Realization.Finite.StripJacobiPoles
public import SteklovLean.Realization.Finite.WholeStripField

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StripJacobi
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

def Solution (t θ : ℝ) (f : Plane → ℝ) : Prop :=
  ContDiffAt ℝ ∞ f (t,θ) ∧ cylinderJacobi (fun r y => f (r,y)) t θ = 0

variable {t θ : ℝ} {f g : Plane → ℝ}

theorem second_eq_iter (u : ℝ → ℝ) : deriv (deriv u) = iteratedDeriv 2 u := by
  rw [iteratedDeriv_succ,iteratedDeriv_one]

theorem slices (h : Solution t θ f) :
    ContDiffAt ℝ 2 (fun r => f (r,θ)) t ∧ ContDiffAt ℝ 2 (fun y => f (t,y)) θ :=
  ⟨(h.1.comp t (f := fun r => (r,θ)) (by fun_prop)).of_le (by simp),
   (h.1.comp θ (f := fun y => (t,y)) (by fun_prop)).of_le (by simp)⟩

theorem add (hf : Solution t θ f) (hg : Solution t θ g) :
    Solution t θ (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1,?_⟩
  have hr := iteratedDeriv_add (slices hf).1 (slices hg).1
  have ha := iteratedDeriv_add (slices hf).2 (slices hg).2
  have h := hf.2
  have k := hg.2
  simp only [cylinderJacobi,second_eq_iter,Pi.add_def] at h k hr ha ⊢
  rw [hr,ha]
  linarith

theorem weighted_shift (a b : ℝ) (hf : Solution t (b+θ) f) :
    Solution t θ (fun z => a * f (z.1,b+z.2)) := by
  refine ⟨contDiffAt_const.mul (hf.1.comp (t,θ) (f := fun z : Plane => (z.1,b+z.2))
    (by fun_prop)),?_⟩
  have h := hf.2
  simp only [cylinderJacobi,second_eq_iter,iteratedDeriv_const_mul_field] at h ⊢
  rw [iteratedDeriv_comp_const_add 2 (fun y => f (t,y)) b]
  convert congrArg (a * ·) h using 1 <;> ring

theorem sum {I : Type*} [Fintype I] (u : I → Plane → ℝ)
    (h : ∀ i, Solution t θ (u i)) :
    Solution t θ (fun z => ∑ i, u i z) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffAt_const,by simp [cylinderJacobi]⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i) ih

variable {I J : Type*} [Fintype I] [Fintype J]

def superposition (d : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (z : Plane) : ℝ :=
  let c := realizationCriticalParameter d
  A.background / d * upsilon c z.1 +
    (∑ j, A.boundaryWeight j * boundaryCylinderPolePullback c (A.boundaryAngle j) z.1
      (-Real.Angle.toReal (A.boundaryAngle j)+z.2)) +
    ∑ i, A.fullWeight i * interiorCylinderPolePullback c (A.fullPole i) z.1
      (-Real.Angle.toReal (A.fullPole i).1.2+z.2)

theorem superposition_solution :
    ∀ᶠ d : ℝ in 𝓝[>] 0, let c := realizationCriticalParameter d;
      ∀ A : FiniteDoublingData c I J,
      (∀ i, realizationCriticalHeight d-1 ≤ ((A.fullPole i).1.1 : ℝ)) →
      ∀ t θ : ℝ, Real.artanh c < t →
      (∀ i, t ≠ ((A.fullPole i).1.1 : ℝ) ∨ (θ : AddCircle (2*Real.pi)) ≠ (A.fullPole i).1.2) →
      Solution t θ (superposition d A) := by
  filter_upwards [interior_smooth,interior_pointwise,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with d hu hj hd hd1
  intro c A hs t θ ht hn
  change 0 < d at hd
  change d < 1/2 at hd1
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hcrit : criticality c ≠ 0 := by
    rw [show criticality c = d from realizationCriticalParameter_criticality (by linarith)]
    exact hd.ne'
  unfold superposition
  refine add (add ?_ (sum _ ?_)) (sum _ ?_)
  · apply weighted_shift (f := fun z => upsilon c z.1) _ 0
    refine ⟨by fun_prop,?_⟩
    simpa [cylinderJacobi,radialJacobi] using upsilon_equation c t
  · intro j
    let v := A.boundaryAngle j
    apply weighted_shift (f := fun z => boundaryCylinderPolePullback c v z.1 z.2)
    exact ⟨boundary_smooth hc.1 hc.2 v ht,boundary_pointwise hc.1 hc.2 hcrit v ht _⟩
  · intro i
    let p := A.fullPole i
    apply weighted_shift (f := fun z => interiorCylinderPolePullback c p z.1 z.2)
    have h : t ≠ (p.1.1 : ℝ) ∨ ((-Real.Angle.toReal p.1.2 + θ : ℝ) : AddCircle (2*Real.pi)) ≠ 0 := by
      refine (hn i).imp_right fun ha he => ha ?_
      rw [← LowerStrip.angle p.1.2 θ,he,add_zero]
    exact ⟨hu p (hs i) t _ ht h,hj p (hs i) t _ ht h⟩

def translated (d : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (z : Plane) := WholeStrip.extension d A ((-realizationCriticalHeight d,0)+z)

theorem translated_eq {d : ℝ} (hd : 0 < d) (hd1 : d < 1/2)
    (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (hA : ∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1)
    (ht : Real.artanh (realizationCriticalParameter d) < t) :
    translated d A (t,θ) = superposition d A (t,θ) := by
  let T := realizationCriticalHeight d
  have he : T + ((-T,(0:ℝ))+(t,θ)).1 = t := by simp
  have hh : Real.artanh (realizationCriticalParameter d) < T + ((-T,(0:ℝ))+(t,θ)).1 :=
    he.symm ▸ ht
  rw [translated,WholeStrip.overlap hd hd1 A hA _ hh,finiteDoublingNormalizedFieldChartLift,
    WholeStrip.target _ hh.le]
  simp only [normalizedFiniteDoublingField,superposition,Prod.fst_add,Prod.snd_add,zero_add,
    T,add_neg_cancel_left,boundaryCylinderPolePullback,interiorCylinderPolePullback,
    dite_eq_left ht.le,LowerStrip.angle]

theorem translated_solution :
    ∀ᶠ d : ℝ in 𝓝[>] 0, let c := realizationCriticalParameter d;
      ∀ A : FiniteDoublingData c I J,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      ∀ t θ : ℝ, Real.artanh c < t →
      (∀ i, t ≠ ((A.fullPole i).1.1 : ℝ) ∨ (θ : AddCircle (2*Real.pi)) ≠ (A.fullPole i).1.2) →
      Solution t θ (translated d A) := by
  filter_upwards [superposition_solution (I := I) (J := J),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with d hu hd hd1
  intro c A hA t θ ht hn
  have h := hu A (fun i => by linarith [(abs_le.mp (hA i)).1]) t θ ht hn
  have he : translated d A =ᶠ[𝓝 (t,θ)] superposition d A := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with y hy
    exact translated_eq hd hd1 A hA hy
  refine ⟨h.1.congr_of_eventuallyEq he,?_⟩
  have hr : (fun r => translated d A (r,θ)) =ᶠ[𝓝 t] fun r => superposition d A (r,θ) :=
    he.comp_tendsto (show Tendsto (fun r => (r,θ)) (𝓝 t) (𝓝 (t,θ)) from
      tendsto_id.prodMk_nhds tendsto_const_nhds)
  have ha : (fun y => translated d A (t,y)) =ᶠ[𝓝 θ] fun y => superposition d A (t,y) :=
    he.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
  simp only [cylinderJacobi,second_eq_iter,hr.iteratedDeriv_eq,ha.iteratedDeriv_eq,he.eq_of_nhds]
  simpa only [cylinderJacobi,second_eq_iter] using h.2

theorem op_eq_two {u : Plane → ℝ} {s : Set Plane} (hs : IsOpen s) (hu : ContDiffOn ℝ 2 u s) {t θ : ℝ} (hx : (t,θ) ∈ s) :
    op u (t,θ) = cylinderJacobi (fun x y => u (x,y)) t θ := by
  have hd (x : Plane) (h : x ∈ s) :=
    (hu.contDiffAt (hs.mem_nhds h)).differentiableAt (by simp)
  have hD (v : Plane) := (((hu.fderiv_of_isOpen hs (m := 1) (by norm_num)).clm_apply
    (contDiffOn_const (c := v))).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
  have ht (x : ℝ) := (hasDerivAt_id' x).prodMk (hasDerivAt_const x θ)
  have ha (y : ℝ) := (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  have h1 : deriv (fun x => u (x,θ)) =ᶠ[𝓝 t] fun x => fderiv ℝ u (x,θ) (1,0) := by
    filter_upwards [(ht t).continuousAt (hs.mem_nhds hx)] with x h
    exact ((hd _ h).hasFDerivAt.comp_hasDerivAt x (ht x)).deriv
  have h2 : deriv (fun y => u (t,y)) =ᶠ[𝓝 θ] fun y => fderiv ℝ u (t,y) (0,1) := by
    filter_upwards [(ha θ).continuousAt (hs.mem_nhds hx)] with y h
    exact ((hd _ h).hasFDerivAt.comp_hasDerivAt y (ha y)).deriv
  unfold cylinderJacobi op
  rw [h1.deriv_eq,h2.deriv_eq]
  exact congrArg (fun a => a + (2 / Real.cosh t ^ 2)*u (t,θ))
    (congrArg₂ (· + ·) ((hD (1,0)).hasFDerivAt.comp_hasDerivAt t (ht t)).deriv.symm
      ((hD (0,1)).hasFDerivAt.comp_hasDerivAt θ (ha θ)).deriv.symm)

theorem continuous_jacobi (h : ContDiffAt ℝ ∞ f (t,θ)) :
    ContinuousAt (fun x => cylinderJacobi (fun r y => f (r,y)) x θ) t := by
  have h2 : ContDiffAt ℝ 2 f (t,θ) := h.of_le (by simp)
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp (h2.eventually (by simp))
  have hf : ContDiffOn ℝ 2 f s := fun x hh => (show ContDiffAt ℝ 2 f x from hs hh).contDiffWithinAt
  have hc (v : Plane) : ContinuousAt (second v f) (t,θ) := by
    have hd : ContDiffAt ℝ 1 (fderiv ℝ f) (t,θ) := h2.fderiv_right (by norm_num)
    have hh := hd.clm_apply (contDiffAt_const (c := v))
    exact ((hh.fderiv_right (m := 0) (by norm_num)).clm_apply
      (contDiffAt_const (c := v))).continuousAt
  have hh : ContinuousAt (op f) (t,θ) := by
    unfold op
    refine ((hc _).add (hc _)).add (ContinuousAt.mul ?_ h.continuousAt)
    fun_prop (disch := positivity)
  apply (hh.comp (f := fun x => (x,θ)) (by fun_prop : ContinuousAt (fun x => (x,θ)) t)).congr
  filter_upwards [(show ContinuousAt (fun x => (x,θ)) t by fun_prop)
    (ho.mem_nhds hx)] with x hxs
  exact op_eq_two ho hf hxs

/-- A right-hand limit handles the boundary of the half-cylinder. Finiteness
allows the approach to avoid all source heights, even when several coincide. -/
theorem translated_closed :
    ∀ᶠ d : ℝ in 𝓝[>] 0, let c := realizationCriticalParameter d;
      ∀ A : FiniteDoublingData c I J,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      ∀ t θ : ℝ, Real.artanh c ≤ t →
      let u := translated d A
      ContDiffAt ℝ ∞ u (t,θ) →
      deriv (deriv (fun x => u (x,θ))) t + deriv (deriv (fun y => u (t,y))) θ +
        2*u (t,θ)*(Real.cosh t)⁻¹ ^ 2 = 0 := by
  filter_upwards [translated_solution (I := I) (J := J)] with d hd
  intro c A hA t θ ht u hu
  have hsep : ∀ᶠ r in 𝓝[>] t, ∀ i, r ≠ ((A.fullPole i).1.1 : ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases he : t = ((A.fullPole i).1.1 : ℝ)
    · rw [← he]
      exact eventually_mem_nhdsWithin.mono fun _ h => (show t < _ from h).ne'
    exact mem_nhdsWithin_of_mem_nhds (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds he)
  have hz : (fun r => cylinderJacobi (fun x y => u (x,y)) r θ) =ᶠ[𝓝[>] t] fun _ => 0 := by
    filter_upwards [hsep,self_mem_nhdsWithin] with r hr h
    exact (hd A hA r θ (ht.trans_lt h) (fun i => Or.inl (hr i))).2
  have he := tendsto_nhds_unique ((continuous_jacobi hu).continuousWithinAt
    (s := Ioi t)) (tendsto_const_nhds.congr' hz.symm)
  unfold cylinderJacobi at he
  convert he using 1
  ring


