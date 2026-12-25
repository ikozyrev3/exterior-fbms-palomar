module

public import SteklovLean.Realization.Finite.BridgeWeightedSelfUniform
public import SteklovLean.Realization.Finite.ExactFullRegularPartChart

@[expose] public section

noncomputable section
open Set Filter
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale

/-- Transfer the uniform self-pole estimate to the native selected-pole
chart, centered at any real lift of the actual source angle. -/
theorem selected_full_chart_weighted_uniform_taylor
    {I J : Type*} [Fintype I] [Fintype J] (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ (A : FiniteDoublingData (realizationCriticalParameter d) I J) (i : I)
        (α τ x θ R : ℝ), (A.fullPole i).1.2 = (α : AddCircle (2*Real.pi)) →
        0 ≤ τ → 0 ≤ A.fullWeight i →
        let xp := ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d
        |x| ≤ M → |xp| ≤ M → |x-xp| ≤ R → |θ| ≤ R → R ≤ 1 →
        let f := fun y : ℝ × ℝ => τ*finiteDoublingSelectedFullPoleRegularPartChartLift d A i y
        DifferentiableAt ℝ f (xp,α) ∧
        |f (x,α+θ)-f (xp,α)-fderiv ℝ f (xp,α) (x-xp,θ)| ≤
          C*(τ*A.fullWeight i)*R^2*(2+Real.log (2/R)) := by
  obtain ⟨C,hC,hbound⟩ := weighted_interior_regular_critical_uniform_taylor M hM
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hb hg hd hdhalf A i α τ x θ R hα hτ hw xp hx hxp hdist hθ hR f
  change 0 < d at hd
  let H := realizationCriticalHeight d
  let c := realizationCriticalParameter d
  let s : ℝ := ((A.fullPole i).1.1 : ℝ)
  let k : ℝ × ℝ := (H,-α)
  let v : ℝ × ℝ := (x-xp,θ)
  let p : ℝ × ℝ := (xp,α)
  let q : ℝ × ℝ := (x,α+θ)
  let raw : ℝ × ℝ → ℝ := fun y => τ*A.fullWeight i*interiorPoleRegularPartLift c s y
  let g : ℝ × ℝ → ℝ := fun y => raw (y+k)
  have hs : H+xp = s := by dsimp [H,xp,s]; ring
  have hp : p+k = (s,0) := by ext <;> simp [p,k,← hs,add_comm]
  have hq : q+k = (H+x,θ) := by ext <;> simp [q,k] <;> ring
  have hc := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd,by linarith⟩
  have hcrit : criticality c ≠ 0 := by
    dsimp [c]; rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]; exact hd.ne'
  have hsource : Real.artanh c < s := by have hh := (hg xp hxp).1; dsimp [c,H] at *; linarith
  have hraw : DifferentiableAt ℝ raw (s,0) := by
    dsimp [raw]
    exact (contDiffAt_const.mul (interiorPoleRegularPartLift_contDiffAt_one hc.1 hc.2 hcrit hsource)).differentiableAt (by norm_num)
  have hmap : HasFDerivAt (fun y : ℝ × ℝ => y+k) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
    simpa using (hasFDerivAt_id p).add_const k
  have hgder : fderiv ℝ g p v = fderiv ℝ raw (s,0) v := by
    have hcomp := (show HasFDerivAt raw (fderiv ℝ raw (s,0)) (p+k) from by rw [hp]; exact hraw.hasFDerivAt).comp p hmap
    have he : fderiv ℝ g p = (fderiv ℝ raw (s,0)).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := hcomp.fderiv
    rw [he]; simp
  have hαcast : (α : Real.Angle) = finitePoleCircleAngle (A.fullPole i).1.2 := by
    change (α : AddCircle (2*Real.pi)) = (A.fullPole i).1.2
    exact hα.symm
  have hvalue (y : ℝ × ℝ) (hyfar : Real.artanh c ≤ H+y.1) (hyθ : |y.2-α| < Real.pi) : f y = g y := by
    have hangle : Real.Angle.toReal ((y.2 : Real.Angle)-finitePoleCircleAngle (A.fullPole i).1.2) = y.2-α := by
      rw [← hαcast, ← Real.Angle.coe_sub]
      exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp hyθ).1,(abs_lt.mp hyθ).2.le⟩
    dsimp [f,finiteDoublingSelectedFullPoleRegularPartChartLift]
    rw [dif_pos hyfar,interiorCylinderPoleRegularPart_eq_lift]
    change τ * (A.fullWeight i * interiorPoleRegularPartLift c s
      (H+y.1, Real.Angle.toReal ((y.2 : Real.Angle)-finitePoleCircleAngle (A.fullPole i).1.2))) =
      τ*A.fullWeight i*interiorPoleRegularPartLift c s (y+k)
    rw [hangle]
    have hk : y+k = (H+y.1,y.2-α) := by ext <;> simp [k] <;> ring
    rw [hk]
    ring
  have hfarP : Real.artanh c < H+xp := by have hh := (hg xp hxp).1; dsimp [c,H] at *; linarith
  have hfarQ : Real.artanh c ≤ H+x := by have hh := (hg x hx).1; dsimp [c,H] at *; linarith
  have hθpi : |θ| < Real.pi := by linarith [Real.pi_gt_three]
  have hlocal : f =ᶠ[𝓝 p] g := by
    have hopen : IsOpen {y : ℝ × ℝ | Real.artanh c < H+y.1 ∧ |y.2-α| < Real.pi} := by
      exact (isOpen_lt continuous_const (continuous_const.add continuous_fst)).inter
        (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)
    have hmem : p ∈ {y : ℝ × ℝ | Real.artanh c < H+y.1 ∧ |y.2-α| < Real.pi} := by
      simp only [Set.mem_setOf_eq,p,Prod.fst,Prod.snd,sub_self,abs_zero]
      exact ⟨hfarP,Real.pi_pos⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact hvalue y hy.1.le hy.2
  have hgdiff : DifferentiableAt ℝ g p := by
    have hh : DifferentiableAt ℝ raw (p+k) := by rw [hp]; exact hraw
    change DifferentiableAt ℝ (raw ∘ (fun y : ℝ × ℝ => y+k)) p
    exact hh.comp p hmap.differentiableAt
  have hfdiff : DifferentiableAt ℝ f p := hgdiff.congr_of_eventuallyEq hlocal
  refine ⟨hfdiff,?_⟩
  have hfq : f q = g q := hvalue q hfarQ (by simpa [q] using hθpi)
  have hfp : f p = g p := hlocal.eq_of_nhds
  have hfder : fderiv ℝ f p = fderiv ℝ g p := hlocal.fderiv_eq
  have hh := hb x xp θ R τ (A.fullWeight i) hx hxp hdist hθ hR hτ hw
  change |(τ*A.fullWeight i*interiorPoleRegularPartLift c (H+xp) (H+x,θ)) -
    (τ*A.fullWeight i*interiorPoleRegularPartLift c (H+xp) (H+xp,0)) -
    fderiv ℝ (fun y : ℝ × ℝ => τ*A.fullWeight i*interiorPoleRegularPartLift c (H+xp) y)
      (H+xp,0) (H+x-(H+xp),θ)| ≤ _ at hh
  rw [hs] at hh
  change |raw (H+x,θ)-raw (s,0)-fderiv ℝ raw (s,0) (H+x-s,θ)| ≤ _ at hh
  have hv : (H+x-s,θ) = v := by ext <;> simp [v,← hs] <;> ring
  rw [hv] at hh
  change |f q-f p-fderiv ℝ f p v| ≤ _
  rw [hfq,hfp,hfder,hgder]
  simpa [g,hq,hp] using hh

end SteklovLean.Realization.Finite.BridgeScale


