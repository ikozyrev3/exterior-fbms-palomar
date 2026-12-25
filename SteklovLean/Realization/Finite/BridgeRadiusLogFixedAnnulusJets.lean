module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.ODE.ExistUnique
public import SteklovLean.Realization.Finite.BridgeProjectionBilipschitz
public import SteklovLean.Realization.Finite.PhysicalRadiusLogarithm

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ScaledHolder
end SteklovLean.Realization.Finite.ScaledHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

/-- Away from the pole, all derivatives of the exact physical logarithmic
correction are bounded uniformly over every source height. The constant is
allowed to depend on the fixed inner radius. -/
theorem physical_radius_log_fixed_annulus_uniform_jets :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℝ, 0 < η → η ≤ δ → ∀ n : ℕ,
      ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, ∀ h : ℝ × ℝ,
        η ≤ ‖h‖ → ‖h‖ ≤ δ →
        ContDiffAt ℝ ∞ (fun x => Real.log (1+physicalRadiusLogIncrement t x)/2-
          Real.tanh t/2*x.1) h ∧
        ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun x => Real.log (1+physicalRadiusLogIncrement t x)/2-
          Real.tanh t/2*x.1) h‖ ≤ B := by
  obtain ⟨δ₀,hδ₀,_,hbilip⟩ := physicalRadiusNormalizedCoordinates_uniform_bilipschitz
  let δ := δ₀/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₀le : δ ≤ δ₀ := by dsimp [δ]; linarith
  have hPbound (u : ℝ) (hu : u ∈ Icc (-1) 1) (h : ℝ × ℝ) (hh : ‖h‖ ≤ δ) :
      (1/2:ℝ)*‖h‖ ≤ ‖radiusProjectionParameter u h‖ := by
    let V : Set ℝ := {v | (1/2:ℝ)*‖h‖ ≤ ‖radiusProjectionParameter v h‖}
    have hcont : Continuous (fun v : ℝ => radiusProjectionParameter v h) := by
      unfold radiusProjectionParameter
      fun_prop
    have hclosed : IsClosed V := isClosed_le continuous_const hcont.norm
    have hsub : Ioo (-1:ℝ) 1 ⊆ V := by
      intro v hv
      have ht : Real.tanh (Real.artanh v) = v := Real.tanh_artanh hv
      have hhmem : h ∈ Metric.closedBall (0:ℝ × ℝ) δ₀ := by
        simpa [Metric.mem_closedBall,dist_zero_right] using hh.trans hδ₀le
      have hzmem : (0:ℝ × ℝ) ∈ Metric.closedBall 0 δ₀ := by simp [hδ₀.le]
      have hb := ((hbilip (Real.artanh v)).1 h hhmem 0 hzmem).1
      have hz : physicalRadiusNormalizedCoordinates (Real.artanh v) (0:ℝ × ℝ) = 0 := by
        change physicalRadiusNormalizedCoordinates (Real.artanh v) (0,0) = (0,0)
        exact physicalRadiusNormalizedCoordinates_zero _
      rw [hz,sub_zero,sub_zero,← radiusProjectionParameter_tanh,ht] at hb
      exact hb
    have hclosure : Icc (-1:ℝ) 1 ⊆ V := by
      rw [← closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
      exact hclosed.closure_subset_iff.mpr hsub
    exact hclosure hu
  refine ⟨δ,hδ,?_⟩
  intro η hη hηδ n
  let H : Set (ℝ × ℝ) := {h | ‖h‖ ≤ δ ∧ η ≤ ‖h‖}
  let K : Set (ℝ × (ℝ × ℝ)) := Icc (-1) 1 ×ˢ H
  have hH : IsCompact H := by
    have he : H = Metric.closedBall (0:ℝ × ℝ) δ ∩ {h | η ≤ ‖h‖} := by
      ext h
      simp [H,Metric.mem_closedBall,dist_zero_right]
    rw [he]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hK : IsCompact K := isCompact_Icc.prod hH
  let f : ℝ × (ℝ × ℝ) → ℝ := fun z =>
    Real.log (((radiusProjectionParameter z.1 z.2).1^2+(radiusProjectionParameter z.1 z.2).2^2)/
      (z.2.1^2+z.2.2^2))/2-z.1/2*z.2.1
  have hf (z : ℝ × (ℝ × ℝ)) (hz : z ∈ K) : ContDiffAt ℝ ∞ f z := by
    have hn : 0 < ‖z.2‖ := lt_of_lt_of_le hη hz.2.2
    have hne : z.2 ≠ (0,0) := by
      intro he
      have : ‖z.2‖ = 0 := by rw [he]; change ‖(0:ℝ × ℝ)‖ = 0; exact norm_zero
      linarith
    have hd : 0 < z.2.1^2+z.2.2^2 := by
      rw [← physicalRadiusFlatDisplacement_sq]
      exact sq_pos_of_pos (physicalRadiusFlatDisplacement_pos hne)
    have hlow := hPbound z.1 hz.1 z.2 hz.2.1
    have hpne : radiusProjectionParameter z.1 z.2 ≠ (0,0) := by
      intro he
      rw [he] at hlow
      have hn0 : ‖((0,0):ℝ × ℝ)‖ = 0 := by change ‖(0:ℝ × ℝ)‖ = 0; exact norm_zero
      rw [hn0] at hlow
      linarith
    have hp : 0 < (radiusProjectionParameter z.1 z.2).1^2+
        (radiusProjectionParameter z.1 z.2).2^2 := by
      rw [← physicalRadiusFlatDisplacement_sq]
      exact sq_pos_of_pos (physicalRadiusFlatDisplacement_pos hpne)
    have hden : z.2.1^2+z.2.2^2 ≠ 0 := hd.ne'
    have hratio : ((radiusProjectionParameter z.1 z.2).1^2+
        (radiusProjectionParameter z.1 z.2).2^2)/(z.2.1^2+z.2.2^2) ≠ 0 :=
      (div_pos hp hd).ne'
    dsimp [f]
    unfold radiusProjectionParameter at *
    fun_prop (disch := assumption)
  obtain ⟨B,hB,hbound⟩ := BoundaryCollar.compact_bounds hK hf n
  refine ⟨B,hB,?_⟩
  intro t h hlow hhigh
  let u := Real.tanh t
  have hu : |u| ≤ 1 := (Real.abs_tanh_lt_one t).le
  have hk : (u,h) ∈ K := ⟨abs_le.mp hu,⟨hhigh,hlow⟩⟩
  have hslice : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => f (u,x)) h :=
    (hf (u,h) hk).comp h (by fun_prop)
  have heq (x : ℝ × ℝ) (hx : x ≠ 0) :
      f (u,x) = Real.log (1+physicalRadiusLogIncrement t x)/2-Real.tanh t/2*x.1 := by
    have hx' : x ≠ (0,0) := by rw [show ((0,0):ℝ × ℝ) = 0 from rfl]; exact hx
    have hd : x.1^2+x.2^2 ≠ 0 := by
      rw [← physicalRadiusFlatDisplacement_sq]
      exact (sq_pos_of_pos (physicalRadiusFlatDisplacement_pos hx')).ne'
    have hratio : 1+physicalRadiusLogIncrement t x =
        ((physicalRadiusNormalizedCoordinates t x).1^2+(physicalRadiusNormalizedCoordinates t x).2^2)/
          (x.1^2+x.2^2) := by
      unfold physicalRadiusLogIncrement physicalRadiusRelativeError
      rw [physicalRadiusFlatDisplacement_sq]
      field_simp [hd]
      ring
    dsimp [f,u]
    rw [radiusProjectionParameter_tanh,← hratio]
  have hnonzero : h ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hη hlow)
  have hEq : (fun x : ℝ × ℝ => f (u,x)) =ᶠ[𝓝 h]
      (fun x => Real.log (1+physicalRadiusLogIncrement t x)/2-Real.tanh t/2*x.1) := by
    filter_upwards [eventually_ne_nhds hnonzero] with x hx
    exact heq x hx
  refine ⟨hslice.congr_of_eventuallyEq hEq.symm,?_⟩
  intro j hj
  have hh := parameterSlice_iteratedFDeriv_norm_le u h j (hf (u,h) hk)
  have hderiv : iteratedFDeriv ℝ j (fun x : ℝ × ℝ => f (u,x)) h =
      iteratedFDeriv ℝ j (fun x => Real.log (1+physicalRadiusLogIncrement t x)/2-
        Real.tanh t/2*x.1) h := (hEq.iteratedFDeriv ℝ j).eq_of_nhds
  rw [hderiv] at hh
  exact hh.trans (hbound (u,h) hk j hj)


end SteklovLean.Realization.Finite.BridgeScale


