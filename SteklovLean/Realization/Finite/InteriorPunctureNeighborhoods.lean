module

public import SteklovLean.OriginalInteriorSmoothChart
public import SteklovLean.Realization.Finite.OriginalStrictInterior
public import SteklovLean.Realization.Finite.PuncturedBallConnected

@[expose] public section

/-! Actual shrinking connected puncture neighborhoods derived from genuine
interior surface charts and finite Hausdorff separation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Manifold
open scoped ContDiff Manifold
namespace SteklovLean.Realization.Finite.InteriorPunctureNeighborhoods

/-- Connectedness, INCLUDING nonemptiness, of the actual punctured disk. -/
theorem punctured_ball_connected (r : ℝ) (hr : 0 < r) :
    IsConnected (ball (0 : ℂ) r \ {0}) := by
  have hRank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  exact isConnected_ball_diff_center_of_one_lt_rank hRank 0 hr

variable {N : Type*} [TopologicalSpace N]

/-- The actual chart image of its source intersected with an open point
neighborhood contains a genuine positive disk centered at the chart center. -/
theorem exists_chart_disk (e : OpenPartialHomeomorph N ℂ) (p : N)
    (hp : p ∈ e.source) (hzero : e p = 0) (U : Set N) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball (0 : ℂ) r ⊆ e '' (e.source ∩ U) := by
  have hImage : IsOpen (e '' (e.source ∩ U)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hU) inter_subset_left
  have hmem : (0 : ℂ) ∈ e '' (e.source ∩ U) := ⟨p,⟨hp,hpU⟩,hzero⟩
  exact Metric.isOpen_iff.mp hImage 0 hmem

/-- Every centered genuine surface chart constructs a nested countable
basis inside ANY supplied open neighborhood, with connected punctures. -/
theorem chart_neighborhood_basis (e : OpenPartialHomeomorph N ℂ) (p : N)
    (hp : p ∈ e.source) (hzero : e p = 0) (U : Set N) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ V : ℕ → Set N,
      (∀ n, IsOpen (V n)) ∧ (∀ n, p ∈ V n) ∧ (∀ n, V n ⊆ U) ∧
      Antitone V ∧ (∀ n, IsConnected (V n \ {p})) ∧
      ∀ W : Set N, IsOpen W → p ∈ W → ∃ n, V n ⊆ W := by
  obtain ⟨r,hr,hDisk⟩ := exists_chart_disk e p hp hzero U hU hpU
  let radius : ℕ → ℝ := fun n ↦ r / ((n : ℝ)+1)
  have hpos (n : ℕ) : 0 < radius n := div_pos hr (by positivity)
  have hle (n : ℕ) : radius n ≤ r :=
    div_le_self hr.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have htarget (n : ℕ) : ball (0 : ℂ) (radius n) ⊆ e.target := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := hDisk (ball_subset_ball (hle n) hz)
    exact e.mapsTo hx.1
  have hread (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (radius n)) : e (e.symm z) = z :=
    e.right_inv (htarget n hz)
  have hcenter : e.symm 0 = p := by rw [← hzero,e.left_inv hp]
  let V : ℕ → Set N := fun n ↦ e.symm '' ball (0 : ℂ) (radius n)
  have hVsub (n : ℕ) : V n ⊆ U := by
    rintro y ⟨z,hz,rfl⟩
    obtain ⟨x,hx,hEq⟩ := hDisk (ball_subset_ball (hle n) hz)
    rw [← hEq,e.left_inv hx.1]
    exact hx.2
  have hDiff (n : ℕ) : V n \ {p} = e.symm '' (ball (0 : ℂ) (radius n) \ {0}) := by
    ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hy⟩
      refine ⟨z,⟨hz,?_⟩,rfl⟩
      intro hz0
      apply hy
      rw [mem_singleton_iff] at hz0 ⊢
      rw [hz0,hcenter]
    · rintro ⟨z,⟨hz,hz0⟩,rfl⟩
      refine ⟨⟨z,hz,rfl⟩,?_⟩
      intro hy
      apply hz0
      rw [mem_singleton_iff] at hy ⊢
      have h := congrArg e hy
      rw [hread n hz,hzero] at h
      exact h
  refine ⟨V,?_,?_,hVsub,?_,?_,?_⟩
  · exact fun n ↦ e.isOpen_image_symm_of_subset_target isOpen_ball (htarget n)
  · intro n
    exact ⟨0,mem_ball_self (hpos n),hcenter⟩
  · intro n m h
    apply image_mono
    apply ball_subset_ball
    have hnm : (n : ℝ)+1 ≤ (m : ℝ)+1 := by exact_mod_cast Nat.add_le_add_right h 1
    apply (div_le_div_iff₀ (by positivity : 0 < (m : ℝ)+1) (by positivity : 0 < (n : ℝ)+1)).mpr
    exact mul_le_mul_of_nonneg_left hnm hr.le
  · intro n
    rw [hDiff]
    exact (punctured_ball_connected (radius n) (hpos n)).image e.symm
      (e.continuousOn_symm.mono (fun z hz ↦ htarget n hz.1))
  · intro W hW hpW
    obtain ⟨ε,hε,hεDisk⟩ := exists_chart_disk e p hp hzero W hW hpW
    have hlim : Tendsto radius atTop (𝓝 0) := by
      simpa only [radius,mul_one_div,mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
    obtain ⟨n,hn⟩ := (hlim.eventually (eventually_lt_nhds hε)).exists
    refine ⟨n,?_⟩
    rintro y ⟨z,hz,rfl⟩
    obtain ⟨x,hx,hEq⟩ := hεDisk (ball_subset_ball hn.le hz)
    rw [← hEq,e.left_inv hx.1]
    exact hx.2

section Surface
variable [T2Space N] [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]

/-- A genuine Euclidean chart on the SAME original interior is centered at
zero by an actual translation homeomorphism; no puncture chart is assumed. -/
theorem exists_centered_chart (p : N) (hp : (𝓡∂ 2).IsInteriorPoint p) :
    ∃ e : OpenPartialHomeomorph N ℂ, p ∈ e.source ∧ e p = 0 := by
  let L := OriginalStrictInterior.planeCoordinates.trans Complex.equivRealProdCLM.symm
  obtain ⟨a,hpa,_,_,_⟩ := OriginalInteriorSmoothChart.exists_chart_in_coordinates (𝓡∂ 2) L p hp
  let e := a.trans (Homeomorph.subRight (a p)).toOpenPartialHomeomorph
  refine ⟨e,?_,?_⟩
  · simpa only [e,OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ,inter_univ] using hpa
  · change a p - a p = 0
    exact sub_self _

end Surface
end SteklovLean.Realization.Finite.InteriorPunctureNeighborhoods


