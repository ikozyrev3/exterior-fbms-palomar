module

public import SteklovLean.Realization.Finite.BoundaryCriticalUniformChart
public import SteklovLean.Realization.Finite.BridgeHeightJets

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- Every fixed spatial jet of the actual horizontal chart has a common
bound on a common native neighborhood of the compact marked family. -/
theorem criticalBoundaryMarks_native_horizontal_jets (n : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ z ∈ criticalBoundaryMarks,
      ∀ w ∈ Metric.ball (0 : ℝ × ℝ) ε,
        let F := fun v : ℝ × ℝ => articleJointHorizontalProjection (z.1,z.2+v)
        ContDiffAt ℝ (n+1) F w ∧ ‖iteratedFDeriv ℝ n F w‖ ≤ C := by
  obtain ⟨ε,C,hε,hC,hbound⟩ := compact_chart_jet_bound
    articleJointHorizontalProjection criticalBoundaryMarks criticalBoundaryMarks_compact n
    (fun z hz => by
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      rcases z with ⟨⟨c,θ⟩,q⟩
      dsimp at hq
      subst q
      exact articleJointHorizontalProjection_contDiffAt hc hc1)
  refine ⟨ε,C,hε,hC,?_⟩
  intro z hz w hw
  dsimp only
  have hclose : (z.1,z.2+w) ∈ Metric.thickening ε criticalBoundaryMarks := by
    apply Metric.mem_thickening_iff.mpr
    refine ⟨z,hz,?_⟩
    have he : z.2+w-z.2 = w := by abel
    rw [Prod.dist_eq]
    simp only [dist_self,dist_eq_norm,he]
    simpa [Metric.mem_ball,dist_zero_right] using hw
  obtain ⟨hsmooth,hjet⟩ := hbound _ hclose
  let f : (ℝ × ℝ) → (ℝ × ℝ) := fun q => articleJointHorizontalProjection (z.1,q)
  have hslice : ContDiffAt ℝ (n+1) f (z.2+w) := by
    apply hsmooth.comp (z.2+w)
    fun_prop
  have hF : ContDiffAt ℝ (n+1) (fun v => f (z.2+v)) w := by
    exact hslice.comp w (by fun_prop)
  have hslicejet := BridgeScale.finite_slice_norm_le z.1 (z.2+w) n
    (hsmooth.of_le (by exact_mod_cast Nat.le_succ n))
  have htranslate := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) n z.2 w
  refine ⟨hF,?_⟩
  rw [htranslate]
  exact hslicejet.trans hjet

/-- Along the critical branch all finite spatial jets of the actual native
horizontal map are bounded uniformly in the boundary angle and parameter. -/
theorem criticalBranch_native_horizontal_jets (n : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0 : ℝ × ℝ) ε,
        let F := nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal
        ContDiffAt ℝ (n+1) F w ∧ ‖iteratedFDeriv ℝ n F w‖ ≤ C := by
  obtain ⟨ε,C,hε,hC,hbound⟩ := criticalBoundaryMarks_native_horizontal_jets n
  refine ⟨ε,C,hε,hC,?_⟩
  intro d hd hdhalf φ w hw
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  let z : (ℝ × ℝ) × (ℝ × ℝ) := ((c,θ),(Real.artanh c,θ))
  have hz : z ∈ criticalBoundaryMarks := ⟨(c,θ),⟨⟨hc,hchi⟩,hθ⟩,rfl⟩
  have he : (fun v : ℝ × ℝ => articleJointHorizontalProjection (z.1,z.2+v)) =
      nativeBoundaryHorizontal c θ := by
    funext v
    cases v
    rfl
  have hh := hbound z hz w hw
  dsimp only at hh
  rw [he] at hh
  exact hh

/-- The actual native map is uniformly close, in increments, to its exact
linearization by c on one neighborhood for the entire critical branch. -/
theorem criticalBranch_native_horizontal_linearization :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ u ∈ Metric.ball (0 : ℝ × ℝ) ε, ∀ v ∈ Metric.ball (0 : ℝ × ℝ) ε,
        ‖nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal v -
          nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal u -
          realizationCriticalParameter d • (v-u)‖ ≤ (1/4:ℝ)*‖v-u‖ := by
  obtain ⟨ε,hε,hest⟩ := uniform_horizontal_linearization
    articleJointHorizontalProjection Prod.fst continuous_fst criticalBoundaryMarks
    criticalBoundaryMarks_compact (m := (1/2:ℝ)) (by norm_num)
    (fun z hz => by
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      rcases z with ⟨⟨c,θ⟩,q⟩
      dsimp at hq
      subst q
      exact articleJointHorizontalProjection_contDiffAt hc hc1)
    (fun z hz => by
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      rcases z with ⟨⟨c,θ⟩,q⟩
      dsimp at hq
      subst q
      exact articleJointHorizontalProjection_partial hc hc1)
    (fun z hz => (criticalBoundaryMarks_valid hz).2.2.2)
  refine ⟨ε,hε,?_⟩
  intro d hd hdhalf φ u hu v hv
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  let q : ℝ × ℝ := (Real.artanh c,θ)
  let z : (ℝ × ℝ) × (ℝ × ℝ) := ((c,θ),q)
  have hz : z ∈ criticalBoundaryMarks := ⟨(c,θ),⟨⟨hc,hchi⟩,hθ⟩,rfl⟩
  have hshift (w : ℝ × ℝ) (hw : w ∈ Metric.ball (0:ℝ × ℝ) ε) :
      q+w ∈ Metric.ball q ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : q+w-q = w := by abel
    rw [he]
    simpa [Metric.mem_ball,dist_zero_right] using hw
  have hmap (w : ℝ × ℝ) :
      articleJointHorizontalProjection (z.1,q+w) = nativeBoundaryHorizontal c θ w := by
    cases w
    rfl
  have hh := hest z hz (q+u) (hshift u hu) (q+v) (hshift v hv)
  rw [hmap,hmap,show q+v-(q+u) = v-u by abel] at hh
  convert hh using 1
  norm_num [z]

/-- Uniformly in the branch, after division by the exact derivative c the
native map is a small Lipschitz perturbation of the identity. -/
theorem criticalBranch_native_normalized_displacement (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      D 0 = 0 ∧ LipschitzOnWith (1/2 : ℝ≥0) D (Metric.ball 0 ε) ∧
        ∀ w ∈ Metric.ball 0 ε, ContDiffAt ℝ (n+1) D w := by
  obtain ⟨εj,C,hεj,hC,hjet⟩ := criticalBranch_native_horizontal_jets n
  obtain ⟨εl,hεl,hlin⟩ := criticalBranch_native_horizontal_linearization
  let ε := min εj εl
  refine ⟨ε,lt_min hεj hεl,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 :=
    (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hinv : c⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hc0).2
    linarith
  have hH0 : H 0 = 0 := by
    simp [H,nativeBoundaryHorizontal,articleHorizontalProjection,articleAnnulusVerticalParam,
      articleAnnulusVerticalCoordinates,articleActualAnnulusChart_center hc0 hc1]
  have hD0 : D 0 = 0 := by simp [D,hH0]
  refine ⟨hD0,?_,?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hu' := Metric.ball_subset_ball (min_le_right εj εl) hu
    have hv' := Metric.ball_subset_ball (min_le_right εj εl) hv
    have hh := hlin d hd hdhalf φ v hv' u hu'
    have he : D u-D v = c⁻¹ • (H u-H v-c • (u-v)) := by
      dsimp [D]
      rw [smul_sub,smul_sub,smul_smul,inv_mul_cancel₀ hc0.ne',one_smul]
      abel
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc0),dist_eq_norm]
    have hh' := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hc0.le)
    calc
      c⁻¹ * ‖H u-H v-c • (u-v)‖ ≤ c⁻¹*((1/4:ℝ)*‖u-v‖) := hh'
      _ ≤ (1/2:ℝ)*‖u-v‖ := by
        have hmul := mul_le_mul_of_nonneg_right hinv (norm_nonneg (u-v))
        nlinarith
  · intro w hw
    have hH := (hjet d hd hdhalf φ w (Metric.ball_subset_ball (min_le_left εj εl) hw)).1
    exact (hH.const_smul c⁻¹).sub contDiffAt_id


end SteklovLean.Realization.Finite
