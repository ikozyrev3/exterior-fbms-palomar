module

public import SteklovLean.Realization.Finite.BoundaryCriticalUniformChart

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- A uniform normal-coordinate linearization for every actual marked
boundary chart; unlike a norm comparison it controls points near the edge. -/
theorem criticalBoundaryMarks_uniform_normal :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ Icc (1/2:ℝ) (3/4),
      ∀ θ ∈ Icc (-Real.pi) Real.pi, ∀ w ∈ Metric.ball (0 : ℝ × ℝ) ε,
      |(nativeBoundaryHorizontal c θ w).1-c*w.1| ≤ (1/4:ℝ)*|w.1| := by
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
  intro c hc θ hθ w hw
  have hc0 : 0 < c := by linarith [hc.1]
  have hc1 : c < 1 := by linarith [hc.2]
  let q : ℝ × ℝ := (Real.artanh c,θ)
  let z : (ℝ × ℝ) × (ℝ × ℝ) := ((c,θ),q)
  let w0 : ℝ × ℝ := (0,w.2)
  have hz : z ∈ criticalBoundaryMarks := ⟨(c,θ),⟨hc,hθ⟩,rfl⟩
  have hw0norm : ‖w0‖ ≤ ‖w‖ := by
    simp [w0,Prod.norm_def]
  have hw0 : w0 ∈ Metric.ball (0:ℝ × ℝ) ε := by
    rw [Metric.mem_ball,dist_zero_right] at hw ⊢
    exact hw0norm.trans_lt hw
  have hshift (v : ℝ × ℝ) (hv : v ∈ Metric.ball (0:ℝ × ℝ) ε) :
      q+v ∈ Metric.ball q ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    have he : q+v-q = v := by abel
    rw [he]
    simpa [Metric.mem_ball,dist_zero_right] using hv
  have he := hest z hz (q+w0) (hshift w0 hw0) (q+w) (hshift w hw)
  have hmap (v : ℝ × ℝ) :
      articleJointHorizontalProjection (z.1,q+v) = nativeBoundaryHorizontal c θ v := by
    cases v
    rfl
  have heq : q+w-(q+w0) = (w.1,0) := by ext <;> simp [w0,q]
  rw [hmap,hmap,heq] at he
  have haxis : (nativeBoundaryHorizontal c θ w0).1 = 0 := by
    change (articleActualAnnulusChart c θ 0 (Real.artanh c+w0.1) (θ+w0.2)).ofLp 0 = 0
    simpa [w0] using articleActualAnnulusChart_boundary_axis hc0 hc1 θ 0 (θ+w.2)
  have hcoord := norm_fst_le (nativeBoundaryHorizontal c θ w - nativeBoundaryHorizontal c θ w0 -
    c • ((w.1,0):ℝ × ℝ))
  have hcoord' : |(nativeBoundaryHorizontal c θ w).1-c*w.1| ≤
      ‖nativeBoundaryHorizontal c θ w - nativeBoundaryHorizontal c θ w0 - c • ((w.1,0):ℝ × ℝ)‖ := by
    simpa [haxis,Real.norm_eq_abs] using hcoord
  apply hcoord'.trans
  have he' : ‖nativeBoundaryHorizontal c θ w - nativeBoundaryHorizontal c θ w0 -
      c • ((w.1,0):ℝ × ℝ)‖ ≤ (1/4:ℝ)*‖((w.1,0):ℝ × ℝ)‖ := by
    convert he using 1
    norm_num [z]
  simpa [Prod.norm_def,Real.norm_eq_abs] using he'

/-- The closed and open half-planes are preserved on one common neighborhood
for all points on the critical branch, including the boundary itself. -/
theorem criticalBranch_nativeBoundary_uniform_sides :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0 : ℝ × ℝ) ε,
        (0 ≤ (nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal w).1 ↔ 0 ≤ w.1) ∧
        (0 < (nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal w).1 ↔ 0 < w.1) := by
  obtain ⟨ε,hε,hest⟩ := criticalBoundaryMarks_uniform_normal
  refine ⟨ε,hε,?_⟩
  intro d hd hdhalf φ w hw
  let c := realizationCriticalParameter d
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : φ.toReal ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  have h := abs_le.mp (hest c ⟨hc,hchi⟩ φ.toReal hθ w hw)
  by_cases hw0 : 0 ≤ w.1
  · rw [abs_of_nonneg hw0] at h
    have hl : (1/4:ℝ)*w.1 ≤ (nativeBoundaryHorizontal c φ.toReal w).1 := by
      nlinarith [mul_nonneg (show 0 ≤ c-1/2 by linarith) hw0]
    have heq : w.1 = 0 → (nativeBoundaryHorizontal c φ.toReal w).1 = 0 := by
      intro hz
      rw [hz] at h
      norm_num at h
      linarith
    constructor
    · exact ⟨fun _ => hw0,fun _ => by linarith⟩
    · constructor
      · intro hh
        by_contra hn
        have hz : w.1 = 0 := le_antisymm (le_of_not_gt hn) hw0
        linarith [heq hz]
      · intro hh
        linarith
  · have hwneg : w.1 < 0 := lt_of_not_ge hw0
    rw [abs_of_neg hwneg] at h
    have hh : (nativeBoundaryHorizontal c φ.toReal w).1 < 0 := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c-1/2 by linarith) hwneg.le]
    constructor <;> constructor <;> intro hbad <;> linarith

/-- A compact family admits target balls at every sufficiently small source
scale, using the actual horizontal projection and the same linearization. -/
theorem criticalBoundaryMarks_uniform_image_at_scales :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε → ∀ z ∈ criticalBoundaryMarks,
      Set.InjOn (fun x => articleJointHorizontalProjection (z.1,x)) (Metric.ball z.2 r) ∧
      Metric.closedBall (0 : ℝ × ℝ) (r/16) ⊆
        (fun x => articleJointHorizontalProjection (z.1,x)) '' Metric.ball z.2 r := by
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
  intro r hr hre z hz
  have hm := criticalBoundaryMarks_valid hz
  let f := fun x => articleJointHorizontalProjection (z.1,x)
  have hf0 : f z.2 = 0 := by
    rcases z with ⟨⟨c,θ⟩,q⟩
    dsimp at hm
    change articleJointHorizontalProjection ((c,θ),q) = 0
    rw [hm.2.2.1]
    exact articleJointHorizontalProjection_center hm.1 hm.2.1
  have hap : ApproximatesLinearOn f (z.1.1 • ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (Metric.ball z.2 r) ⟨1/4, by norm_num⟩ := by
    intro x hx y hy
    change ‖articleJointHorizontalProjection (z.1,x) - articleJointHorizontalProjection (z.1,y) -
      z.1.1 • (x-y)‖ ≤ (1/4:ℝ)*‖x-y‖
    have hh := hest z hz y (Metric.ball_subset_ball hre hy) x (Metric.ball_subset_ball hre hx)
    norm_num at hh ⊢
    exact hh
  have hinj : Set.InjOn f (Metric.ball z.2 r) := by
    intro x hx y hy he
    have hh := hest z hz y (Metric.ball_subset_ball hre hy) x (Metric.ball_subset_ball hre hx)
    change ‖f x-f y-z.1.1 • (x-y)‖ ≤ (1/2:ℝ)/2*‖x-y‖ at hh
    rw [he,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hm.1] at hh
    have hl := mul_le_mul_of_nonneg_right hm.2.2.2 (norm_nonneg (x-y))
    have hn : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  refine ⟨hinj,?_⟩
  have hsub : Metric.closedBall z.2 (r/2) ⊆ Metric.ball z.2 r :=
    Metric.closedBall_subset_ball (by linarith)
  have hsur := hap.surjOn_closedBall_of_nonlinearRightInverse
    (scalarIdRightInverse (E := ℝ × ℝ) z.1.1 hm.1) (by linarith : 0 ≤ r/2) hsub
  have hr' : r/16 ≤ (((↑((scalarIdRightInverse (E := ℝ × ℝ) z.1.1 hm.1).nnnorm) : ℝ)⁻¹ - 1/4) * (r/2)) := by
    change r/16 ≤ (((z.1.1)⁻¹)⁻¹ - 1/4) * (r/2)
    rw [inv_inv]
    nlinarith [hm.2.2.2]
  intro y hy
  obtain ⟨x,hx,he⟩ := hsur (show y ∈ Metric.closedBall (f z.2) _ from by
    rw [hf0]
    exact (Metric.closedBall_subset_closedBall hr') hy)
  exact ⟨x,hsub hx,he⟩

/-- A single physical closed ball has a unique actual native preimage in a
single source ball, with both boundary sides and a uniform inverse radius
bound. This applies to every boundary angle along the critical branch. -/
theorem criticalBranch_nativeBoundary_uniform_halfDisk_inverse :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 →
      ∀ φ : Real.Angle,
      Set.InjOn (nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal) (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) δ,
        ∃! w : ℝ × ℝ, w ∈ Metric.ball 0 r ∧
          nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal w = x ∧
          (0 ≤ w.1 ↔ 0 ≤ x.1) ∧ (0 < w.1 ↔ 0 < x.1) ∧ ‖w‖ ≤ 4*‖x‖ := by
  obtain ⟨ε,hε,himage⟩ := criticalBoundaryMarks_uniform_image_at_scales
  obtain ⟨εs,hεs,hside⟩ := criticalBranch_nativeBoundary_uniform_sides
  obtain ⟨εr,hεr,hradius⟩ := criticalBranch_nativeBoundary_uniform_radius
  let r := min ε (min εs εr)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r ≤ ε := by dsimp [r]; have := min_le_left ε (min εs εr); linarith
  have hrs : r ≤ εs := by dsimp [r]; have := (min_le_right ε (min εs εr)).trans (min_le_left εs εr); linarith
  have hrr : r ≤ εr := by dsimp [r]; have := (min_le_right ε (min εs εr)).trans (min_le_right εs εr); linarith
  refine ⟨r,r/16,hr,by positivity,?_⟩
  intro d hd hdhalf φ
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
  obtain ⟨hinj,hcover⟩ := himage r hr hre z hz
  have hshift (v : ℝ × ℝ) : q+v ∈ Metric.ball q r ↔ v ∈ Metric.ball 0 r := by
    simp only [Metric.mem_ball,dist_eq_norm]
    have heq : q+v-q = v := by abel
    simp only [heq,sub_zero]
  have hmap (v : ℝ × ℝ) :
      articleJointHorizontalProjection (z.1,q+v) = nativeBoundaryHorizontal c θ v := by
    cases v
    rfl
  have hinjNative : Set.InjOn (nativeBoundaryHorizontal c θ) (Metric.ball 0 r) := by
    intro a ha b hb hab
    have heq : articleJointHorizontalProjection (z.1,q+a) =
        articleJointHorizontalProjection (z.1,q+b) := by rw [hmap,hmap,hab]
    exact add_left_cancel (hinj ((hshift a).2 ha) ((hshift b).2 hb) heq)
  refine ⟨hinjNative,?_⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := hcover hx
  let w := y-q
  have hw : w ∈ Metric.ball (0:ℝ × ℝ) r := by
    apply (hshift w).1
    simpa only [w,add_sub_cancel] using hy
  have hwx : nativeBoundaryHorizontal c θ w = x := by
    rw [← hmap]
    simpa only [w,add_sub_cancel] using he
  have hsw := hside d hd hdhalf φ w (Metric.ball_subset_ball hrs hw)
  have hrw := hradius d hd hdhalf φ w (Metric.ball_subset_ball hrr hw)
  have hnorm : ‖w‖ ≤ 4*‖x‖ := by rw [hwx] at hrw; linarith [hrw.1]
  refine ⟨w,⟨hw,hwx,?_,?_,hnorm⟩,?_⟩
  · rw [← hwx]
    exact hsw.1.symm
  · rw [← hwx]
    exact hsw.2.symm
  · intro v hv
    have hvx : nativeBoundaryHorizontal c θ v = x := hv.2.1
    have hy' : q+v ∈ Metric.ball z.2 r := (hshift v).2 hv.1
    have he' : articleJointHorizontalProjection (z.1,q+v) =
        articleJointHorizontalProjection (z.1,q+w) := by rw [hmap,hmap,hvx,hwx]
    have hh := hinj hy' ((hshift w).2 hw) he'
    exact add_left_cancel hh


end SteklovLean.Realization.Finite
