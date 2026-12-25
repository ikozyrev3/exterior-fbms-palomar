module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Order.KonigLemma
public import SteklovLean.Realization.Finite.ArticleHalfRecenteringCoordinateBounds
public import SteklovLean.Realization.Finite.AuxGraphChart

@[expose] public section

/-!
# The recentering maps

At a full centre the recentering is the rigid motion which moves the displaced point to the origin
and the displaced tangent plane to the horizontal plane. At a half centre it is the conjugate of a
rotation by the sphere chart. Both maps are smooth in all variables, are the identity for zero
displacement, and to first order move horizontal coordinates only by a multiple of the height.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.Recenter
open AuxGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "E" => ExteriorAmbient
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The displacement of the centre and its slope. -/
abbrev Shift := ℝ × Plane

/-- The rigid motion at a full centre; its rows are the orthonormal frame of the displaced tangent
plane and its normal. -/
def fullMap (q : Shift) (X : E) : E :=
  let a := q.2.ofLp 0
  let b := q.2.ofLp 1
  let z := X.ofLp 2-q.1
  let s := Real.sqrt (1+a^2)
  let w := Real.sqrt (1+a^2+b^2)
  WithLp.toLp 2 ![(X.ofLp 0+a*z)/s,(-(a*b)*X.ofLp 0+(1+a^2)*X.ofLp 1+b*z)/(w*s),
    (-a*X.ofLp 0-b*X.ofLp 1+z)/w]

/-- The recentering map `𝒯_e`. -/
def recenter (half : Bool) (q : Shift) (X : E) : E :=
  if half then articleHalfRecenteringMap q.1 (q.2.ofLp 1) X else fullMap q X


theorem fullMap_marked (q : Shift) : fullMap q (emb 0 q.1) = 0 := by
  ext i; fin_cases i <;>
    simp [fullMap,emb,sphereChartHorizontalInclusion,sphereChartVertical]

/-- The recentering moves the displaced point to the origin. -/
theorem recenter_marked (half : Bool) (q : Shift) : recenter half q (emb 0 q.1) = 0 := by
  cases half
  · exact fullMap_marked q
  · simpa [recenter,emb,sphereChartVertical] using
      articleHalfRecenteringMap_markedPoint q.1 (q.2.ofLp 1)

theorem recenter_zero (half : Bool) {X : E} (h : ‖X‖ < 1) : recenter half 0 X = X := by
  cases half
  · ext i; fin_cases i <;> simp [recenter,fullMap]
  · simpa [recenter] using articleHalfRecenteringMap_zero_parameters_eq_self X h

theorem fullMap_smooth : ContDiff ℝ ∞ fun z : Shift × E => fullMap z.1 z.2 := by
  have s0 (z : Shift × E) : Real.sqrt (1+(z.1.2.ofLp 0)^2) ≠ 0 := by positivity
  have w0 (z : Shift × E) : Real.sqrt (1+(z.1.2.ofLp 0)^2+(z.1.2.ofLp 1)^2) ≠ 0 := by positivity
  have hs : ContDiff ℝ ∞ fun z : Shift × E => Real.sqrt (1+(z.1.2.ofLp 0)^2) :=
    ContDiff.sqrt (by fun_prop) fun z => by positivity
  have hw : ContDiff ℝ ∞ fun z : Shift × E => Real.sqrt (1+(z.1.2.ofLp 0)^2+(z.1.2.ofLp 1)^2) :=
    ContDiff.sqrt (by fun_prop) fun z => by positivity
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ContDiff.div (by fun_prop) hs s0
  · exact ContDiff.div (by fun_prop) (hw.mul hs) fun z => mul_ne_zero (w0 z) (s0 z)
  · exact ContDiff.div (by fun_prop) hw w0

/-- Joint smoothness on a fixed neighbourhood. -/
theorem recenter_smooth (half : Bool) : ∃ δ : ℝ, 0 < δ ∧ ∀ q : Shift, ‖q‖ < δ → ∀ X : E,
    ‖X‖ ≤ 1/2 → ContDiffAt ℝ ∞ (fun z : Shift × E => recenter half z.1 z.2) (q,X) ∧
      (half = true → articleHalfRecenteringQTranspose q.1 (q.2.ofLp 1) (sphereChart X)+
        sphereChartXAxis ≠ 0) := by
  cases half
  · exact ⟨1,one_pos,fun q _ X _ => ⟨by simpa [recenter] using fullMap_smooth.contDiffAt,by simp⟩⟩
  · obtain ⟨δ,hδ,h⟩ := articleHalfRecenteringMap_exists_uniform_regular_radius (1/2) (by norm_num)
    refine ⟨δ,hδ,fun q hq X hX => ?_⟩
    have h₁ : |q.1| < δ := (norm_fst_le q).trans_lt hq
    have h₂ : |q.2.ofLp 1| < δ := (PiLp.norm_apply_le q.2 1).trans_lt ((norm_snd_le q).trans_lt hq)
    obtain ⟨a,b⟩ := h X hX q.1 (q.2.ofLp 1) h₁ h₂
    refine ⟨?_,fun _ => a⟩
    have := (b.of_le (m := ∞) (by simp)).comp (q,X)
      (by fun_prop : ContDiffAt ℝ ∞ (fun z : Shift × E => ((z.1.1,z.1.2.ofLp 1),z.2)) (q,X))
    simpa [recenter,Function.comp_def] using this

/-- The coefficient of the height in the first-order horizontal motion. -/
def drift (half : Bool) (q : Shift) (x : Plane) : Plane :=
  if half then q.2-(q.1/2) • x else q.2

theorem deriv_coords {f : ℝ → E} {G : E} {t : ℝ} :
    HasDerivAt f G t ↔ ∀ i, HasDerivAt (fun s => (f s).ofLp i) (G.ofLp i) t := by
  constructor
  · intro h i
    exact (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : E →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h
  · intro h
    have h₁ : HasDerivAt (fun s => (f s).ofLp) G.ofLp t := hasDerivAt_pi.mpr h
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t h₁

theorem d_lin (c : ℝ) : HasDerivAt (fun t : ℝ => t*c) c 0 := by
  simpa using (hasDerivAt_id (0:ℝ)).mul_const c

theorem d_sq (a : ℝ) : HasDerivAt (fun t : ℝ => 1+(t*a)^2) 0 0 :=
  (((d_lin a).pow 2).const_add 1).congr_deriv (by simp)

theorem d_sqrt (a : ℝ) : HasDerivAt (fun t : ℝ => Real.sqrt (1+(t*a)^2)) 0 0 :=
  ((d_sq a).sqrt (by simp)).congr_deriv (by simp)

theorem d_sqrt₂ (a b : ℝ) : HasDerivAt (fun t : ℝ => Real.sqrt (1+(t*a)^2+(t*b)^2)) 0 0 := by
  have q2 : HasDerivAt (fun t : ℝ => 1+(t*a)^2+(t*b)^2) 0 0 :=
    ((d_sq a).add ((d_lin b).pow 2)).congr_deriv (by simp)
  exact (q2.sqrt (by simp)).congr_deriv (by simp)

theorem full_generator (q : Shift) (X : E) : ∃ G : E,
    HasDerivAt (fun t : ℝ => fullMap (t • q) X) G 0 ∧
      (sphereChartGraphCoordinates G).1 = X.ofLp 2 • q.2 := by
  set a := q.2.ofLp 0 with ha
  set b := q.2.ofLp 1 with hb
  have hz : HasDerivAt (fun t : ℝ => X.ofLp 2-t*q.1) (-q.1) 0 := (d_lin q.1).const_sub (X.ofLp 2)
  have c₀ : HasDerivAt (fun t : ℝ => (X.ofLp 0+(t*a)*(X.ofLp 2-t*q.1))/Real.sqrt (1+(t*a)^2))
      (X.ofLp 2*a) 0 :=
    ((((d_lin a).mul hz).const_add (X.ofLp 0)).div (d_sqrt a) (by simp)).congr_deriv (by
      simp [mul_comm])
  have c₁ : HasDerivAt (fun t : ℝ => (-((t*a)*(t*b))*X.ofLp 0+(1+(t*a)^2)*X.ofLp 1+
      (t*b)*(X.ofLp 2-t*q.1))/(Real.sqrt (1+(t*a)^2+(t*b)^2)*Real.sqrt (1+(t*a)^2)))
      (X.ofLp 2*b) 0 :=
    (((((((d_lin a).mul (d_lin b)).neg.mul_const (X.ofLp 0)).add ((d_sq a).mul_const (X.ofLp 1))).add
      ((d_lin b).mul hz)).div ((d_sqrt₂ a b).mul (d_sqrt a)) (by simp))).congr_deriv (by
        simp [mul_comm])
  have c₂ : ∃ g, HasDerivAt (fun t : ℝ => (-(t*a)*X.ofLp 0-(t*b)*X.ofLp 1+(X.ofLp 2-t*q.1))/
      Real.sqrt (1+(t*a)^2+(t*b)^2)) g 0 :=
    ⟨_,(((((d_lin a).neg.mul_const (X.ofLp 0)).sub ((d_lin b).mul_const (X.ofLp 1))).add hz).div
      (d_sqrt₂ a b) (by simp))⟩
  obtain ⟨g,c₂⟩ := c₂
  refine ⟨WithLp.toLp 2 ![X.ofLp 2*a,X.ofLp 2*b,g],?_,?_⟩
  · rw [deriv_coords]
    intro i
    fin_cases i
    · exact c₀
    · exact c₁
    · exact c₂
  · ext i; fin_cases i <;>
      simp [sphereChartGraphCoordinates,sphereChartHorizontalProjection,ha,hb]

theorem d_first (μ : ℝ) : HasDerivAt (fun t : ℝ => articleHalfRecenteringCandidateFirst (t*μ)) 0 0 := by
  unfold articleHalfRecenteringCandidateFirst
  have hd : HasDerivAt (fun t : ℝ => 1+(t*μ)^2/4) 0 0 :=
    ((((d_lin μ).pow 2).div_const 4).const_add 1).congr_deriv (by simp)
  exact ((((((d_lin μ).pow 2).div_const 4).const_sub 1)).div hd (by simp)).congr_deriv (by simp)

theorem d_sine (μ : ℝ) : HasDerivAt (fun t : ℝ => articleHalfRecenteringCandidateSine (t*μ)) μ 0 := by
  unfold articleHalfRecenteringCandidateSine
  have hd : HasDerivAt (fun t : ℝ => 1+(t*μ)^2/4) 0 0 :=
    ((((d_lin μ).pow 2).div_const 4).const_add 1).congr_deriv (by simp)
  exact ((d_lin μ).div hd (by simp)).congr_deriv (by simp)

theorem turned_first (m p : ℝ) (Z : E) : (articleHalfRecenteringQTranspose m p Z).ofLp 0 =
    articleHalfRecenteringCandidateFirst m*Z.ofLp 0+articleHalfRecenteringCandidateSine m*Z.ofLp 2 := by
  simp [articleHalfRecenteringQTranspose,articleHalfRecenteringQColumn0,sphereChartXAxis,
    inner_add_right,real_inner_smul_right,EuclideanSpace.inner_single_right]

theorem turned_second (m p : ℝ) (Z : E) : (articleHalfRecenteringQTranspose m p Z).ofLp 1 =
    (Z.ofLp 1+p*(-(articleHalfRecenteringCandidateSine m)*Z.ofLp 0+
      articleHalfRecenteringCandidateFirst m*Z.ofLp 2))/Real.sqrt (1+p^2) := by
  simp [articleHalfRecenteringQTranspose,articleHalfRecenteringQColumn1,
    articleHalfRecenteringQMeridian,sphereChartXAxis,
    inner_add_right,real_inner_smul_right,EuclideanSpace.inner_single_right]
  ring

theorem d_turned (μ b : ℝ) (Z : E) :
    HasDerivAt (fun t : ℝ => (articleHalfRecenteringQTranspose (t*μ) (t*b) Z).ofLp 0) (μ*Z.ofLp 2) 0 ∧
    HasDerivAt (fun t : ℝ => (articleHalfRecenteringQTranspose (t*μ) (t*b) Z).ofLp 1)
      (b*Z.ofLp 2) 0 := by
  constructor
  · simp_rw [turned_first]
    exact (((d_first μ).mul_const (Z.ofLp 0)).add ((d_sine μ).mul_const (Z.ofLp 2))).congr_deriv
      (by simp)
  · simp_rw [turned_second]
    exact ((((d_lin b).mul (((d_sine μ).neg.mul_const (Z.ofLp 0)).add
      ((d_first μ).mul_const (Z.ofLp 2)))).const_add (Z.ofLp 1)).div (d_sqrt b)
        (by simp)).congr_deriv (by
          simp [articleHalfRecenteringCandidateFirst,articleHalfRecenteringCandidateSine])

/-- The denominator of the inverse chart after the rotation. -/
def turnedDen (m p : ℝ) (Z : E) : ℝ :=
  ‖Z‖^2+1+2*(articleHalfRecenteringQTranspose m p Z).ofLp 0

theorem turnedDen_eq (m p : ℝ) (Z : E) :
    ‖articleHalfRecenteringQTranspose m p Z+sphereChartXAxis‖^2 = turnedDen m p Z := by
  rw [sphereChart_addXAxis_norm_sq,articleHalfRecenteringQTranspose_norm_sq]; unfold turnedDen; ring

theorem map_first (m p : ℝ) (X : E) : (articleHalfRecenteringMap m p X).ofLp 0 =
    2/turnedDen m p (sphereChart X)*(‖sphereChart X‖^2-1) := by
  rw [← turnedDen_eq,articleHalfRecenteringMap,sphereChartInverse_axis_coord,
    articleHalfRecenteringQTranspose_norm_sq]

theorem map_second (m p : ℝ) (X : E) : (articleHalfRecenteringMap m p X).ofLp 1 =
    4*(articleHalfRecenteringQTranspose m p (sphereChart X)).ofLp 1/turnedDen m p (sphereChart X) := by
  rw [← turnedDen_eq,articleHalfRecenteringMap,sphereChartInverse_first_transverse_coord]; ring

theorem half_differentiable (μ b : ℝ) {X : E} (hX : ‖X‖ < 1) :
    ∃ G : E, HasDerivAt (fun t : ℝ => articleHalfRecenteringMap (t*μ) (t*b) X) G 0 := by
  have key := sphereChart_addXAxis_norm_sq_eq_four_div X hX
  have hden := sphereChartDenom_pos_of_norm_lt_one X hX
  have reg : articleHalfRecenteringQTranspose 0 0 (sphereChart X)+sphereChartXAxis ≠ 0 := by
    rw [articleHalfRecenteringQTranspose_zero_parameters]
    intro e
    rw [e,norm_zero] at key
    have := div_pos (by norm_num : (0:ℝ) < 4) hden
    linarith
  let Φ : (ℝ × ℝ) × E → E := fun z => articleHalfRecenteringMap z.1.1 z.1.2 z.2
  let ι : ℝ → (ℝ × ℝ) × E := fun t => ((t*μ,t*b),X)
  have sm : DifferentiableAt ℝ Φ ((0,0),X) :=
    (articleHalfRecenteringMap_joint_contDiffAt_of_regular 0 0 X hden.ne' reg).differentiableAt
      (by simp)
  have hι : DifferentiableAt ℝ ι 0 := by unfold ι; fun_prop
  have e0 : ι 0 = ((0,0),X) := by simp [ι]
  have : DifferentiableAt ℝ (Φ ∘ ι) 0 := DifferentiableAt.comp 0 (by rw [e0]; exact sm) hι
  exact ⟨_,this.hasDerivAt⟩

theorem half_derivs (μ b : ℝ) (Z : E) (hD : turnedDen 0 0 Z ≠ 0) (c : ℝ) :
    HasDerivAt (fun t : ℝ => 2/turnedDen (t*μ) (t*b) Z*c)
      (-(4*Z.ofLp 2/turnedDen 0 0 Z)*(μ/2)*(2/turnedDen 0 0 Z*c)) 0 ∧
    HasDerivAt (fun t : ℝ => 4*(articleHalfRecenteringQTranspose (t*μ) (t*b) Z).ofLp 1/
        turnedDen (t*μ) (t*b) Z)
      ((4*Z.ofLp 2/turnedDen 0 0 Z)*(b-μ/2*(4*(articleHalfRecenteringQTranspose 0 0 Z).ofLp 1/
        turnedDen 0 0 Z))) 0 := by
  obtain ⟨d₀,d₁⟩ := d_turned μ b Z
  have h : HasDerivAt (fun t : ℝ => turnedDen (t*μ) (t*b) Z) (2*(μ*Z.ofLp 2)) 0 :=
    (d₀.const_mul 2).const_add _
  have h0 : turnedDen (0*μ) (0*b) Z ≠ 0 := by simpa only [zero_mul] using hD
  constructor
  · refine (((hasDerivAt_const (0:ℝ) (2:ℝ)).div h h0).mul_const c).congr_deriv ?_
    simp only [zero_mul]
    field_simp; ring
  · refine ((d₁.const_mul 4).div h h0).congr_deriv ?_
    simp only [zero_mul]
    field_simp; ring

theorem half_generator {q : Shift} (hq : q.2.ofLp 0 = 0) {X : E} (hX : ‖X‖ < 1) : ∃ G : E,
    HasDerivAt (fun t : ℝ => articleHalfRecenteringMap (t*q.1) (t*q.2.ofLp 1) X) G 0 ∧
      (sphereChartGraphCoordinates G).1 =
        X.ofLp 2 • (q.2-(q.1/2) • (sphereChartGraphCoordinates X).1) := by
  have hden := sphereChartDenom_pos_of_norm_lt_one X hX
  obtain ⟨G,hG⟩ := half_differentiable q.1 (q.2.ofLp 1) hX
  refine ⟨G,hG,?_⟩
  have D0 : turnedDen 0 0 (sphereChart X) = 4/sphereChartDenom X := by
    rw [← turnedDen_eq,articleHalfRecenteringQTranspose_zero_parameters,
      sphereChart_addXAxis_norm_sq_eq_four_div X hX]
  have D0' : turnedDen 0 0 (sphereChart X) ≠ 0 := by rw [D0]; positivity
  have x2 : X.ofLp 2 = 4*(sphereChart X).ofLp 2/turnedDen 0 0 (sphereChart X) := by
    rw [D0,sphereChart_other_coord X 2 (by decide)]; field_simp
  have x0 := map_first 0 0 X
  have x1 := map_second 0 0 X
  rw [articleHalfRecenteringMap_zero_parameters_eq_self X hX] at x0 x1
  obtain ⟨d₀,d₁⟩ := half_derivs q.1 (q.2.ofLp 1) (sphereChart X) D0' (‖sphereChart X‖^2-1)
  have g := deriv_coords.mp hG
  have e₀ : G.ofLp 0 = _ := ((g 0).congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (map_first (t*q.1) (t*q.2.ofLp 1) X).symm)).unique d₀
  have e₁ : G.ofLp 1 = _ := ((g 1).congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (map_second (t*q.1) (t*q.2.ofLp 1) X).symm)).unique d₁
  rw [← x2,← x0] at e₀
  rw [← x2,← x1] at e₁
  have c₀ (Y : E) : (sphereChartGraphCoordinates Y).1.ofLp 0 = Y.ofLp 0 := rfl
  have c₁ (Y : E) : (sphereChartGraphCoordinates Y).1.ofLp 1 = Y.ofLp 1 := rfl
  ext i; fin_cases i
  · change (sphereChartGraphCoordinates G).1.ofLp 0 = X.ofLp 2*(q.2.ofLp 0-
      q.1/2*(sphereChartGraphCoordinates X).1.ofLp 0)
    rw [c₀,c₀,hq,e₀]; ring
  · change (sphereChartGraphCoordinates G).1.ofLp 1 = X.ofLp 2*(q.2.ofLp 1-
      q.1/2*(sphereChartGraphCoordinates X).1.ofLp 1)
    rw [c₁,c₁,e₁]

/-- The first-order horizontal motion is the height times the drift. -/
theorem generator (half : Bool) {q : Shift} (hq : half = true → q.2.ofLp 0 = 0) {X : E}
    (hX : ‖X‖ < 1) : ∃ G : E, HasDerivAt (fun t : ℝ => recenter half (t • q) X) G 0 ∧
      (sphereChartGraphCoordinates G).1 =
        X.ofLp 2 • drift half q (sphereChartGraphCoordinates X).1 := by
  cases half
  · simpa [recenter,drift] using full_generator q X
  · simpa [recenter,drift] using half_generator (hq rfl) hX

end SteklovLean.Realization.Finite.Recenter
