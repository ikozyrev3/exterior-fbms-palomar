module

public import SteklovLean.Realization.Finite.BoundaryCriticalUniformJets
public import SteklovLean.Realization.Finite.BoundaryCriticalUniformSide
public import SteklovLean.Realization.Finite.GraphCoveredInverseNorm
public import SteklovLean.Realization.Finite.NativeCentrePullback
public import SteklovLean.Realization.Finite.ScaledIdentityNorm

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

/-- A finite family of all spatial jet orders is controlled on one common
source ball, uniformly in the actual critical-branch parameters. -/
theorem criticalBranch_native_horizontal_jets_through (m : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal) w‖ ≤ C := by
  induction m with
  | zero =>
      obtain ⟨ε,C,hε,hC,h⟩ := criticalBranch_native_horizontal_jets 0
      refine ⟨ε,C,hε,hC,?_⟩
      intro d hd hdhalf φ w hw j hj
      have : j = 0 := by omega
      subst j
      exact (h d hd hdhalf φ w hw).2
  | succ m ih =>
      obtain ⟨ε₁,C₁,hε₁,hC₁,h₁⟩ := ih
      obtain ⟨ε₂,C₂,hε₂,hC₂,h₂⟩ := criticalBranch_native_horizontal_jets (m+1)
      refine ⟨min ε₁ ε₂,C₁+C₂,lt_min hε₁ hε₂,by positivity,?_⟩
      intro d hd hdhalf φ w hw j hj
      by_cases hjm : j ≤ m
      · exact (h₁ d hd hdhalf φ w (Metric.ball_subset_ball (min_le_left _ _) hw) j hjm).trans (by linarith)
      · have hj' : j = m+1 := by omega
        subst j
        exact (h₂ d hd hdhalf φ w (Metric.ball_subset_ball (min_le_right _ _) hw)).2.trans (by linarith)

/-- A fixed scaled Hölder norm of the actual normalized displacement is
uniformly bounded on one common source ball of the critical branch. -/
theorem criticalBranch_normalized_displacement_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r M : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < M ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      D 0 = 0 ∧ LipschitzOnWith (1/2:ℝ≥0) D (Metric.ball 0 r) ∧
      (∀ w ∈ Metric.ball 0 r, ContDiffAt ℝ (k+2) D w) ∧
      MemScaledHolder (Metric.ball 0 r) (k+1) α 1 D ∧
      scaledHolderNorm (Metric.ball 0 r) (k+1) α 1 D ≤ M := by
  obtain ⟨ε,C,hε,hC,hjet⟩ := criticalBranch_native_horizontal_jets_through (k+2)
  obtain ⟨εs,Cs,hεs,hCs,hsmooth⟩ := criticalBranch_native_horizontal_jets (k+1)
  obtain ⟨εd,hεd,hdisp⟩ := criticalBranch_native_normalized_displacement (k+1)
  let r := min 1 (min ε (min εs εd))/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by dsimp [r]; have := min_le_left (1:ℝ) (min ε (min εs εd)); linarith
  have hre : r ≤ ε := by dsimp [r]; have := (min_le_right (1:ℝ) (min ε (min εs εd))).trans (min_le_left ε (min εs εd)); linarith
  have hrs : r ≤ εs := by dsimp [r]; have := ((min_le_right (1:ℝ) (min ε (min εs εd))).trans (min_le_right ε (min εs εd))).trans (min_le_left εs εd); linarith
  have hrd : r ≤ εd := by dsimp [r]; have := ((min_le_right (1:ℝ) (min ε (min εs εd))).trans (min_le_right ε (min εs εd))).trans (min_le_right εs εd); linarith
  let B := ((k:ℝ)+2+(2:ℝ)^(1-α))*C
  let M := 2*B+3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨r,M,hr,hr1,hM,?_⟩
  intro d hd hdhalf φ
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let S : Set (ℝ × ℝ) := Metric.ball 0 r
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc0 : 0 < c := by linarith
  have hinv : c⁻¹ ≤ 2 := by apply (inv_le_iff_one_le_mul₀ hc0).2; linarith
  obtain ⟨hD0,hLip,hD⟩ := hdisp d hd hdhalf φ
  have hHdiff : ContDiffOn ℝ (k+2) H S := by
    intro w hw
    exact (hsmooth d hd hdhalf φ w (Metric.ball_subset_ball hrs hw)).1.contDiffWithinAt
  have hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*(1:ℝ) := by
    intro x hx y hy
    have hx' : ‖x‖ < r := by simpa [S,Metric.mem_ball,dist_zero_right] using hx
    have hy' : ‖y‖ < r := by simpa [S,Metric.mem_ball,dist_zero_right] using hy
    have ht := norm_sub_le x y
    rw [dist_eq_norm]
    linarith
  have hj : ∀ j ≤ k+2, ∀ w ∈ S,
      (1:ℝ)^j * ‖iteratedFDerivWithin ℝ j H S w‖ ≤ C := by
    intro j hj w hw
    rw [one_pow,one_mul,iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hw]
    exact hjet d hd hdhalf φ w (Metric.ball_subset_ball hre hw) j hj
  have hH := scaled_holder_from_jets_uniform (convex_ball (0:ℝ × ℝ) r) Metric.isOpen_ball
    (k := k+1) hα hα1 (by norm_num : (0:ℝ)<1) hC.le hdiam hHdiff hj
  have hHnorm : scaledHolderNorm S (k+1) α 1 H ≤ B := by
    convert hH.2 using 1
    dsimp [B]
    push_cast
    ring
  have hI := scaledHolder_id_bound (S := S) Metric.isOpen_ball (k+1) hα hα1
    (by norm_num : (0:ℝ)<1) hr.le (fun w hw => by
      have hwbound : ‖w‖ < r := by simpa [S,Metric.mem_ball,dist_zero_right] using hw
      exact hwbound.le)
  have hInorm : scaledHolderNorm S (k+1) α 1 (id : (ℝ × ℝ) → (ℝ × ℝ)) ≤ 2 := by
    have hh := hI.2
    simp only [show k+1 ≠ 0 by omega,ite_false] at hh
    linarith
  have hscaled := hH.1.const_smul Metric.isOpen_ball.uniqueDiffOn c⁻¹
  have hscaledNorm : scaledHolderNorm S (k+1) α 1 (c⁻¹ • H) ≤ 2*B := by
    rw [scaledHolderNorm_smul S Metric.isOpen_ball.uniqueDiffOn hH.1,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc0)]
    exact (mul_le_mul_of_nonneg_left hHnorm (inv_nonneg.mpr hc0.le)).trans
      (mul_le_mul_of_nonneg_right hinv hB)
  have hDmem : MemScaledHolder S (k+1) α 1 D := by
    exact hscaled.sub Metric.isOpen_ball.uniqueDiffOn hI.1
  have hDnorm : scaledHolderNorm S (k+1) α 1 D ≤ M := by
    have hh := scaledHolderNorm_sub_le Metric.isOpen_ball.uniqueDiffOn hscaled hI.1
    exact hh.trans (by dsimp [M]; linarith)
  exact ⟨hD0,hLip.mono (Metric.ball_subset_ball hrd),
    fun w hw => hD w (Metric.ball_subset_ball hrd hw),hDmem,hDnorm⟩

/-- The actual inverse of the normalized horizontal map has a uniform
C^{k,α} norm on a common target ball, for every finite k. -/
theorem criticalBranch_normalized_inverse_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      MemScaledHolder (Metric.ball 0 (r/4)) k α 1 G ∧
      scaledHolderNorm (Metric.ball 0 (r/4)) k α 1 G ≤ C ∧
      D 0 = 0 ∧ LipschitzOnWith (1/2:ℝ≥0) D (Metric.ball 0 r) ∧
      ∀ y ∈ Metric.ball 0 (r/4), G y ∈ Metric.ball 0 r ∧ (G y+D (G y)) = y := by
  obtain ⟨r,M,hr,hr1,hM,hdisp⟩ := criticalBranch_normalized_displacement_holder k hα hα1
  obtain ⟨C,hC,hbound⟩ := uniform_covered_inverse_norm (E := ℝ × ℝ) k hα hα1 hM.le
    (show (1/2:ℝ≥0) < 1 by norm_num)
  let A := ((k:ℝ)+1+(2:ℝ)^(1-α))*C
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨r,A,hr,hA,?_⟩
  intro d hd hdhalf φ
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  have ⟨hD0,hLip,hD,hMem,hNorm⟩ := hdisp d hd hdhalf φ
  have hsub : Metric.closedBall (0:ℝ × ℝ) (r/2) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by linarith)
  have hh := hbound (S := Metric.ball (0:ℝ × ℝ) r) Metric.isOpen_ball
    (d := D) (R := r/2) (r := 1) (by positivity) (by linarith) hsub hMem
    (by simpa using hNorm) hLip (fun x hx => (hD x hx).of_le (by gcongr; norm_num))
  have hD0' : D 0 = 0 := hD0
  have he : Metric.ball (D 0) ((1-((1/2:ℝ≥0):ℝ))*(r/2)) =
      Metric.ball (0:ℝ × ℝ) (r/4) := by rw [hD0']; congr 1; norm_num; ring
  dsimp only at hh
  rw [he] at hh
  let G := invFunOn (fun w => w+D w) (Metric.ball (0:ℝ × ℝ) r)
  have hnorm : MemScaledHolder (Metric.ball 0 (r/4)) k α 1 G ∧
      scaledHolderNorm (Metric.ball 0 (r/4)) k α 1 G ≤ A := by
    simpa [A,G] using hh
  have hcover := displacement_target_ball D 0 (show 0 < r/2 by positivity)
    (show (1/2:ℝ≥0) < 1 by norm_num) (hLip.mono hsub)
  have htarget : Metric.ball ((0:ℝ × ℝ)+D 0) ((1-((1/2:ℝ≥0):ℝ))*(r/2)) =
      Metric.ball (0:ℝ × ℝ) (r/4) := by rw [hD0']; simp; congr 1; ring
  rw [htarget] at hcover
  change MemScaledHolder (Metric.ball 0 (r/4)) k α 1 G ∧
    scaledHolderNorm (Metric.ball 0 (r/4)) k α 1 G ≤ A ∧
    D 0 = 0 ∧ LipschitzOnWith (1/2:ℝ≥0) D (Metric.ball 0 r) ∧
    ∀ y ∈ Metric.ball 0 (r/4), G y ∈ Metric.ball 0 r ∧ G y+D (G y) = y
  refine ⟨hnorm.1,hnorm.2,hD0,hLip,?_⟩
  intro y hy
  have himage : y ∈ (fun w => w+D w) '' Metric.ball 0 r := image_mono hsub (hcover hy)
  exact ⟨invFunOn_mem himage,invFunOn_eq himage⟩

theorem finite_linear_pullback_norm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] E) {f : E → F} (n : ℕ) (x : E) (hf : ContDiffAt ℝ n f (L x)) :
    ‖iteratedFDeriv ℝ n (fun y => f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖*‖L‖^n := by
  obtain ⟨V,hV,hfV⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U,hUV,hU,hxU⟩ := _root_.mem_nhds_iff.mp hV
  have hp := hU.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hfV.mono hUV) hU.uniqueDiffOn hp.uniqueDiffOn hxU
    (le_rfl : (n : ℕ∞ω) ≤ n)
  rw [iteratedFDerivWithin_of_isOpen n hp hxU,iteratedFDerivWithin_of_isOpen n hU hxU] at he
  change iteratedFDeriv ℝ n (fun y => f (L y)) x = _ at he
  rw [he]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ => L)

/-- Uniform genuine physical inverse jets of every finite order on a common
physical ball, for all boundary angles along the critical branch. -/
theorem criticalBranch_physical_inverse_uniform_jets (k : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      D 0 = 0 ∧ LipschitzOnWith (1/2:ℝ≥0) D (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) (r/32),
        W x ∈ Metric.ball 0 r ∧ H (W x) = x ∧ ContDiffAt ℝ k W x ∧ ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j W x‖ ≤ C := by
  obtain ⟨r,C,hr,hC,hbound⟩ := criticalBranch_normalized_inverse_holder k
    (α := (1/2:ℝ)) (by norm_num) (by norm_num)
  refine ⟨r,C*2^k,hr,by positivity,?_⟩
  intro d hd hdhalf φ
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := invFunOn (fun w => w+D w) (Metric.ball (0:ℝ × ℝ) r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc0 : 0 < c := by linarith
  have hinv : c⁻¹ ≤ 2 := by apply (inv_le_iff_one_le_mul₀ hc0).2; linarith
  have hh := hbound d hd hdhalf φ
  change MemScaledHolder (Metric.ball 0 (r/4)) k (1/2:ℝ) 1 G ∧
    scaledHolderNorm (Metric.ball 0 (r/4)) k (1/2:ℝ) 1 G ≤ C ∧
    D 0 = 0 ∧ LipschitzOnWith (1/2:ℝ≥0) D (Metric.ball 0 r) ∧
    (∀ y ∈ Metric.ball 0 (r/4), G y ∈ Metric.ball 0 r ∧ G y+D (G y) = y) at hh
  change D 0 = 0 ∧ LipschitzOnWith (1/2:ℝ≥0) D (Metric.ball 0 r) ∧
    ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) (r/32), W x ∈ Metric.ball 0 r ∧ H (W x) = x ∧ ContDiffAt ℝ k W x ∧
    ∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ C*2^k
  refine ⟨hh.2.2.1,hh.2.2.2.1,?_⟩
  intro x hx
  have hxnorm : ‖x‖ < r/16 := by
    have hx' : ‖x‖ ≤ r/32 := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    linarith
  have hy : c⁻¹ • x ∈ Metric.ball (0:ℝ × ℝ) (r/4) := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc0)]
    have hm := mul_le_mul_of_nonneg_right hinv (norm_nonneg x)
    nlinarith
  have hGcont : ContDiffAt ℝ k G (c⁻¹ • x) :=
    hh.1.2.2.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  have hWx : H (W x) = x := by
    have hright := (hh.2.2.2.2 (c⁻¹ • x) hy).2
    have hP : G (c⁻¹ • x) + D (G (c⁻¹ • x)) = c⁻¹ • H (W x) := by dsimp [D,W]; abel
    rw [hP] at hright
    have h := congrArg (fun y : ℝ × ℝ => c • y) hright
    simpa [smul_smul,hc0.ne'] using h
  have hWsmooth : ContDiffAt ℝ k W x := hGcont.comp x (by fun_prop)
  have hWin : W x ∈ Metric.ball 0 r := (hh.2.2.2.2 (c⁻¹ • x) hy).1
  refine ⟨hWin,hWx,hWsmooth,?_⟩
  intro j hj
  have hGjet : ‖iteratedFDeriv ℝ j G (c⁻¹ • x)‖ ≤ C := by
    have hjt := scaled_jet_le_scaledHolderNorm Metric.isOpen_ball hh.1 hj hy
    simpa using hjt.trans hh.2.1
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := c⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hL : ‖L‖ ≤ 2 := by
    dsimp [L]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc0)]
    simpa using hinv
  have hGat : ContDiffAt ℝ j G (L x) := by
    exact hGcont.of_le (by exact_mod_cast hj)
  have hcomp := finite_linear_pullback_norm L j x hGat
  have hLj : ‖L‖^j ≤ (2:ℝ)^k := by
    exact (pow_le_pow_left₀ (norm_nonneg L) hL j).trans (pow_le_pow_right₀ (by norm_num) hj)
  change ‖iteratedFDeriv ℝ j (fun y => G (L y)) x‖ ≤ C*2^k
  exact hcomp.trans ((mul_le_mul hGjet hLj (pow_nonneg (norm_nonneg L) _) hC.le))

/-- One actual inverse simultaneously has uniform finite jets, quantitative
radius control, and the correct two closed/open half-plane correspondences. -/
theorem criticalBranch_physical_inverse_uniform_halfDisk_jets (k : ℕ) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ,
        H (W x) = x ∧ ContDiffAt ℝ k W x ∧
        (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) ∧
        ‖W x‖ ≤ 4*‖x‖ ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ C := by
  obtain ⟨r,C,hr,hC,hjets⟩ := criticalBranch_physical_inverse_uniform_jets k
  obtain ⟨ε,hε,hside⟩ := criticalBranch_nativeBoundary_uniform_sides
  let δ := min (r/32) (ε/8)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r/32 := min_le_left _ _
  have hδε : δ ≤ ε/8 := min_le_right _ _
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := invFunOn (fun w => w+D w) (Metric.ball (0:ℝ × ℝ) r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc0 : 0 < c := by linarith
  have hinv : c⁻¹ ≤ 2 := by apply (inv_le_iff_one_le_mul₀ hc0).2; linarith
  have hh := hjets d hd hdhalf φ
  change D 0 = 0 ∧ LipschitzOnWith (1/2:ℝ≥0) D (Metric.ball 0 r) ∧
    (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) (r/32), W x ∈ Metric.ball 0 r ∧
      H (W x) = x ∧ ContDiffAt ℝ k W x ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ C) at hh
  change ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ,
    H (W x) = x ∧ ContDiffAt ℝ k W x ∧
    (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) ∧
    ‖W x‖ ≤ 4*‖x‖ ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ C
  intro x hx
  have hpoint := hh.2.2 x ((Metric.closedBall_subset_closedBall hδr) hx)
  have hzero : (0:ℝ × ℝ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hLip := hh.2.1.dist_le_mul (W x) hpoint.1 0 hzero
  have hDW : ‖D (W x)‖ ≤ (1/2:ℝ)*‖W x‖ := by
    simpa [dist_eq_norm,hh.1] using hLip
  have hEq : W x + D (W x) = c⁻¹ • x := by
    dsimp [D]
    rw [hpoint.2.1]
    abel
  have htri : ‖W x‖ ≤ ‖c⁻¹ • x‖ + ‖D (W x)‖ := by
    have ht := norm_sub_le (c⁻¹ • x) (D (W x))
    have heq : c⁻¹ • x - D (W x) = W x := by rw [← hEq]; abel
    simpa [heq] using ht
  have hnorm : ‖W x‖ ≤ 4*‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc0)] at htri
    have hm := mul_le_mul_of_nonneg_right hinv (norm_nonneg x)
    nlinarith
  have hxnorm : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  have hwsmall : W x ∈ Metric.ball (0:ℝ × ℝ) ε := by
    rw [Metric.mem_ball,dist_zero_right]
    nlinarith
  have hs := hside d hd hdhalf φ (W x) hwsmall
  change (0 ≤ (H (W x)).1 ↔ 0 ≤ (W x).1) ∧
    (0 < (H (W x)).1 ↔ 0 < (W x).1) at hs
  rw [hpoint.2.1] at hs
  exact ⟨hpoint.2.1,hpoint.2.2.1,hs.1.symm,hs.2.symm,hnorm,hpoint.2.2.2⟩

/-- The full actual native horizontal chart has a uniform quadratic Taylor
remainder about its exact c-scaled identity on the critical branch. -/
theorem criticalBranch_native_horizontal_uniform_quadratic :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
        ‖nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal w -
          realizationCriticalParameter d • w‖ ≤ C*‖w‖^2 := by
  obtain ⟨ε,C,hε,hC,hjets⟩ := criticalBranch_native_horizontal_jets 2
  refine ⟨ε,C,hε,hC,?_⟩
  intro d hd hdhalf φ w hw
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  let H := nativeBoundaryHorizontal c θ
  let S : Set (ℝ × ℝ) := Metric.ball 0 ε
  have hc : 0 < c := by have hh := realizationCriticalParameter_ge_half hdhalf; linarith
  have hc1 : c < 1 :=
    (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hH0 : H 0 = 0 := by
    simp [H,nativeBoundaryHorizontal,articleHorizontalProjection,articleAnnulusVerticalParam,
      articleAnnulusVerticalCoordinates,articleActualAnnulusChart_center hc hc1]
  have hder : fderiv ℝ H 0 = c • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    let q : ℝ × ℝ := (Real.artanh c,θ)
    let F := articleHorizontalProjection (articleAnnulusVerticalParam c θ)
    have hdF : HasFDerivAt F (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
      articleAnnulusVerticalParam_horizontal_hasFDerivAt hc hc1 θ
    have hdT : HasFDerivAt (fun v : ℝ × ℝ => q+v) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
      simpa using (hasFDerivAt_id (0:ℝ × ℝ)).const_add q
    have hdF' : HasFDerivAt F (c • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (q+0) := by simpa using hdF
    have hh := hdF'.comp 0 hdT
    have he : (fun v : ℝ × ℝ => F (q+v)) = H := by
      funext v
      cases v
      rfl
    change HasFDerivAt (fun v => F (q+v)) _ 0 at hh
    rw [he] at hh
    simpa only [ContinuousLinearMap.comp_id] using hh.fderiv
  have hs (v : ℝ × ℝ) (hv : v ∈ S) : ContDiffAt ℝ 3 H v := hjets d hd hdhalf φ v hv |>.1
  have hb (v : ℝ × ℝ) (hv : v ∈ S) : ‖fderiv ℝ (fderiv ℝ H) v‖ ≤ C := by
    have he : ‖fderiv ℝ (fderiv ℝ H) v‖ = ‖iteratedFDeriv ℝ 2 H v‖ := by
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    rw [he]
    exact (hjets d hd hdhalf φ v hv).2
  have hl (u : ℝ × ℝ) (hu : u ∈ S) (v : ℝ × ℝ) (hv : v ∈ S) :
      ‖fderiv ℝ H u-fderiv ℝ H v‖ ≤ C*‖u-v‖ :=
    (convex_ball (0:ℝ × ℝ) ε).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hs z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      hb hv hu
  have ht := convex_taylor_remainder_bound (convex_ball (0:ℝ × ℝ) ε) H
    (fun z hz => (hs z hz).differentiableAt (by norm_num)) hC.le hl (Metric.mem_ball_self hε) hw
  simpa [hH0,hder] using ht

/-- Quantitative nonlinear inversion: the same actual physical inverse has
uniform jets and differs from its exact linearization only quadratically. -/
theorem criticalBranch_physical_inverse_uniform_quadratic (k : ℕ) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ,
        H (W x) = x ∧ ContDiffAt ℝ k W x ∧
        (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) ∧
        ‖W x‖ ≤ 4*‖x‖ ∧ ‖c • W x-x‖ ≤ C*‖x‖^2 ∧
        ∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ C := by
  obtain ⟨r,δ₀,B,hr,hδ₀,hB,hW⟩ := criticalBranch_physical_inverse_uniform_halfDisk_jets k
  obtain ⟨ε,A,hε,hA,hH⟩ := criticalBranch_native_horizontal_uniform_quadratic
  let δ := min δ₀ (ε/8)
  let C := B+16*A
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ₀' : δ ≤ δ₀ := min_le_left _ _
  have hδε : δ ≤ ε/8 := min_le_right _ _
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := invFunOn (fun w => w+D w) (Metric.ball (0:ℝ × ℝ) r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  change ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ,
    H (W x) = x ∧ ContDiffAt ℝ k W x ∧
    (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) ∧
    ‖W x‖ ≤ 4*‖x‖ ∧ ‖c • W x-x‖ ≤ C*‖x‖^2 ∧
    ∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ C
  intro x hx
  have hw := hW d hd hdhalf φ x ((Metric.closedBall_subset_closedBall hδ₀') hx)
  change H (W x) = x ∧ ContDiffAt ℝ k W x ∧
    (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) ∧
    ‖W x‖ ≤ 4*‖x‖ ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j W x‖ ≤ B at hw
  have hxnorm : ‖x‖ ≤ δ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
  have hwsmall : W x ∈ Metric.ball (0:ℝ × ℝ) ε := by
    rw [Metric.mem_ball,dist_zero_right]
    nlinarith [hw.2.2.2.2.1]
  have ht := hH d hd hdhalf φ (W x) hwsmall
  change ‖H (W x)-c • W x‖ ≤ A*‖W x‖^2 at ht
  rw [hw.1,norm_sub_rev] at ht
  have hsquare : ‖W x‖^2 ≤ (4*‖x‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hw.2.2.2.2.1 2
  refine ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2.1,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hsquare hA.le
    dsimp [C]
    nlinarith [sq_nonneg ‖x‖]
  · intro j hj
    exact (hw.2.2.2.2.2 j hj).trans (by dsimp [C]; linarith [hA])


end SteklovLean.Realization.Finite
