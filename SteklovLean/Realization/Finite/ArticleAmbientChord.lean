module

public import SteklovLean.Realization.Finite.ArticleSeamGap

@[expose] public section

/-! Metric comparison for moving full and boundary centres of the actual annulus. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

theorem chord_sq_cos (θ : Real.Angle) : angleChord θ ^ 2 = 2 - 2 * θ.cos := by
  unfold angleChord
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp
  nlinarith [Real.Angle.cos_sq_add_sin_sq θ]

variable {c : ℝ}

theorem cylinder_position_components (p : HalfCylinder (Real.artanh c)) :
    annulusCylinderPosition c p = WithLp.toLp 2 ![
      annulusRadius c p.1 * Real.Angle.cos p.2,
      annulusRadius c p.1 * Real.Angle.sin p.2,annulusHeight c p.1] := by
  obtain ⟨t,θ⟩ := p
  obtain ⟨a,rfl⟩ := Quotient.exists_rep θ
  rw [annulusCylinderPosition_coe]
  rfl

theorem ambient_chord_identity (p q : HalfCylinder (Real.artanh c)) :
    dist (annulusCylinderPosition c p) (annulusCylinderPosition c q) ^ 2 =
      (annulusRadius c q.1 - annulusRadius c p.1)^2 +
      annulusRadius c p.1 * annulusRadius c q.1 * angleChord (q.2-p.2)^2 +
      (neckScale c * ((q.1 : ℝ)-p.1))^2 := by
  have aux (a b : Real.Angle) (r s : ℝ) :
      (r*a.cos-s*b.cos)^2 + (r*a.sin-s*b.sin)^2 =
      (s-r)^2 + r*s*angleChord (b-a)^2 := by
    rw [chord_sq_cos,sub_eq_add_neg b a,Real.Angle.cos_add,Real.Angle.cos_neg,Real.Angle.sin_neg]
    linear_combination r^2 * (Real.Angle.cos_sq_add_sin_sq a) +
      s^2 * (Real.Angle.cos_sq_add_sin_sq b)
  rw [dist_eq_norm,cylinder_position_components,cylinder_position_components,
    sphereChart_norm_sq_coords]
  refine (congrArg (fun z : ℝ => z + (annulusHeight c p.1 - annulusHeight c q.1)^2)
    (aux p.2 q.2 (annulusRadius c p.1) (annulusRadius c q.1))).trans ?_
  dsimp only
  unfold annulusHeight
  ring

theorem ambient_chord_lower (hn : 1/4 ≤ neckScale c)
    (p q : HalfCylinder (Real.artanh c)) :
    cylinderPoleChordSeparation p q ≤
      8 * dist (annulusCylinderPosition c p) (annulusCylinderPosition c q) := by
  let D := dist (annulusCylinderPosition c p) (annulusCylinderPosition c q)
  let A := angleChord (q.2-p.2)
  have hD : 0 ≤ D := dist_nonneg
  have ha : 0 ≤ A := norm_nonneg _
  have hn' : 0 ≤ neckScale c := by linarith
  have hr (t : ℝ) : 1/4 ≤ annulusRadius c t :=
    hn.trans (le_mul_of_one_le_right hn' (Real.one_le_cosh _))
  have hprod := mul_le_mul (hr p.1) (hr q.1) (by norm_num) (by linarith [hr p.1])
  have he : D^2 = (annulusRadius c q.1-annulusRadius c p.1)^2 +
      annulusRadius c p.1 * annulusRadius c q.1 * A^2 +
      (neckScale c * ((q.1 : ℝ)-p.1))^2 := ambient_chord_identity p q
  have hx := mul_le_mul_of_nonneg_right hprod (sq_nonneg A)
  have hb := sq_nonneg (annulusRadius c q.1 - annulusRadius c p.1)
  have hθ : A ≤ 4*D := by
    apply (sq_le_sq₀ ha (by positivity)).mp
    nlinarith [sq_nonneg (neckScale c * ((q.1 : ℝ)-p.1))]
  have ht : |(q.1 : ℝ)-p.1| ≤ 4*D := by
    have h : |neckScale c * ((q.1 : ℝ)-p.1)| ≤ D := by
      rw [← abs_of_nonneg hD,← sq_le_sq]
      nlinarith [sq_nonneg A]
    rw [abs_mul,abs_of_nonneg hn'] at h
    linarith [mul_le_mul_of_nonneg_right hn (abs_nonneg ((q.1 : ℝ)-p.1))]
  exact (add_le_add ht hθ).trans (by unfold D; linarith)

theorem radial_increment {s t : ℝ} (hn : 0 < neckScale c) (h : |t-s| ≤ 1) :
    |annulusRadius c t - annulusRadius c s| ≤ 2 * annulusRadius c s * |t-s| := by
  have H (x y : ℝ) (hxy : |x-y| ≤ 1) :
      |Real.exp x - Real.exp y| ≤ Real.exp y * (2*|x-y|) := by
    have e : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x-y)-1) := by
      rw [mul_sub,← Real.exp_add,add_sub_cancel,mul_one]
    rw [e,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le hxy) (Real.exp_pos _).le
  have he := H t s h
  have hf := H (-t) (-s) (by rw [neg_sub_neg,abs_sub_comm]; exact h)
  rw [neg_sub_neg,abs_sub_comm s t] at hf
  unfold annulusRadius
  rw [← mul_sub,abs_mul,abs_of_pos hn,Real.cosh_eq,Real.cosh_eq]
  have ha := (abs_add_le (Real.exp t-Real.exp s) (Real.exp (-t)-Real.exp (-s))).trans
    (add_le_add he hf)
  rw [show (Real.exp t + Real.exp (-t))/2 - (Real.exp s + Real.exp (-s))/2 =
    ((Real.exp t-Real.exp s)+(Real.exp (-t)-Real.exp (-s)))/2 by ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left ha hn.le]

theorem ambient_chord_upper (hn : 0 < neckScale c)
    (p q : HalfCylinder (Real.artanh c)) {ε : ℝ} (hε : ε ≤ 1)
    (h : cylinderPoleChordSeparation p q ≤ ε) :
    dist (annulusCylinderPosition c p) (annulusCylinderPosition c q) ≤
      3 * annulusRadius c p.1 * ε := by
  let A := angleChord (q.2-p.2)
  let r := annulusRadius c p.1
  let s := annulusRadius c q.1
  have ha : 0 ≤ A := norm_nonneg _
  change |(q.1 : ℝ)-p.1| + A ≤ ε at h
  have ht : |(q.1 : ℝ)-p.1| ≤ ε := by linarith
  have h0 : 0 ≤ ε := (abs_nonneg _).trans ht
  have hA : A ≤ ε := by linarith [abs_nonneg ((q.1 : ℝ)-p.1)]
  have hb : neckScale c ≤ r := le_mul_of_one_le_right hn.le (Real.one_le_cosh _)
  have hr := hn.trans_le hb
  have hs : 0 < s := mul_pos hn (Real.cosh_pos _)
  have hd : |s-r| ≤ 2*r*ε := (radial_increment hn (ht.trans hε)).trans
    (mul_le_mul_of_nonneg_left ht (by positivity))
  have hu : s ≤ 3*r := by nlinarith [(abs_le.mp hd).2]
  have H1 := sq_le_sq.mpr (hd.trans (le_abs_self _))
  have H2 : r*s*A^2 ≤ r*(3*r)*ε^2 := by gcongr
  have H3 : (neckScale c * ((q.1 : ℝ)-p.1))^2 ≤ (r*ε)^2 := by
    apply sq_le_sq.mpr
    rw [abs_mul,abs_of_pos hn,abs_of_nonneg (by positivity : 0 ≤ r*ε)]
    gcongr
  apply (sq_le_sq₀ dist_nonneg (show 0 ≤ 3*r*ε by positivity)).mp
  rw [ambient_chord_identity]
  change (s-r)^2 + r*s*A^2 + _ ≤ (3*r*ε)^2
  linarith [sq_nonneg (r*ε)]

theorem waist_chord_ambient {G : ℝ} (hg : 0 < G) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      let c := realizationCriticalParameter d
      ∀ p q : HalfCylinder (Real.artanh c), (p.1 : ℝ) ≤ realizationCriticalHeight d + 2 →
      cylinderPoleChordSeparation p q ≤ τ →
      dist (annulusCylinderPosition c p) (annulusCylinderPosition c q) < Real.sqrt τ := by
  let L := Real.exp (Real.artanh (Real.sqrt (1/2)) + 2)
  have hL : 0 < L := Real.exp_pos _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
    exp_reciprocal_eventually_le_pow 10 hg (show 0 < 6*L by positivity)]
    with d hd hd1 hpow v hv τ c p q hp hq
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have ht1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hs : Real.sqrt τ ≤ Real.exp ((-G/2)/d) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(Real.exp_pos _).le,?_⟩
    rw [sq,← Real.exp_add,← add_div,add_halves]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv hd.le)
  unfold realizationCriticalHeight at hp
  rw [one_div] at hp
  have hr : annulusRadius c p.1 ≤ L * d⁻¹ ^ 10 :=
    (finiteDoublingAnnulus_scale_bound_of_end_window hd hd1 one_pos le_rfl p.1.property hp).2.1
  have hn : 0 < neckScale c := lt_of_lt_of_le (by norm_num) (critical_neck_lower hd hd1)
  refine (ambient_chord_upper hn p q ht1 hq).trans_lt ?_
  have hB : 3 * annulusRadius c p.1 * Real.sqrt τ < 1 := by
    calc
      _ ≤ 3 * (L * d⁻¹ ^ 10) * Real.sqrt τ := by gcongr
      _ = 3*L*Real.sqrt τ / d^10 := by rw [inv_pow,div_eq_mul_inv]; ring
      _ < 1 := (div_lt_one (by positivity)).mpr (by
        linarith [mul_le_mul_of_nonneg_left hs hL.le,show 0 < d^10 by positivity])
  have H := mul_lt_mul_of_pos_right hB (Real.sqrt_pos.mpr ht)
  rw [mul_assoc,Real.mul_self_sqrt ht.le,one_mul] at H
  exact H

variable {U V : Type}

def centreDistance (p q : HalfCylinder (Real.artanh c)) :=
  dist (annulusCylinderPosition c p) (annulusCylinderPosition c q)

theorem gap_ambient_disjoint {d ε R : ℝ} (hd : 0 < d) (hd1 : d < 1/2)
    {A : FiniteDoublingData (realizationCriticalParameter d) U V}
    (hg : seamGap A ε) (hr : 8*R < ε) :
    Pairwise fun i j => Disjoint {x | centreDistance (seamPole A i) x ≤ R}
      {x | centreDistance (seamPole A j) x ≤ R} := by
  intro i j hij
  refine disjoint_left.mpr ?_
  intro x hi hj
  have h := (hg.2 i j hij).trans
    (ambient_chord_lower (critical_neck_lower hd hd1) (seamPole A i) (seamPole A j))
  have he : centreDistance (seamPole A i) (seamPole A j) ≤ R+R :=
    (dist_triangle_right _ _ (annulusCylinderPosition _ x)).trans (add_le_add hi hj)
  unfold centreDistance at he
  linarith [dist_nonneg (x := annulusCylinderPosition _ (seamPole A i)) (y := annulusCylinderPosition _ (seamPole A j))]

theorem ambient_shell_separation {G ε : ℝ} (hg : 0 < G) (he : 0 < ε) (he1 : ε ≤ 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, seamGap A ε →
      ∀ j q, Real.sqrt τ ≤ centreDistance (seamPole A j) q →
        centreDistance (seamPole A j) q ≤ 16 * Real.sqrt τ →
        poleSeparated A τ q ∧ (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
  filter_upwards [waist_chord_ambient hg,waist_eventually_small hg
    (show 0 < ε/256 by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d H hs hd hd1 v hv τ A hgap j q hlo hhi
  have hr : Real.sqrt τ ≤ ε/256 := hs _ hv
  have hp := hgap.1 j
  have hn := critical_neck_lower hd hd1
  have hu : cylinderPoleChordSeparation (seamPole A j) q ≤ ε :=
    (ambient_chord_lower hn _ _).trans (by unfold centreDistance at hhi; linarith)
  have hτ : τ ≤ ε := by
    rw [← Real.sq_sqrt (show 0 ≤ τ from (finiteDoublingWaistScale_pos _ _).le)]
    nlinarith [Real.sqrt_nonneg τ]
  constructor
  · apply seam_pole_separated A j
    · intro k hk
      linarith [hgap.2 j k hk.symm,cylinder_chord_triangle (seamPole A j) (seamPole A k) q]
    · exact le_of_not_gt (fun h => (H _ hv _ q (by linarith) h.le).not_ge hlo)
  · have ha : |(q.1 : ℝ) - (seamPole A j).1| ≤ ε :=
      (le_add_of_nonneg_right (show 0 ≤ angleChord (q.2 - (seamPole A j).2) from
        norm_nonneg _)).trans hu
    linarith [(abs_le.mp ha).2,hgap.1 j]

end SteklovLean.Realization.Finite.BridgeScale
