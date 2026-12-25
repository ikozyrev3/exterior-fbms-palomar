module

public import SteklovLean.Realization.Analytic.AuxiliaryCoefficients
public import SteklovLean.Realization.Analytic.CollarSheetOperator
public import SteklovLean.Realization.Analytic.DoublingEndOperator

@[expose] public section

/-! **prop:operator, patches in other coordinates.** The comparison of the operators and of the conormals for charts that are close to a patch of the critical catenoid (`CloseCharts`), read in new
coordinates `ψ` of the patch: `closeCharts_comp`. For polar coordinates at a centre the lines `{v₀ = const}` are the circles about the centre, so the conormals are those along the cut. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- Composition of a bounded function with a bounded change of coordinates. -/
theorem C3Bound.comp_bounded {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {D E : Set (ℝ × ℝ)} {g : ℝ × ℝ → G} {ψ : ℝ × ℝ → ℝ × ℝ} {M B : ℝ} (hD : IsOpen D) (hE : IsOpen E) (hg : C3Bound E M g)
    (hM : 0 ≤ M) (hψ : C3Bound D B ψ) (hB : 1 ≤ B) (m : MapsTo ψ D E) : C3Bound D (6 * M * B ^ 3) fun v => g (ψ v) := by
  have := C3Bound.dilation (g := g) (ρ := 1) hD hE one_pos hg.smooth hM hψ hB (fun p hp => by rw [one_smul]; exact m hp) fun j hj p hp => by
    rw [one_pow, one_mul, one_smul]; exact hg.bound j hj _ (m hp)
  simpa only [one_smul] using this

/-- The Jacobian of a map of the plane. -/
def planeJac (ψ : ℝ × ℝ → ℝ × ℝ) (v : ℝ × ℝ) : ℝ := (fderiv ℝ ψ v (1, 0)).1 * (fderiv ℝ ψ v (0, 1)).2 - (fderiv ℝ ψ v (1, 0)).2 * (fderiv ℝ ψ v (0, 1)).1

/-- The metric determinant in new coordinates. -/
theorem gdet_comp {Y : ℝ × ℝ → ExteriorAmbient} {ψ : ℝ × ℝ → ℝ × ℝ} (w w' : Fin 6 → ℝ × ℝ → ℝ) {v : ℝ × ℝ} (hY : DifferentiableAt ℝ Y (ψ v)) (hψ : DifferentiableAt ℝ ψ v) :
    gdet (entries (jetOf fun v => Y (ψ v)) w v) = planeJac ψ v ^ 2 * gdet (entries (jetOf Y) w' (ψ v)) := by
  have e (x : ℝ × ℝ) : fderiv ℝ (fun v => Y (ψ v)) v x = (fderiv ℝ ψ v x).1 • fderiv ℝ Y (ψ v) (1, 0) + (fderiv ℝ ψ v x).2 • fderiv ℝ Y (ψ v) (0, 1) := by
    have h : fderiv ℝ (fun v => Y (ψ v)) v = (fderiv ℝ Y (ψ v)).comp (fderiv ℝ ψ v) := (hY.hasFDerivAt.comp v hψ.hasFDerivAt).fderiv
    rw [h, ContinuousLinearMap.comp_apply, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  simp only [gdet, dot, entries, Sum.elim_inl, jetOf, planeJac]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val, e, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **The geometry of a patch of the critical catenoid**, collected: up to a translation the chart divided by its scale, the factor and the metric determinant are controlled by one constant. -/
theorem patch_data : ∃ K : ℝ, 1 ≤ K ∧ ∀ (c t θ r : ℝ) (E : Set (ℝ × ℝ)), IsOpen E → Convex ℝ E → E ⊆ ball 0 1 → 0 < c → c < 1 → (∀ v ∈ E, Real.artanh c ≤ t + r * v.1) → 0 < r → r ≤ 1 →
    let Y := fun v => (patchPhase c t θ r v).1
    let R := annulusRadius c t * r
    0 < R ∧ (∀ v ∈ E, ContDiffAt ℝ 3 Y v) ∧ (∃ c₀, C3Bound E K fun x => R⁻¹ • (Y x - c₀)) ∧ C3Bound E K (fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y v))) ∧
    (∀ p ∈ E, 1 ≤ K * articleAuxiliaryRadialOmegaAmbient (Y p)) ∧ ∀ (w : Fin 6 → ℝ × ℝ → ℝ), ∀ p ∈ E, R ^ 4 ≤ K * gdet (entries (jetOf Y) w p) := by
  obtain ⟨B₁, hB₁, geo⟩ := patch_geometry
  obtain ⟨B₂, hB₂, fac⟩ := patch_factor
  let K₀ := 81 + 2 * B₁ + 2 * B₂
  have hK₀ : 1 ≤ K₀ := by simp only [K₀]; linarith
  refine ⟨K₀, hK₀, ?_⟩
  intro c t θ r D hD hDc hDb c0 hc1 htD hr hr1 Y R
  have l0 := annulusRadius_pos c0 hc1 t
  have R0 : 0 < R := by positivity
  have far (v) (hv : v ∈ D) : 1 ≤ ‖(patchPhase c t θ r v).1‖ := annulusPosition_norm_ge_one_of_boundary c0 hc1 (htD v hv)
  have g (v) (hv : v ∈ D) := geo c t θ r c0 hc1 hr hr1 v (hDb hv)
  have f (v) (hv : v ∈ D) := fac c t θ r c0 hc1 hr hr1 v (hDb hv) (far v hv)
  have cY (v) (hv : v ∈ D) : ContDiffAt ℝ 3 Y v := contDiffAt_fst.comp v (g v hv).1
  have sY : ContDiffOn ℝ 3 Y D := fun v hv => (cY v hv).contDiffWithinAt
  have cw : C3Bound D B₂ fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y v)) :=
    (⟨fun v hv => (f v hv).1.contDiffWithinAt, fun j hj v hv => (f v hv).2.1 j hj⟩ : C3Bound D B₂ fun v => articleAuxiliaryRadialOmegaAmbient (Y v)).clm hD
      scalarEmb.toContinuousLinearMap scalarEmb.norm_toContinuousLinearMap_le
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, ∀ v ∈ D, ‖Y v - c₀‖ ≤ 2 * B₁ * R := by
    rcases D.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · exact ⟨0, fun v hv => absurd hv (notMem_empty v)⟩
    · refine ⟨Y v₀, fun v hv => ?_⟩
      have := hDc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Y) (C := B₁ * R) (fun x hx => (cY x hx).differentiableAt (by norm_num))
        (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact (g x hx).2.2.1 1 le_rfl (by norm_num)) hv₀ hv
      have d : ‖v - v₀‖ ≤ 2 := by
        have a := mem_ball_zero_iff.mp (hDb hv)
        have b := mem_ball_zero_iff.mp (hDb hv₀)
        linarith [norm_sub_le v v₀]
      have := this.trans (mul_le_mul_of_nonneg_left d (by positivity))
      linarith
  have ri : 0 ≤ R⁻¹ := by positivity
  refine ⟨R0, cY, ⟨c₀, ?_⟩, cw.mono (by simp only [K₀]; linarith), fun p hp => (f p hp).2.2.trans (mul_le_mul_of_nonneg_right (by simp only [K₀]; linarith) (articleAuxiliaryRadialOmegaProfile_pos _).le),
    fun w p hp => ?_⟩
  · have : C3Bound D (2 * B₁ * R) fun x => Y x - c₀ := by
      refine ⟨sY.sub contDiffOn_const, fun j hj p hp => ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · rw [norm_iteratedFDeriv_zero]; exact hc₀ p hp
      · have e : iteratedFDeriv ℝ j (fun x => Y x - c₀) p = iteratedFDeriv ℝ j Y p - iteratedFDeriv ℝ j (fun _ => c₀) p :=
          iteratedFDeriv_sub_apply ((cY p hp).of_le (by exact_mod_cast hj)) contDiffAt_const
        rw [e, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
        refine ((g p hp).2.2.1 j h1 hj).trans ?_
        have : 0 ≤ B₁ * R := by positivity
        change B₁ * R ≤ _
        linarith
    refine (this.smul hD ri).mono ?_
    have : R⁻¹ * (2 * B₁ * R) = 2 * B₁ := by field_simp
    rw [this]; simp only [K₀]; linarith
  · rw [patch_det c0 hc1 t θ r w p ((cY p hp).differentiableAt (by norm_num))]
    have s1 : |r * p.1| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_mul hr1 ((norm_fst_le p).trans (mem_ball_zero_iff.mp (hDb hp)).le) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h1 : R ≤ 3 * (r * annulusRadius c (t + r * p.1)) := by
      have := mul_le_mul_of_nonneg_left (radius_ratio c0 hc1 (t := t) s1) hr.le
      simp only [R]; linarith
    have h2 := pow_le_pow_left₀ R0.le h1 4
    rw [mul_pow (3 : ℝ)] at h2
    have k81 : (3 : ℝ) ^ 4 ≤ K₀ := by simp only [K₀]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_right k81 (pow_nonneg (mul_nonneg hr.le (annulusRadius_pos c0 hc1 _).le) 4))

/-- The coefficients of the auxiliary conormal `Ω⁻¹ η` along the lines `{v₀ = const}` differ by `e` in `C^{1,α}`, at the scale `R`. -/
def AuxComparison (α R e : ℝ) (D : Set (ℝ × ℝ)) (Y Y' : ℝ × ℝ → ExteriorAmbient) : Prop :=
  AuxClose α R e D Y Y' (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)) (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y' v))

/-- A chart with bounded derivatives up to order three, bounded factor and metric determinant bounded below. The constants are not controlled: this is used only for limits at the edge. -/
def RegularChart (D : Set (ℝ × ℝ)) (Y : ℝ × ℝ → ExteriorAmbient) : Prop :=
  ∃ B m : ℝ, 0 ≤ B ∧ 0 < m ∧ C3Bound D B Y ∧ C3Bound D B (fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y v))) ∧
    ∀ p ∈ D, m ≤ gdet (entries (jetOf Y) (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)) p)

theorem C3Bound.const {D : Set (ℝ × ℝ)} (c : ExteriorAmbient) : C3Bound D ‖c‖ fun _ => c := by
  refine ⟨contDiffOn_const, fun j _ p _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact norm_nonneg _

/-- **Charts close to a patch of the critical catenoid, in new coordinates.** `ψ` maps `D` into the patch `E`, is bounded by `B` with three derivatives, and its Jacobian is at least `1/B`. The
constants depend only on `B`. -/
theorem closeCharts_comp (B : ℝ) (hB : 1 ≤ B) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (α c t θ r ε : ℝ) (Y' : ℝ × ℝ → ExteriorAmbient) (ψ : ℝ × ℝ → ℝ × ℝ) (D E : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D →
    IsOpen E → Convex ℝ E → E ⊆ ball 0 1 → 0 < c → c < 1 → (∀ v ∈ E, Real.artanh c ≤ t + r * v.1) → 0 ≤ α → α ≤ 1 → 0 < r → r ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
    MapsTo ψ D E → C3Bound D B ψ → (∀ p ∈ D, 1 ≤ B * |planeJac ψ p|) → CloseCharts (annulusRadius c t * r) ε E (fun v => (patchPhase c t θ r v).1) Y' →
    ChartComparison α (annulusRadius c t * r) (C * ε) D (fun v => (patchPhase c t θ r (ψ v)).1) (fun v => Y' (ψ v)) ∧
    AuxComparison α (annulusRadius c t * r) (C * ε) D (fun v => (patchPhase c t θ r (ψ v)).1) (fun v => Y' (ψ v)) ∧
    RegularChart D (fun v => (patchPhase c t θ r (ψ v)).1) ∧ RegularChart D fun v => Y' (ψ v) := by
  obtain ⟨K₁, hK₁, geo⟩ := patch_data
  obtain ⟨C, N, hC, main⟩ := chart_perturbation
  obtain ⟨C', N', hC', aux⟩ := chart_aux_perturbation
  obtain ⟨C₃, N₃, hC₃, cmp⟩ := chart_comparable
  let Q := 6 * B ^ 3
  have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ hB
  have hQ : 1 ≤ Q := by simp only [Q]; linarith
  let K₀ := 2 * (Q * K₁) * B ^ 2
  have B2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have QK : 0 ≤ Q * K₁ := by positivity
  have hQK : 2 * (Q * K₁) ≤ K₀ := le_mul_of_one_le_right (by positivity) B2
  have hK₀ : 1 ≤ K₀ := by have := one_le_mul_of_one_le_of_one_le hQ hK₁; linarith
  have P0 : 0 < C * K₀ ^ N * (2 * Q) := by positivity
  have P0' : 0 < C' * K₀ ^ N' * (2 * Q) := by positivity
  obtain ⟨P, hP⟩ : ∃ P, P = (4 * K₀) ^ (N₃ + 1) := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  have P3 : 0 < C₃ * P * (2 * Q) := by positivity
  set T := C * K₀ ^ N * (2 * Q) + C' * K₀ ^ N' * (2 * Q) + C₃ * P * (2 * Q) with hT
  have T0 : 0 < T := by positivity
  refine ⟨T⁻¹, T, by positivity, T0.le, ?_⟩
  intro α c t θ r ε Y' ψ D E hD hDc hE hEc hEb c0 hc1 htE hα hα1 hr hr1 hε hεε m hψ hJ ⟨cl₁, cl₂⟩
  obtain ⟨R0, cY, ⟨c₀, gY⟩, gw, gw0, gd⟩ := geo c t θ r E hE hEc hEb c0 hc1 htE hr hr1
  let Y := fun v => (patchPhase c t θ r v).1
  let R := annulusRadius c t * r
  change 0 < R at R0
  have hhd := hd_nonneg (Y := ℝ × ℝ) α
  have two : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have ri : 0 ≤ R⁻¹ := by positivity
  have dψ (p) (hp : p ∈ D) : DifferentiableAt ℝ ψ p := (hψ.smooth.contDiffAt (hD.mem_nhds hp)).differentiableAt (by norm_num)
  have K1 : 0 ≤ K₁ := by linarith
  have cq (x : ℝ) : 6 * x * B ^ 3 = Q * x := by simp only [Q]; ring
  have hY : C3Bound D K₀ fun x => R⁻¹ • (Y (ψ x) - c₀) := (C3Bound.comp_bounded hD hE gY K1 hψ hB m).mono (by rw [cq]; linarith)
  have cw : C3Bound D (Q * K₁) fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y (ψ v))) := (C3Bound.comp_bounded hD hE gw K1 hψ hB m).mono (cq _).le
  have dl₁ : C3Bound D (Q * (ε * R)) fun v => Y' (ψ v) - Y (ψ v) := (C3Bound.comp_bounded hD hE cl₁ (by positivity) hψ hB m).mono (cq _).le
  have dl₂ : C3Bound D (Q * ε) fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y' (ψ v))) - scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y (ψ v))) :=
    (C3Bound.comp_bounded hD hE cl₂ hε hψ hB m).mono (cq _).le
  have sY : ContDiffOn ℝ 3 (fun v => Y (ψ v)) D := fun v hv => ((cY _ (m hv)).comp v (hψ.smooth.contDiffAt (hD.mem_nhds hv))).contDiffWithinAt
  have sY' : ContDiffOn ℝ 3 (fun v => Y' (ψ v)) D := (dl₁.smooth.add sY).congr fun v _ => (sub_add_cancel (Y' (ψ v)) (Y (ψ v))).symm
  have sw' : ContDiffOn ℝ 3 (fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y' (ψ v)))) D := (dl₂.smooth.add cw.smooth).congr fun v _ => (sub_add_cancel _ _).symm
  let w := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y (ψ v))
  let w' := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y' (ψ v))
  have hd' : C3Bound D (2 * Q * ε) fun x => R⁻¹ • ((Y' (ψ x) - c₀) - (Y (ψ x) - c₀)) := by
    refine ((dl₁.smul hD ri).congr hD fun x _ => by rw [sub_sub_sub_cancel_right]).mono ?_
    have : R⁻¹ * (Q * (ε * R)) = Q * ε := by field_simp
    have : 0 ≤ Q * ε := by positivity
    linarith
  have hdet (p) (hp : p ∈ D) : R ^ 4 ≤ K₀ * gdet (entries (jetOf fun v => Y (ψ v)) w p) := by
    rw [gdet_comp w w ((cY _ (m hp)).differentiableAt (by norm_num)) (dψ p hp)]
    have h1 := gd w _ (m hp)
    change R ^ 4 ≤ K₁ * gdet (entries (jetOf Y) w (ψ p)) at h1
    have h2 : 1 ≤ B ^ 2 * planeJac ψ p ^ 2 := by
      have := one_le_pow₀ (hJ p hp) (n := 2)
      rwa [mul_pow, sq_abs] at this
    have h3 : 0 ≤ K₁ * gdet (entries (jetOf Y) w (ψ p)) := (by positivity : 0 ≤ R ^ 4).trans h1
    have h4 : 1 ≤ 2 * Q := by linarith
    calc R ^ 4 ≤ 1 * (K₁ * gdet (entries (jetOf Y) w (ψ p))) := by rwa [one_mul]
      _ ≤ (2 * Q * (B ^ 2 * planeJac ψ p ^ 2)) * (K₁ * gdet (entries (jetOf Y) w (ψ p))) := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le h4 h2) h3
      _ = _ := by simp only [K₀]; ring
  have w0 (p) : w 0 p = articleAuxiliaryRadialOmegaAmbient (Y (ψ p)) := by simp [w, scalarJet, jetOf, scalarEmb]
  have hw (j) : HB D (hd α) K₀ (w j) := (HB_jetOf hα hα1 QK hDc hD cw.smooth cw.bound 0 j).mono hhd (by linarith)
  have hw0 (p) (hp : p ∈ D) : 1 ≤ K₀ * w 0 p := by
    rw [w0]
    refine (gw0 _ (m hp)).trans (mul_le_mul_of_nonneg_right ?_ (articleAuxiliaryRadialOmegaProfile_pos _).le)
    have := le_mul_of_one_le_left K1 hQ
    linarith
  have hww (j) : HB D (hd α) (2 * Q * ε) fun p => w j p - w' j p := by
    refine ((HB_jetOf hα hα1 (by positivity : 0 ≤ Q * ε) hDc hD dl₂.smooth dl₂.bound 0 j).neg.congr fun p hp => ?_).mono hhd (by linarith)
    rw [jetOf_sub hD (sw'.of_le two) (cw.smooth.of_le two) 0 j hp, neg_sub]
    rfl
  have small₀ : T * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hεε T0.le
    rwa [mul_inv_cancel₀ T0.ne'] at this
  rw [hT] at small₀ ⊢
  have s3 : 0 ≤ C₃ * P * (2 * Q) * ε := by positivity
  have s1 : 0 ≤ C * K₀ ^ N * (2 * Q) * ε := by positivity
  have s2 : 0 ≤ C' * K₀ ^ N' * (2 * Q) * ε := by positivity
  have small₃ : C₃ * P * (2 * Q * ε) ≤ 1 := by linarith
  rw [hP] at small₃
  have small : C * K₀ ^ N * (2 * Q * ε) ≤ 1 := by linarith
  have small' : C' * K₀ ^ N' * (2 * Q * ε) ≤ 1 := by linarith
  have key (M : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ) (hM : 0 ≤ M) (hu : ∀ j, HB D (hd α) M (u j)) := main α R K₀ (2 * Q * ε) M D (fun x => Y (ψ x) - c₀) (fun x => Y' (ψ x) - c₀) w w' u hD hDc hα hα1 R0 hK₀
    (by positivity) small hM hY hd' (fun p hp => by rw [entries_sub_const]; exact hdet p hp) hw hw0 hww hu
  obtain ⟨-, a2, a3, -⟩ := key 0 (fun _ _ => 0) le_rfl fun _ => ⟨fun p _ => by simp, fun p _ q _ => by simp⟩
  rw [entries_sub_const] at a2
  refine ⟨ChartComparison.mono (e := C * K₀ ^ N * (2 * Q) * ε) ⟨isJet_jetOf hD (sY'.of_le two), isJet_jetOf hD (sw'.of_le two) 0, a2, a3, fun M u hM hu => ?_⟩ (by linarith), fun v₀ => ?_, ?_⟩
  · obtain ⟨-, -, -, a4, a5⟩ := key M u hM hu
    rw [entries_sub_const, entries_sub_const, ← mul_assoc (C * K₀ ^ N) (2 * Q) ε] at a4 a5
    exact ⟨a4, a5⟩
  · obtain ⟨a4, a5⟩ := aux α R K₀ (2 * Q * ε) D (fun x => Y (ψ x) - c₀) (fun x => Y' (ψ x) - c₀) w w' hD hDc hα hα1 R0 hK₀ (by positivity) small' hY hd'
      (fun p hp => by rw [entries_sub_const]; exact hdet p hp) hw hw0 hww (isJet_jetOf hD (cw.smooth.of_le two) 0) (isJet_jetOf hD (sw'.of_le two) 0) v₀
    simp only [entries_sub_const] at a4 a5
    exact ⟨a4.mono' (by linarith), a5.mono' (by linarith)⟩
  · have bY : C3Bound D (R * K₀ + ‖c₀‖) fun v => Y (ψ v) := ((hY.smul hD R0.le).add hD (C3Bound.const c₀)).congr hD fun v _ => by
      simp only [smul_inv_smul₀ R0.ne', sub_add_cancel]
    have bY' : C3Bound D (Q * (ε * R) + (R * K₀ + ‖c₀‖)) fun v => Y' (ψ v) := (dl₁.add hD bY).congr hD fun v _ => (sub_add_cancel _ _).symm
    have bw' : C3Bound D (Q * ε + Q * K₁) fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y' (ψ v))) := (dl₂.add hD cw).congr hD fun v _ => (sub_add_cancel _ _).symm
    have H := (cmp α R K₀ (2 * Q * ε) D (fun x => Y (ψ x) - c₀) (fun x => Y' (ψ x) - c₀) w w' hD hDc hα hα1 R0 hK₀ (by positivity) small₃ hY hd'
      (fun p hp => by rw [entries_sub_const]; exact hdet p hp) hw hw0 hww).2.2
    have n0 := norm_nonneg c₀
    have K00 : 0 < K₀ := by linarith
    refine ⟨⟨(R * K₀ + ‖c₀‖) + Q * K₁, R ^ 4 / K₀, by positivity, by positivity, bY.mono (by linarith), cw.mono (by linarith [mul_nonneg R0.le K00.le]), fun p hp => ?_⟩,
      ⟨(Q * (ε * R) + (R * K₀ + ‖c₀‖)) + (Q * ε + Q * K₁), R ^ 4 / (4 * K₀), by positivity, by positivity, bY'.mono ?_, bw'.mono ?_, fun p hp => ?_⟩⟩
    · rw [div_le_iff₀ K00, mul_comm]; exact hdet p hp
    · have : 0 ≤ Q * ε := by positivity
      linarith
    · have : 0 ≤ Q * (ε * R) := by positivity
      linarith [mul_nonneg R0.le K00.le]
    · have d := H.det' p hp
      have sc : gdet (entries (fun k j p => R⁻¹ * jetOf (fun x => Y' (ψ x) - c₀) k j p) w' p) = (R⁻¹ ^ 2) ^ 2 * gdet (entries (jetOf fun x => Y' (ψ x) - c₀) w' p) := by
        simp only [gdet, dot, entries, Sum.elim_inl]
        ring
      rw [sc, entries_sub_const] at d
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ R ^ 4)
      have e : R ^ 4 * (4 * K₀ * ((R⁻¹ ^ 2) ^ 2 * gdet (entries (jetOf fun x => Y' (ψ x)) w' p))) = gdet (entries (jetOf fun x => Y' (ψ x)) w' p) * (4 * K₀) := by field_simp
      rw [e, mul_one] at this
      exact this


end Steklov.Realization.Analytic.Jets
