module

public import SteklovLean.Realization.Analytic.DoublingSheetOperator
public import SteklovLean.Realization.Analytic.EndOperator
public import SteklovLean.Realization.Finite.DoublingEndPatch
public import SteklovLean.Realization.Finite.DoublingSheetExists

@[expose] public section

/-! **prop:operator on the sheets and the ends of the actual doublings.** On the ends the heights grow like `τ (1+t)/d`, without a bound as `t → ∞`, while the scale is
`λ(t) ≍ e^t`. The graph is Euclidean as long as the height is small compared with `λ(t)`, and the difference of the operators is `C (τ/d) (1+t)/λ(t) ≤ C' (τ/d) e^{-δ t}` for
every `δ < 1`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.FieldChord SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic.Jets
set_option backward.isDefEq.respectTransparency false

/-- The comparison of two charts on `D` at the scale `R`: the second is an immersion, and the operators `R² Ω J Ω⁻¹`, as maps from `C^{2,α}` to `C^{0,α}`, and the normalized
conormals, as maps to `C^{1,α}`, differ by `e`. -/
def ChartComparison (α R e : ℝ) (D : Set (ℝ × ℝ)) (Y Y' : ℝ × ℝ → ExteriorAmbient) : Prop :=
  let w := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)
  let w' := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y' v)
  (∀ k, IsJet D (jetOf Y' k)) ∧ IsJet D w' ∧ (∀ p ∈ D, 0 < gdet (entries (jetOf Y') w' p)) ∧ (∀ p ∈ D, 0 < w' 0 p) ∧
  ∀ (M : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ), 0 ≤ M → (∀ m, HB D (hd α) M (u m)) →
    (HB D (hd α) (e * M) fun p =>
      R ^ 2 * conjJacobi (entries (jetOf Y) w p) (fun m => u m p) - R ^ 2 * conjJacobi (entries (jetOf Y') w' p) fun m => u m p) ∧
    (IsJet D u → ∀ v₀ : ℝ, HB1 {s | (v₀, s) ∈ D} α (e * M) fun s =>
      R * conormal (entries (jetOf Y) w (v₀, s)) (fun m => u m (v₀, s)) - R * conormal (entries (jetOf Y') w' (v₀, s)) fun m => u m (v₀, s))

theorem ChartComparison.mono {α R e e' : ℝ} {D : Set (ℝ × ℝ)} {Y Y' : ℝ × ℝ → ExteriorAmbient} (h : ChartComparison α R e D Y Y') (he : e ≤ e') :
    ChartComparison α R e' D Y Y' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨a1, a2, a3, a4, fun M u hM hu => ?_⟩
  obtain ⟨b1, b2⟩ := a5 M u hM hu
  have le := mul_le_mul_of_nonneg_right he hM
  refine ⟨b1.mono (hd_nonneg α) le, fun hj v₀ => ?_⟩
  obtain ⟨c1, f', c2, c3⟩ := b2 hj v₀
  exact ⟨c1.mono (hd_nonneg α) le, f', c2, c3.mono (hd_nonneg α) le⟩

/-- The comparison depends only on the values of the second chart on the open patch. -/
theorem ChartComparison.congr {α R e : ℝ} {D : Set (ℝ × ℝ)} {Y Y' Z : ℝ × ℝ → ExteriorAmbient} (hD : IsOpen D) (h : ChartComparison α R e D Y Z) (eq : ∀ v ∈ D, Y' v = Z v) :
    ChartComparison α R e D Y Y' := by
  have ev (p) (hp : p ∈ D) : Y' =ᶠ[𝓝 p] Z := Filter.eventuallyEq_of_mem (hD.mem_nhds hp) eq
  have jet {n : ℕ} {f g : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ × ℝ} (e : f =ᶠ[𝓝 p] g) (k : Fin n) (j : Fin 6) : jetOf f k j p = jetOf g k j p := by
    fin_cases j <;> simp [jetOf, e.eq_of_nhds, e.fderiv_eq, e.fderiv.fderiv_eq]
  have jw (p) (hp : p ∈ D) (j) : scalarJet (fun v => articleAuxiliaryRadialOmegaAmbient (Y' v)) j p = scalarJet (fun v => articleAuxiliaryRadialOmegaAmbient (Z v)) j p :=
    jet ((ev p hp).fun_comp fun X => scalarEmb (articleAuxiliaryRadialOmegaAmbient X)) 0 j
  have je (p) (hp : p ∈ D) : entries (jetOf Y') (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y' v)) p =
      entries (jetOf Z) (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Z v)) p := by
    funext a
    rcases a with ⟨k, j⟩ | j
    · exact jet (ev p hp) k j.succ
    · exact jw p hp j
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨fun k => (a1 k).congr fun p hp j => jet (ev p hp) k j, a2.congr fun p hp j => jw p hp j, fun p hp => by rw [je p hp]; exact a3 p hp,
    fun p hp => by rw [jw p hp]; exact a4 p hp, fun M u hM hu => ?_⟩
  obtain ⟨b1, b2⟩ := a5 M u hM hu
  refine ⟨b1.congr fun p hp => ?_, fun hj v₀ => HB1.congr_on (b2 hj v₀) fun s hs => ?_⟩
  · rw [je p hp]
  · rw [je _ hs]

/-- The Euclidean displacement `h N` for a height that need not be small. -/
theorem normal_displacement {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ × ℝ → ExteriorAmbient) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) (κ : ℝ), IsOpen D → 0 < κ →
    (∀ v ∈ D, ‖N v‖ = 1 ∧ ContDiffAt ℝ 3 N v ∧ ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j N v‖ ≤ B) → C3Bound D κ h → C3Bound D (C * κ) fun v => h v • N v := by
  let P : ExteriorAmbient × ℝ → ExteriorAmbient := fun z => z.2 • z.1
  have sP : ContDiff ℝ ∞ P := contDiff_snd.smul contDiff_fst
  obtain ⟨η, C, hη, hC, main⟩ := vanishing_comp_at (X := ℝ × ℝ) isOpen_univ sP.contDiffOn (fun q => by simp [P]) (isCompact_closedBall (0 : ExteriorAmbient) 1)
    (fun _ _ => mem_univ _) hB
  refine ⟨C + 1, by positivity, fun N h D κ hD hκ hN hh => ?_⟩
  have h' : C3Bound D η fun v => (η / κ) • h v := (hh.smul hD (by positivity)).mono (le_of_eq (by field_simp))
  have k (v) (hv : v ∈ D) := main N (fun v => (η / κ) • h v) v η hη le_rfl (mem_closedBall_zero_iff.mpr (hN v hv).1.le) (hN v hv).2.1
    (h'.smooth.contDiffAt (hD.mem_nhds hv)) (hN v hv).2.2 fun j hj => h'.bound j hj v hv
  have c : C3Bound D (C * η) fun v => P (N v, (η / κ) • h v) := ⟨fun v hv => (k v hv).2.1.contDiffWithinAt, fun j hj v hv => (k v hv).2.2 j hj⟩
  refine ((c.smul hD (by positivity : 0 ≤ κ / η)).congr hD fun v _ => ?_).mono ?_
  · simp only [P, smul_eq_mul, smul_smul]
    congr 1
    field_simp
  · have : κ / η * (C * η) = C * κ := by field_simp
    rw [this]; linarith

/-- **prop:operator on the ends over the critical catenoid.** On unit patches at `(t, θ)` where `λ ≥ 4`, the auxiliary graph of a height bounded by `κ ≤ ε₀ λ(t)` in `C³` changes
the operator at the scale `λ(t)`, and the conormals, by `C κ/λ(t)`. The height itself may be large. -/
theorem annulus_end_operator : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (α c t θ κ : ℝ) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 < c → c < 1 →
    (∀ v ∈ D, Real.artanh c ≤ t + v.1 ∧ 4 ≤ annulusRadius c (t + v.1)) → 0 ≤ α → α ≤ 1 → 0 < κ → κ ≤ ε₀ * annulusRadius c t → C3Bound D κ h →
    ChartComparison α (annulusRadius c t) (C * (κ / annulusRadius c t)) D (fun v => (patchPhase c t θ 1 v).1) fun v => endpoint (patchPhase c t θ 1 v, h v) := by
  obtain ⟨B, hB, geo⟩ := patch_geometry
  obtain ⟨C₁, hC₁, disp⟩ := normal_displacement hB
  obtain ⟨ε₁, C, hε₁, hC, main⟩ := patch_perturbation
  refine ⟨min (1 / 25) (ε₁ / C₁), (C + 1) * C₁, by positivity, by positivity, ?_⟩
  intro α c t θ κ h D hD hDc hDb c0 hc1 hreg hα hα1 hκ hκl hh
  have l0 := annulusRadius_pos c0 hc1 t
  have g (v) (hv : v ∈ D) := geo c t θ 1 c0 hc1 one_pos le_rfl v (hDb hv)
  have small : κ / annulusRadius c t ≤ min (1 / 25) (ε₁ / C₁) := (div_le_iff₀ l0).mpr hκl
  have flat (v) (hv : v ∈ D) : endpoint (patchPhase c t θ 1 v, h v) = (patchPhase c t θ 1 v).1 + h v • (patchPhase c t θ 1 v).2 ∧
      articleAuxiliaryRadialOmegaAmbient (endpoint (patchPhase c t θ 1 v, h v)) = 1 ∧ articleAuxiliaryRadialOmegaAmbient (patchPhase c t θ 1 v).1 = 1 := by
    have s1 : |v.1| ≤ 1 := (norm_fst_le v).trans (mem_ball_zero_iff.mp (hDb hv)).le
    have l1 := radius_ratio c0 hc1 (t := t) s1
    have l4 := (hreg v hv).2
    have hn := patchPhase_unit c t θ 1 v
    have hp : annulusRadius c (t + v.1) ≤ ‖(patchPhase c t θ 1 v).1‖ := by
      have := radius_le_norm c (t + 1 * v.1) (θ + 1 * v.2)
      rw [one_mul] at this
      simpa [patchPhase, normalPhase] using this
    have hk : |h v| ≤ κ := by simpa using hh.bound 0 (by norm_num) v hv
    have h1 : κ ≤ 1 / 25 * annulusRadius c t := (div_le_iff₀ l0).mp (small.trans (min_le_left _ _))
    have hq : 3 + 2 * |h v| < ‖(patchPhase c t θ 1 v).1‖ := by linarith
    have e := (relative_flat (p := (patchPhase c t θ 1 v).1) (v := (patchPhase c t θ 1 v).2) (h := h v) (by rw [hn, mul_one]; exact hq)).1
    have e' : endpoint (patchPhase c t θ 1 v, h v) = (patchPhase c t θ 1 v).1 + h v • (patchPhase c t θ 1 v).2 := e
    refine ⟨e', ?_, omega_eq_one (by linarith)⟩
    rw [e']
    refine omega_eq_one ?_
    have h2 := norm_sub_le ((patchPhase c t θ 1 v).1 + h v • (patchPhase c t θ 1 v).2) (h v • (patchPhase c t θ 1 v).2)
    rw [add_sub_cancel_right, norm_smul, hn, mul_one, Real.norm_eq_abs] at h2
    linarith [abs_nonneg (h v)]
  have cd := disp (fun v => (patchPhase c t θ 1 v).2) h D κ hD hκ (fun v hv => ⟨patchPhase_unit c t θ 1 v, contDiffAt_snd.comp v (g v hv).1, (g v hv).2.1⟩) hh
  let ε := C₁ * (κ / annulusRadius c t)
  have ε0 : 0 ≤ ε := by positivity
  have hε : ε ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_left (small.trans (min_le_right _ _)) hC₁.le
    rwa [mul_div_cancel₀ _ hC₁.ne'] at this
  have p1 : C3Bound D (ε * (annulusRadius c t * 1)) fun v => endpoint (patchPhase c t θ 1 v, h v) - (patchPhase c t θ 1 v).1 := by
    refine (cd.congr hD fun v hv => ?_).mono (le_of_eq ?_)
    · rw [(flat v hv).1, add_sub_cancel_left]
    · simp only [ε]; field_simp
  have p2 : C3Bound D ε fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (endpoint (patchPhase c t θ 1 v, h v))) -
      scalarEmb (articleAuxiliaryRadialOmegaAmbient (patchPhase c t θ 1 v).1) := by
    have z : C3Bound D ε fun _ : ℝ × ℝ => (0 : EuclideanSpace ℝ (Fin 1)) := ⟨contDiffOn_const, fun j _ p _ => by rw [iteratedFDeriv_fun_zero]; simpa using ε0⟩
    exact z.congr hD fun v hv => by rw [(flat v hv).2.1, (flat v hv).2.2, sub_self]
  have res (M : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ) (hM : 0 ≤ M) (hu : ∀ m, HB D (hd α) M (u m)) :=
    main α c t θ 1 ε M _ D u hD hDc hDb c0 hc1 (fun v hv => by rw [one_mul]; exact (hreg v hv).1) hα hα1 one_pos le_rfl ε0 hε hM p1 p2 hu
  have z0 (m : Fin 6) : HB D (hd α) 0 ((fun _ _ => 0 : Fin 6 → ℝ × ℝ → ℝ) m) := ⟨fun _ _ => by simp, fun _ _ _ _ => by simp⟩
  obtain ⟨a1, a2, a3, a4, -, -⟩ := res 0 _ le_rfl z0
  have cmp : ChartComparison α (annulusRadius c t) (C * ε) D (fun v => (patchPhase c t θ 1 v).1) fun v => endpoint (patchPhase c t θ 1 v, h v) := by
    refine ⟨a1, a2, a3, a4, fun M u hM hu => ?_⟩
    obtain ⟨-, -, -, -, b1, b2⟩ := res M u hM hu
    simp only [mul_one] at b1 b2
    exact ⟨b1, b2⟩
  refine cmp.mono ?_
  have : (C + 1) * C₁ * (κ / annulusRadius c t) = C * ε + ε := by simp only [ε]; ring
  rw [this]; linarith


/-- The comparison of the outer sheets of a doubling with the critical catenoid. First part: patches of size `r ≤ ρ` at chord distance `ρ` from the centres, below the height
`artanh c + 10 log(1/d) + 3`. Second part: unit patches on the ends, with the weight `e^{δ t}`. -/
def SheetComparison {I J : Type} [Fintype I] [Fintype J] (d τ α δ ε₀ C : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J) : Prop :=
  let c := realizationCriticalParameter d
  (∀ (i : Fin 2) (ρ r t θ : ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ → τ * (d⁻¹ + |Real.log ρ|) ≤ ε₀ * r →
    Real.artanh c ≤ t → (∀ v ∈ D, (t + r * v.1, θ + r * v.2) ∈ chordRegion A ρ) →
    ChartComparison α (annulusRadius c t * r) (C * (τ * (d⁻¹ + |Real.log ρ|) / r)) D (fun v => annulusPosition c (t + r * v.1) (θ + r * v.2))
      fun v => outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) (t + r * v.1, θ + r * v.2))) ∧
  ∀ (i : Fin 2) (t θ : ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → realizationCriticalHeight d ≤ t → (∀ v ∈ D, realizationCriticalHeight d + 3 / 2 ≤ t + v.1) →
    ChartComparison α (annulusRadius c t) (C * (τ / d) * Real.exp (-(δ * t))) D (fun v => annulusPosition c (t + v.1) (θ + v.2))
      fun v => outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) (t + v.1, θ + v.2))

/-- The normalized field in the coordinates of the strip, above the boundary. -/
theorem end_field_value {I J : Type} [Fintype I] [Fintype J] {d : ℝ} (hd : 0 < d) (hd1 : d < 1 / 2) (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (hA : ∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) {x : ℝ × ℝ} (hx : Real.artanh (realizationCriticalParameter d) < x.1) :
    normalizedFiniteDoublingField d A (cylinderPoint (Real.artanh (realizationCriticalParameter d)) x) = StripJacobi.translated d A x := by
  have eT : realizationCriticalHeight d + ((-realizationCriticalHeight d, (0 : ℝ)) + x).1 = x.1 := by simp
  change _ = WholeStrip.extension d A _
  rw [WholeStrip.overlap hd hd1 A hA _ (by rw [eT]; exact hx), finiteDoublingNormalizedFieldChartLift, WholeStrip.target _ (by rw [eT]; exact hx.le), cylinderPoint_eq hx.le]
  congr 2
  · exact Subtype.ext eT.symm
  · simp

/-- The heights on the ends. -/
theorem end_height_bound {I J : Type} [Fintype I] [Fintype J] {L : ℝ} (hL : 0 < L) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J,
    mass A ≤ L → (∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) → (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d + 1) →
    ∀ (τ t θ : ℝ) (i : Fin 2) (D : Set (ℝ × ℝ)), 0 < τ → 0 ≤ t → D ⊆ ball 0 1 → (∀ v ∈ D, realizationCriticalHeight d + 3 / 2 ≤ t + v.1) →
      C3Bound D (K * (τ / d) * (1 + t)) fun v => sheetFactor τ i * StripJacobi.translated d A (t + v.1, θ + v.2) := by
  choose M hM jets using fun n => end_field_jets (U := I) (V := J) n hL
  let K := ∑ n ∈ Finset.range 4, M n
  have K0 : 0 < K := Finset.sum_pos (fun n _ => hM n) ⟨0, by simp⟩
  have CK (n : ℕ) (hn : n ≤ 3) : M n ≤ K := Finset.single_le_sum (f := M) (fun n _ => (hM n).le) (Finset.mem_range.mpr (by omega))
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.range 4)).mpr fun n _ => jets n, self_mem_nhdsWithin] with d hj hd
  change 0 < d at hd
  intro A hm hp top τ t θ i D hτ ht hDb hreg
  have pt (v) (hv : v ∈ D) (n : ℕ) (hn : n ≤ 3) := hj n (Finset.mem_range.mpr (by omega)) A hp hm top ((t, θ) + v) (hreg v hv)
  have cs (v) (hv : v ∈ D) : ContDiffAt ℝ 3 (fun y => StripJacobi.translated d A ((t, θ) + y)) v :=
    ContDiffAt.comp v (g := StripJacobi.translated d A) (f := fun y => (t, θ) + y) ((pt v hv 0 (by norm_num)).1.of_le (by simp)) (contDiffAt_const.add contDiffAt_id)
  refine ⟨fun v hv => ((cs v hv).const_smul (sheetFactor τ i)).contDiffWithinAt, fun n hn v hv => ?_⟩
  have e1 : iteratedFDeriv ℝ n (fun v => sheetFactor τ i • StripJacobi.translated d A ((t, θ) + v)) v = _ :=
    iteratedFDeriv_const_smul_apply (a := sheetFactor τ i) ((cs v hv).of_le (by exact_mod_cast hn))
  have e2 : iteratedFDeriv ℝ n (fun y => StripJacobi.translated d A ((t, θ) + y)) v = _ := iteratedFDeriv_comp_add_left n (t, θ) v
  change ‖iteratedFDeriv ℝ n (fun v => sheetFactor τ i • StripJacobi.translated d A ((t, θ) + v)) v‖ ≤ _
  rw [e1, e2, norm_smul, Real.norm_eq_abs, sheetFactor_abs hτ.le]
  have s1 : v.1 ≤ 1 := (le_abs_self _).trans ((norm_fst_le v).trans (mem_ball_zero_iff.mp (hDb hv)).le)
  have b := (pt v hv n hn).2
  change _ ≤ M n / d * (1 + (t + v.1)) at b
  calc τ * _ ≤ τ * (M n / d * (1 + (t + v.1))) := mul_le_mul_of_nonneg_left b hτ.le
    _ ≤ τ * (K / d * (2 * (1 + t))) := by
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (by linarith : 1 + (t + v.1) ≤ 2 * (1 + t)) (div_nonneg (hM n).le hd.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (CK n hn) hd.le) (by positivity))) hτ.le
    _ = _ := by ring

/-- **prop:operator on the outer sheets, general doubling data in the window** `τ = e^{u/d}`, `u ≤ -G`, with weights bounded by `L`. -/
theorem window_sheet_comparison {I J : Type} [Fintype I] [Fintype J] {G L α δ : ℝ} (hG : 0 < G) (hL : 0 < L) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G → ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J, mass A ≤ L →
      (∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) → (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d + 1) →
      SheetComparison d (finiteDoublingWaistScale u d) α δ ε₀ C A := by
  obtain ⟨ε₁, C₁, h1, hC₁, sheet⟩ := doubling_sheet_operator (I := I) (J := J)
  obtain ⟨ε₂, C₂, h2, hC₂, fin⟩ := annulus_end_operator
  obtain ⟨K, hK, height⟩ := end_height_bound (I := I) (J := J) hL
  obtain ⟨B, hB, weight⟩ := weight_bound 1 hδ
  have L1 : 0 < 1 + L := by linarith
  refine ⟨ε₁ / (1 + L), C₁ * (1 + L) + C₂ * (K * (8 * B)), by positivity, by positivity, ?_⟩
  filter_upwards [sheet, height, waist_power hG (show 0 < ε₂ / (K * (8 * B)) by positivity) 0 1, far_radius.choose_spec.2, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d sheet height pw far hd hd1
  change 0 < d at hd
  intro u hu A hm hp top
  let τ := finiteDoublingWaistScale u d
  let c := realizationCriticalParameter d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have m0 := mass_nonneg A
  refine ⟨fun i ρ r t θ D hD hDc hDb hρ hρ1 hr hrρ hκ htt hreg => ?_, fun i t θ D hD hDc hDb hT hreg => ?_⟩
  · let κ := τ * (d⁻¹ + |Real.log ρ|)
    have κ0 : 0 ≤ κ := by positivity
    have le : heightBound τ d ρ A ≤ (1 + L) * κ := by
      have : heightBound τ d ρ A = (1 + mass A) * κ := by simp only [heightBound, κ]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) κ0
    have hκ' : heightBound τ d ρ A ≤ ε₁ * r := by
      refine le.trans ?_
      have := mul_le_mul_of_nonneg_left hκ L1.le
      rwa [show (1 + L) * (ε₁ / (1 + L) * r) = ε₁ * r by field_simp] at this
    have res (M : ℝ) (w : Fin 6 → ℝ × ℝ → ℝ) (hM : 0 ≤ M) (hw : ∀ m, HB D (Jets.hd α) M (w m)) :=
      sheet A hp α τ ρ r t θ M i D w hD hDc hDb hα hα1 ht hρ hρ1 hr hrρ hκ' hM htt hreg hw
    have z0 (m : Fin 6) : HB D (Jets.hd α) 0 ((fun _ _ => 0 : Fin 6 → ℝ × ℝ → ℝ) m) := ⟨fun _ _ => by simp, fun _ _ _ _ => by simp⟩
    obtain ⟨a1, a2, a3, a4, -, -⟩ := res 0 _ le_rfl z0
    have cmp : ChartComparison α (annulusRadius c t * r) (C₁ * (heightBound τ d ρ A / r)) D (fun v => annulusPosition c (t + r * v.1) (θ + r * v.2))
        fun v => outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) (t + r * v.1, θ + r * v.2)) :=
      ⟨a1, a2, a3, a4, fun M w hM hw => (res M w hM hw).2.2.2.2⟩
    refine cmp.mono ?_
    have h3 : C₁ * (heightBound τ d ρ A / r) ≤ C₁ * ((1 + L) * κ / r) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right le hr.le) hC₁
    have h4 : 0 ≤ C₂ * (K * (8 * B)) * (κ / r) := by positivity
    have h5 : C₁ * ((1 + L) * κ / r) = C₁ * (1 + L) * (κ / r) := by ring
    change _ ≤ (C₁ * (1 + L) + C₂ * (K * (8 * B))) * (κ / r)
    linarith
  · obtain ⟨-, aT, rad⟩ := far
    have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg hc.1.le
    have t0 : 0 ≤ t := by linarith
    let κ := K * (τ / d) * (1 + t)
    have κ0 : 0 < κ := by positivity
    have lt : Real.exp t / 8 ≤ annulusRadius c t := by
      have n4 : 1 / 4 ≤ neckScale c := critical_neck_lower hd hd1
      have ch : Real.exp t / 2 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
      have := mul_le_mul n4 ch (by positivity) (by linarith)
      unfold annulusRadius
      linarith
    have l0 := annulusRadius_pos hc.1 hc.2 t
    have key : κ / annulusRadius c t ≤ K * (8 * B) * (τ / d) * Real.exp (-(δ * t)) := by
      have w := weight t t0
      rw [pow_one] at w
      have w' : (1 + t) * Real.exp (-t) ≤ B * Real.exp (-(δ * t)) := by
        have := mul_le_mul_of_nonneg_right w (Real.exp_pos (-(δ * t))).le
        rwa [mul_assoc _ (Real.exp (δ * t)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
      calc κ / annulusRadius c t ≤ κ / (Real.exp t / 8) := div_le_div_of_nonneg_left κ0.le (by positivity) lt
        _ = K * (τ / d) * 8 * ((1 + t) * Real.exp (-t)) := by simp only [κ, Real.exp_neg]; field_simp
        _ ≤ K * (τ / d) * 8 * (B * Real.exp (-(δ * t))) := mul_le_mul_of_nonneg_left w' (by positivity)
        _ = _ := by ring
    have τ1 : Real.sqrt τ ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
    have small : κ ≤ ε₂ * annulusRadius c t := by
      rw [← div_le_iff₀ l0]
      have p := pw u hu
      simp only [pow_zero, pow_one, one_mul] at p
      have q : τ / d ≤ ε₂ / (K * (8 * B)) := by
        have e : τ / d = Real.sqrt τ * (Real.sqrt τ * d⁻¹) := by rw [← mul_assoc, Real.mul_self_sqrt ht.le]; rfl
        rw [e]
        exact (mul_le_of_le_one_left (by positivity) τ1).trans p
      have e1 : Real.exp (-(δ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg hδ0 t0; linarith)
      calc _ ≤ _ := key
        _ ≤ K * (8 * B) * (τ / d) := mul_le_of_le_one_right (by positivity) e1
        _ ≤ K * (8 * B) * (ε₂ / (K * (8 * B))) := mul_le_mul_of_nonneg_left q (by positivity)
        _ = ε₂ := by field_simp
    have cmp := fin α c t θ κ (fun v => sheetFactor τ i * StripJacobi.translated d A (t + v.1, θ + v.2)) D hD hDc hDb hc.1 hc.2
      (fun v hv => ⟨by linarith [hreg v hv], rad _ (by linarith [hreg v hv])⟩) hα hα1 κ0 small (height A hm hp top τ t θ i D ht t0 hDb hreg)
    have eqY : (fun v => (patchPhase c t θ 1 v).1) = fun v : ℝ × ℝ => annulusPosition c (t + v.1) (θ + v.2) := by
      funext v; simp [patchPhase, normalPhase]
    rw [eqY] at cmp
    have hC : C₂ * (κ / annulusRadius c t) ≤ (C₁ * (1 + L) + C₂ * (K * (8 * B))) * (τ / d) * Real.exp (-(δ * t)) := by
      have h3 := mul_le_mul_of_nonneg_left key hC₂.le
      have h4 : 0 ≤ C₁ * (1 + L) * (τ / d) * Real.exp (-(δ * t)) := by positivity
      linarith
    refine (cmp.mono hC).congr hD fun v hv => ?_
    have hx : Real.artanh c ≤ t + v.1 := by linarith [hreg v hv]
    have lift := end_field_value hd hd1 A hp (x := (t + v.1, θ + v.2)) (by linarith [hreg v hv])
    have e := outerSheet_lift (c := c) (doublingSheets τ d A i) (fun _ => sheetFactor τ i * StripJacobi.translated d A (t + v.1, θ + v.2)) (x := (t + v.1, θ + v.2)) hx
      (by rw [doublingSheets_factor, lift])
    rw [e]
    simp [auxSheet, patchPhase]

/-- **prop:operator on the outer sheets and the ends of the doubling with full bridges**, for the matched data, uniformly for forces `|F| ≤ d²`. -/
theorem matched_sheet_comparison (γ b : ℕ) [NeZero γ] [NeZero b] {α δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = ForceBallField.input γ b (ForceBallField.branchRadius γ b) d F →
        SheetComparison d (ForceBallField.referenceWaist γ b d) α δ ε₀ C (ForceBallField.referenceData γ b d z) := by
  obtain ⟨L, hL, setting⟩ := matched_sheet_setting γ b
  obtain ⟨_, _, _, seam⟩ := matched_seam_gap γ b
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨ε₀, C, h1, h2, main⟩ := window_sheet_comparison (I := ZMod γ) (J := ZMod b) (half_pos (doublingSourceGamma_pos γ b)) hL hα hα1 hδ0 hδ
  refine ⟨ε₀, C, h1, h2, ?_⟩
  filter_upwards [setting, seam, win, main] with d setting seam win main F hF z hz
  obtain ⟨hm, hp, -, -⟩ := setting F hF z hz
  exact main _ (win F hF z hz).1 _ hm hp (seam F hF z hz).1.1


end Steklov.Realization.Analytic.Jets
