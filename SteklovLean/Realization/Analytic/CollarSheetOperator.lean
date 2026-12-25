module

public import SteklovLean.Realization.Analytic.AnnulusSheetOperator
public import SteklovLean.Realization.Analytic.ShiftedGraph

@[expose] public section

/-! **prop:operator, the sheets in the coordinates of the collar maps.** Near a cut the sheet is read in coordinates moved by a map `id + η` of relative size `ε`. The operator and the
conormals of the moved auxiliary normal graph differ from those of the reference sheet by `C (κ/r + ε)`, uniformly in the position on the catenoid. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

theorem jets_smul {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H] {f : X → H} {x : X} {κ : ℝ} (hκ : 0 < κ) (cf : ContDiffAt ℝ 3 f x)
    (bf : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j f x‖ ≤ κ) : ContDiffAt ℝ 3 (fun y => κ⁻¹ • f y) x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun y => κ⁻¹ • f y) x‖ ≤ 1 := by
  refine ⟨cf.const_smul _, fun j hj => ?_⟩
  have e : iteratedFDeriv ℝ j (fun y => κ⁻¹ • f y) x = _ := iteratedFDeriv_const_smul_apply (a := κ⁻¹) (cf.of_le (by exact_mod_cast hj))
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hκ, mul_one]
  exact bf j hj

theorem jets_prod {X H H' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup H'] [NormedSpace ℝ H'] {f : X → H} {g : X → H'} {x : X}
    {B : ℝ} (cf : ContDiffAt ℝ 3 f x) (cg : ContDiffAt ℝ 3 g x) (bf : ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j f x‖ ≤ B) (bg : ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (f y, g y)) x‖ ≤ B := fun j h1 hj => by
  have cj : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have e : iteratedFDeriv ℝ j (fun y => (f y, g y)) x = _ := iteratedFDeriv_prodMk (cf.of_le cj) (cg.of_le cj) le_rfl
  rw [e, ContinuousMultilinearMap.opNorm_prod]
  exact max_le (bf j h1 hj) (bg j h1 hj)

theorem jets_const {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ} (hκ : 0 < κ) (x : X) : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun _ : X => κ) x‖ ≤ κ := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hκ.le]
  · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact hκ.le

/-- `Ω` along a small displacement, where `1 ≤ |Y| ≤ 5`. -/
theorem omega_shift {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : ℝ} (hB : 1 ≤ B) : ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ (Y δ : X → ExteriorAmbient) (x : X) (κ : ℝ), 0 < κ → κ ≤ η →
    1 ≤ ‖Y x‖ → ‖Y x‖ ≤ 5 → ContDiffAt ℝ 3 Y x → ContDiffAt ℝ 3 δ x → (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j Y x‖ ≤ B) → (∀ j ≤ 3, ‖iteratedFDeriv ℝ j δ x‖ ≤ κ) →
    let F := fun y => articleAuxiliaryRadialOmegaAmbient (Y y + δ y) - articleAuxiliaryRadialOmegaAmbient (Y y)
    ContDiffAt ℝ 3 F x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j F x‖ ≤ C * κ := by
  let O := articleAuxiliaryRadialOmegaAmbient
  let P : (ExteriorAmbient × ExteriorAmbient) × ℝ → ℝ := fun z => O (z.1.1 + z.2 • z.1.2) - O z.1.1
  let W : Set ((ExteriorAmbient × ExteriorAmbient) × ℝ) := {z | z.1.1 + z.2 • z.1.2 ≠ 0} ∩ {z | z.1.1 ≠ 0}
  have c1 : ContDiff ℝ ∞ fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => z.1.1 + z.2 • z.1.2 := by fun_prop
  have c2 : ContDiff ℝ ∞ fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => z.1.1 := by fun_prop
  have oW : IsOpen W := (isOpen_ne_fun c1.continuous continuous_const).inter (isOpen_ne_fun c2.continuous continuous_const)
  have cO (X : ExteriorAmbient) (hX : X ≠ 0) : ContDiffAt ℝ ∞ O X := articleAuxiliaryRadialOmegaAmbient_contDiffAt X hX
  have sP : ContDiffOn ℝ ∞ P W := fun z hz =>
    ((ContDiffAt.comp z (g := O) (f := fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => z.1.1 + z.2 • z.1.2) (cO _ hz.1) c1.contDiffAt).sub
      (ContDiffAt.comp z (g := O) (f := fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => z.1.1) (cO _ hz.2) c2.contDiffAt)).contDiffWithinAt
  let K : Set (ExteriorAmbient × ExteriorAmbient) := (closedBall 0 5 ∩ (ball 0 1)ᶜ) ×ˢ closedBall 0 1
  have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl).prod (isCompact_closedBall _ _)
  obtain ⟨η, C, hη, hC, main⟩ := vanishing_comp_at (X := X) oW sP (fun q => by simp [P]) hK (fun q hq => by
    have : q.1 ≠ 0 := fun e => hq.1.2 (by rw [e]; exact mem_ball_self one_pos)
    exact ⟨by simpa using this, this⟩) hB
  refine ⟨η, C, hη, hC, ?_⟩
  intro Y δ x κ hκ hκη h1 h5 cY cδ bY bδ F
  obtain ⟨s1, s2⟩ := jets_smul hκ cδ bδ
  obtain ⟨-, m1, m2⟩ := main (fun y => (Y y, κ⁻¹ • δ y)) (fun _ => κ) x κ hκ hκη
    ⟨⟨mem_closedBall_zero_iff.mpr h5, fun h => by linarith [mem_ball_zero_iff.mp h]⟩, mem_closedBall_zero_iff.mpr (by simpa using s2 0 (by norm_num))⟩ (cY.prodMk s1) contDiffAt_const
    (jets_prod cY s1 bY fun j _ hj => (s2 j hj).trans hB) (jets_const hκ x)
  have e : (fun y => P ((Y y, κ⁻¹ • δ y), κ)) = F := funext fun y => by simp only [P, F, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul, O]
  rw [e] at m1 m2
  exact ⟨m1, m2⟩

/-- **Moving the coordinates on a patch of the critical catenoid**: a shift of relative size `ε` moves the points by `C λ(t) r ε`, with three derivatives. -/
theorem patch_shift : ∃ e₀ C : ℝ, 0 < e₀ ∧ 0 ≤ C ∧ ∀ (c t θ r ε : ℝ) (η : ℝ × ℝ → ℝ × ℝ) (v : ℝ × ℝ), 0 < c → c < 1 → 0 < r → r ≤ 1 → 0 < ε → ε ≤ e₀ → v ∈ ball (0 : ℝ × ℝ) 1 → ContDiffAt ℝ 3 η v →
    (∀ j ≤ 3, ‖iteratedFDeriv ℝ j η v‖ ≤ ε) →
    ContDiffAt ℝ 3 (fun v => (patchPhase c t θ r (v + η v)).1 - (patchPhase c t θ r v).1) v ∧
      ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun v => (patchPhase c t θ r (v + η v)).1 - (patchPhase c t θ r v).1) v‖ ≤ C * ε * (annulusRadius c t * r) := by
  let P : ((ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) × ℝ → ExteriorAmbient := fun z => patchPos (z.1.1, z.1.2.1 + z.2 • z.1.2.2) - patchPos (z.1.1, z.1.2.1)
  have sP : ContDiff ℝ ∞ patchPos := by
    refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have sP' : ContDiff ℝ ∞ P := (sP.comp (by fun_prop : ContDiff ℝ ∞ fun z : ((ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) × ℝ => (z.1.1, z.1.2.1 + z.2 • z.1.2.2))).sub
    (sP.comp (by fun_prop : ContDiff ℝ ∞ fun z : ((ℝ × ℝ × ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) × ℝ => (z.1.1, z.1.2.1)))
  obtain ⟨e₀, C, he, hC, main⟩ := vanishing_comp_at (X := ℝ × ℝ) isOpen_univ sP'.contDiffOn (fun q => by simp [P])
    ((isCompact_closedBall (0 : ℝ × ℝ × ℝ × ℝ) 1).prod ((isCompact_closedBall (0 : ℝ × ℝ) 1).prod (isCompact_closedBall (0 : ℝ × ℝ) 1))) (fun _ _ => mem_univ _) le_rfl
  refine ⟨e₀, C, he, hC, fun c t θ r ε η v hc hc1 hr hr1 hε hεe hv cη bη => ?_⟩
  obtain ⟨s1, s2⟩ := jets_smul hε cη bη
  have hv1 := (mem_ball_zero_iff.mp hv).le
  have l0 := annulusRadius_pos hc hc1 t
  have cr : ContDiffAt ℝ 3 (fun v : ℝ × ℝ => r • v) v := contDiffAt_id.const_smul r
  have br (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j (fun v : ℝ × ℝ => r • v) v‖ ≤ 1 := by
    have e : (fun v : ℝ × ℝ => r • v) = ⇑(r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) := rfl
    have n1 : ‖r • ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_le_mul hr1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [e]
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · obtain rfl : j = 1 := by omega
      rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]; exact n1
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      have e : fderiv ℝ ⇑(r • ContinuousLinearMap.id ℝ (ℝ × ℝ)) = fun _ => r • ContinuousLinearMap.id ℝ (ℝ × ℝ) := funext fun _ => ContinuousLinearMap.fderiv _
      rw [e, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact zero_le_one
  have mp : patchPar t θ ∈ closedBall (0 : ℝ × ℝ × ℝ × ℝ) 1 := by
    refine mem_closedBall_zero_iff.mpr (max_le (Real.abs_tanh_lt_one t).le (max_le ?_ (max_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ))))
    change ‖(Real.cosh t)⁻¹‖ ≤ 1
    rw [Real.norm_of_nonneg (inv_pos.mpr (Real.cosh_pos t)).le]; exact inv_le_one_of_one_le₀ (Real.one_le_cosh t)
  have rε : 0 < r * ε := by positivity
  obtain ⟨-, m1, m2⟩ := main (fun v => (patchPar t θ, (r • v, ε⁻¹ • η v))) (fun _ => r * ε) v (r * ε) rε ((mul_le_of_le_one_left hε.le hr1).trans hεe)
    ⟨mp, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg hr.le]; exact (mul_le_mul hr1 hv1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)), mem_closedBall_zero_iff.mpr (by simpa using s2 0 (by norm_num))⟩
    (contDiffAt_const.prodMk (cr.prodMk s1)) contDiffAt_const
    (jets_prod contDiffAt_const (cr.prodMk s1) (fun j h1 _ => by rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact zero_le_one)
      (jets_prod cr s1 br fun j _ hj => s2 j hj)) (jets_const rε v)
  have e : (fun v => (patchPhase c t θ r (v + η v)).1 - (patchPhase c t θ r v).1) = fun v => annulusRadius c t • P ((patchPar t θ, (r • v, ε⁻¹ • η v)), r * ε) := by
    funext v
    have p1 (y : ℝ × ℝ) : (patchPhase c t θ r y).1 = annulusRadius c t • patchPos (patchPar t θ, r • y) + WithLp.toLp 2 ![0, 0, annulusHeight c t] := annulus_patch hc hc1 t θ (r • y)
    have p2 : r • v + (r * ε) • ε⁻¹ • η v = r • (v + η v) := by rw [smul_smul, mul_assoc, mul_inv_cancel₀ hε.ne', mul_one, smul_add]
    simp only [P, p2]
    rw [p1, p1, smul_sub]; abel
  rw [e]
  refine ⟨m1.const_smul _, fun j hj => ?_⟩
  have e1 : iteratedFDeriv ℝ j (fun v => annulusRadius c t • P ((patchPar t θ, (r • v, ε⁻¹ • η v)), r * ε)) v = _ :=
    iteratedFDeriv_const_smul_apply (a := annulusRadius c t) (m1.of_le (by exact_mod_cast hj))
  rw [e1, norm_smul, Real.norm_of_nonneg l0.le]
  exact (mul_le_mul_of_nonneg_left (m2 j hj) l0.le).trans (le_of_eq (by ring))

/-- `Y'` differs from `Y` by `e R` with three derivatives, and the factor `Ω` along `Y'` from that along `Y` by `e`. -/
def CloseCharts (R e : ℝ) (D : Set (ℝ × ℝ)) (Y Y' : ℝ × ℝ → ExteriorAmbient) : Prop :=
  C3Bound D (e * R) (fun v => Y' v - Y v) ∧
  C3Bound D e fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y' v)) - scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y v))

theorem CloseCharts.mono {R e e' : ℝ} {D : Set (ℝ × ℝ)} {Y Y' : ℝ × ℝ → ExteriorAmbient} (h : CloseCharts R e D Y Y') (hR : 0 ≤ R) (he : e ≤ e') : CloseCharts R e' D Y Y' :=
  ⟨h.1.mono (mul_le_mul_of_nonneg_right he hR), h.2.mono he⟩

/-- **prop:operator on the sheets in moved coordinates.** As `annulus_sheet_operator`, for the graph read at `v + η v`, with `η` bounded by `ε` with three derivatives: the operators and
the normalized conormals differ from those of the critical catenoid by `C (κ/r + ε)`. -/
theorem annulus_collar_operator : ∃ ε₀ C C' : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ 0 ≤ C' ∧ ∀ (α c t θ r κ ε M : ℝ) (h : ℝ × ℝ → ℝ) (η : ℝ × ℝ → ℝ × ℝ) (D D' : Set (ℝ × ℝ)) (u : Fin 6 → ℝ × ℝ → ℝ), IsOpen D → Convex ℝ D →
    IsOpen D' → D ⊆ D' → D' ⊆ ball 0 1 → (∀ v ∈ D, v + η v ∈ D') → 1 / 2 ≤ c → c < 1 → Real.artanh c ≤ t → (∀ v ∈ D', Real.artanh c ≤ t + r * v.1) → 0 ≤ α → α ≤ 1 → 0 < r → r ≤ 1 →
    0 < κ → κ ≤ ε₀ * r → 0 < ε → ε ≤ ε₀ → 0 ≤ M → C3Bound D' κ h → C3Bound D ε η → (∀ m, HB D (hd α) M (u m)) →
    let Y := fun v => (patchPhase c t θ r v).1
    let Y' := fun v => endpoint (patchPhase c t θ r (v + η v), h (v + η v))
    let w := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)
    let w' := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y' v)
    let R := annulusRadius c t * r
    (∀ k, IsJet D (jetOf Y' k)) ∧ IsJet D w' ∧ (∀ p ∈ D, 0 < gdet (entries (jetOf Y') w' p)) ∧ (∀ p ∈ D, 0 < w' 0 p) ∧
    (HB D (hd α) (C * (κ / r + ε) * M) fun p =>
      R ^ 2 * conjJacobi (entries (jetOf Y) w p) (fun m => u m p) - R ^ 2 * conjJacobi (entries (jetOf Y') w' p) fun m => u m p) ∧
    (IsJet D u → ∀ v₀ : ℝ, HB1 {s | (v₀, s) ∈ D} α (C * (κ / r + ε) * M) fun s =>
      R * conormal (entries (jetOf Y) w (v₀, s)) (fun m => u m (v₀, s)) - R * conormal (entries (jetOf Y') w' (v₀, s)) fun m => u m (v₀, s)) ∧
    CloseCharts R (C' * (κ / r + ε)) D Y Y' := by
  obtain ⟨B₁, hB₁, geo⟩ := patch_geometry
  obtain ⟨e₁, C₁, he₁, hC₁, disp⟩ := sheet_displacement (X := ℝ × ℝ) hB₁
  obtain ⟨e₂, C₂, he₂, hC₂, shift⟩ := patch_shift
  obtain ⟨e₃, C₃, he₃, hC₃, om⟩ := omega_shift (X := ℝ × ℝ) hB₁
  obtain ⟨ε₁, C, hε₁, hC, main⟩ := patch_perturbation
  -- `L` bounds the displacement, `E` also `Ω`
  let L := 1 + 96 * C₁ + 15 * C₂
  have hL : 1 ≤ L := by simp only [L]; linarith
  let E := L * (1 + C₃)
  have hE : L ≤ E := by simp only [E]; nlinarith
  have E0 : 0 < E := by linarith
  let m := min (min e₁ e₂) (min (e₃ / L) (min (ε₁ / E) (1 / (15 * L))))
  have hm : 0 < m := by positivity
  refine ⟨m / 2, C * E, E, by positivity, by positivity, E0.le, ?_⟩
  intro α c t θ r κ ε M h η D D' u hD hDc hD' hDD hDb hmem hc hc1 ht htD hα hα1 hr hr1 hκ hκr hε hεe hM hh hη hu Y Y' w w' R
  have c0 : 0 < c := by linarith
  have l1 := radius_half hc hc1 ht
  have κr : κ / r ≤ m / 2 := by rwa [div_le_iff₀ hr]
  have κ0 : 0 < κ / r := by positivity
  have κκ : κ ≤ κ / r := by rw [le_div_iff₀ hr]; exact mul_le_of_le_one_right hκ.le hr1
  let e := κ / r + ε
  have e0 : 0 < e := by positivity
  have em : e ≤ m := by simp only [e]; linarith
  have m1 : m ≤ e₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : m ≤ e₂ := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : m ≤ e₃ / L := (min_le_right _ _).trans (min_le_left _ _)
  have m4 : m ≤ ε₁ / E := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m5 : m ≤ 1 / (15 * L) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have far (v) (hv : v ∈ D') : 1 ≤ ‖(patchPhase c t θ r v).1‖ := annulusPosition_norm_ge_one_of_boundary c0 hc1 (htD v hv)
  have g (v) (hv : v ∈ D') := geo c t θ r c0 hc1 hr hr1 v (hDb hv)
  have unit (v) : ‖(patchPhase c t θ r v).2‖ = 1 := patchPhase_unit c t θ r v
  have l0 := annulusRadius_pos c0 hc1 t
  -- the displacement
  let G := fun v => endpoint (patchPhase c t θ r v, h v) - Y v
  have cG : C3Bound D' (C₁ * κ) G := by
    have k (v) (hv : v ∈ D') := disp (patchPhase c t θ r) h v κ hκ (by linarith) unit (far v hv) (g v hv).1 (hh.smooth.contDiffAt (hD'.mem_nhds hv)) (g v hv).2.1 (g v hv).2.2.2
      (fun j hj => hh.bound j hj v hv)
    have cF : C3Bound D' (C₁ * κ) fun y => (endpoint (patchPhase c t θ r y, h y) - (patchPhase c t θ r y).1,
        articleAuxiliaryRadialOmegaAmbient (endpoint (patchPhase c t θ r y, h y)) - articleAuxiliaryRadialOmegaAmbient (patchPhase c t θ r y).1) :=
      ⟨fun v hv => (k v hv).1.contDiffWithinAt, fun j hj v hv => (k v hv).2 j hj⟩
    exact cF.clm hD' (ContinuousLinearMap.fst ℝ ExteriorAmbient ℝ) (ContinuousLinearMap.norm_fst_le _ _ _)
  have hη1 : C3Bound D 1 η := hη.mono (by
    have : 1 / (15 * L) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith)
  have cS : C3Bound D (C₂ * ε * (annulusRadius c t * r)) fun v => (patchPhase c t θ r (v + η v)).1 - (patchPhase c t θ r v).1 := by
    have k (v) (hv : v ∈ D) := shift c t θ r ε η v c0 hc1 hr hr1 hε (by linarith) (hDb (hDD hv)) (hη.smooth.contDiffAt (hD.mem_nhds hv)) (fun j hj => hη.bound j hj v hv)
    exact ⟨fun v hv => (k v hv).1.contDiffWithinAt, fun j hj v hv => (k v hv).2 j hj⟩
  have cδ : C3Bound D (48 * (C₁ * κ) + C₂ * ε * (annulusRadius c t * r)) fun v => Y' v - Y v :=
    ((C3Bound.comp_shift hD hD' (hDD.trans hDb) cG (by positivity) hη1 hmem).add hD cS).congr hD fun v _ => by simp only [G, Y', Y]; abel
  have R1 : 1 / 2 * r ≤ annulusRadius c t * r := mul_le_mul_of_nonneg_right l1 hr.le
  have b1 : 48 * (C₁ * κ) + C₂ * ε * (annulusRadius c t * r) ≤ L * e * (annulusRadius c t * r) := by
    have h1 : 48 * (C₁ * κ) ≤ 96 * C₁ * (κ / r) * (annulusRadius c t * r) := by
      have h2 := mul_le_mul_of_nonneg_left R1 (by positivity : 0 ≤ 96 * C₁ * (κ / r))
      have h3 : 96 * C₁ * (κ / r) * (1 / 2 * r) = 48 * (C₁ * κ) := by field_simp; ring
      linarith
    have h4 : 96 * C₁ * (κ / r) + C₂ * ε ≤ L * e := by
      have a1 : 0 ≤ C₁ * ε := by positivity
      have a2 : 0 ≤ C₂ * (κ / r) := by positivity
      have a3 : 0 ≤ C₂ * ε := by positivity
      simp only [L, e]; nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ annulusRadius c t * r)
    linarith
  have cδ' := cδ.mono b1
  have Lm : L * e ≤ 1 / 15 := by
    have := mul_le_mul_of_nonneg_left (em.trans m5) (by linarith : 0 ≤ L)
    have h2 : L * (1 / (15 * L)) = 1 / 15 := by field_simp
    linarith
  -- the factor
  have cΩ : C3Bound D (C₃ * (L * e)) fun v => articleAuxiliaryRadialOmegaAmbient (Y' v) - articleAuxiliaryRadialOmegaAmbient (Y v) := by
    have pt (v) (hv : v ∈ D) : ContDiffAt ℝ 3 (fun v => articleAuxiliaryRadialOmegaAmbient (Y' v) - articleAuxiliaryRadialOmegaAmbient (Y v)) v ∧
        ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun v => articleAuxiliaryRadialOmegaAmbient (Y' v) - articleAuxiliaryRadialOmegaAmbient (Y v)) v‖ ≤ C₃ * (L * e) := by
      have cY : ContDiffAt ℝ 3 Y v := contDiffAt_fst.comp v (g v (hDD hv)).1
      have cd : ContDiffAt ℝ 3 (fun v => Y' v - Y v) v := cδ.smooth.contDiffAt (hD.mem_nhds hv)
      have s1 : |r * v.1| ≤ 1 := by
        rw [abs_mul, abs_of_pos hr]
        exact (mul_le_mul hr1 ((norm_fst_le v).trans (mem_ball_zero_iff.mp (hDb (hDD hv))).le) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have l3 : annulusRadius c t ≤ 3 * ‖Y v‖ :=
        (radius_ratio c0 hc1 (t := t) s1).trans (mul_le_mul_of_nonneg_left (radius_le_norm c _ (θ + r * v.2)) (by norm_num))
      rcases le_or_gt ‖Y v‖ 5 with h5 | h5
      · have l15 : annulusRadius c t * r ≤ 15 := by nlinarith
        have b2 : 48 * (C₁ * κ) + C₂ * ε * (annulusRadius c t * r) ≤ L * e := by
          have a0 : C₂ * ε * (annulusRadius c t * r) ≤ C₂ * ε * 15 := mul_le_mul_of_nonneg_left l15 (by positivity)
          have a1 : 0 ≤ C₁ * ε := by positivity
          have a2 : 0 ≤ C₂ * (κ / r) := by positivity
          have a3 : 48 * (C₁ * κ) ≤ 96 * (C₁ * (κ / r)) := by
            have := mul_le_mul_of_nonneg_left κκ hC₁
            have : 0 ≤ C₁ * (κ / r) := by positivity
            linarith
          simp only [L, e]; nlinarith
        have small : L * e ≤ e₃ := by
          have := mul_le_mul_of_nonneg_left (em.trans m3) (by linarith : 0 ≤ L)
          rwa [mul_div_cancel₀ _ (by linarith : L ≠ 0)] at this
        have res := om Y (fun v => Y' v - Y v) v (L * e) (by positivity) small (far v (hDD hv)) h5 cY cd ((g v (hDD hv)).2.2.2 h5) fun j hj => (cδ.bound j hj v hv).trans b2
        simp only [add_sub_cancel] at res
        exact res
      · have n1 : ‖Y' v - Y v‖ ≤ ‖Y v‖ / 5 := by
          have := cδ'.bound 0 (by norm_num) v hv
          rw [norm_iteratedFDeriv_zero] at this
          have h2 : L * e * (annulusRadius c t * r) ≤ 1 / 15 * (3 * ‖Y v‖) :=
            mul_le_mul Lm ((mul_le_of_le_one_right l0.le hr1).trans l3) (by positivity) (by norm_num)
          linarith
        have n2 : 3 < ‖Y' v‖ := by
          have := norm_sub_norm_le (Y v) (Y' v)
          rw [norm_sub_rev] at this
          linarith
        have cY' : ContinuousAt Y' v := by
          have := (cd.add cY).continuousAt
          simpa only [sub_add_cancel] using this
        have ev : (fun v => articleAuxiliaryRadialOmegaAmbient (Y' v) - articleAuxiliaryRadialOmegaAmbient (Y v)) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
          filter_upwards [cY'.norm.eventually (lt_mem_nhds n2), cY.continuousAt.norm.eventually (lt_mem_nhds (by linarith : (3 : ℝ) < ‖Y v‖))] with y y1 y2
          rw [omega_eq_one y1.le, omega_eq_one y2.le, sub_self]
        refine ⟨contDiffAt_const.congr_of_eventuallyEq ev, fun j _ => ?_⟩
        rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]
        have : iteratedFDeriv ℝ j (fun _ : ℝ × ℝ => (0 : ℝ)) v = 0 := by simp
        rw [this, norm_zero]; positivity
    exact ⟨fun v hv => (pt v hv).1.contDiffWithinAt, fun j hj v hv => (pt v hv).2 j hj⟩
  have cl₂ : C3Bound D (C₃ * (L * e)) fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y' v)) - scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y v)) :=
    (cΩ.clm hD scalarEmb.toContinuousLinearMap scalarEmb.norm_toContinuousLinearMap_le).congr hD fun v _ => (map_sub scalarEmb _ _).symm
  have small : E * e ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_left (em.trans m4) E0.le
    rwa [mul_div_cancel₀ _ E0.ne'] at this
  have e1 : L * e * (annulusRadius c t * r) ≤ E * e * (annulusRadius c t * r) := by gcongr
  have e2 : C₃ * (L * e) ≤ E * e := by
    have : 0 ≤ L * e := by positivity
    simp only [E]; linarith
  have res := main α c t θ r (E * e) M Y' D u hD hDc (hDD.trans hDb) c0 hc1 (fun v hv => htD v (hDD hv)) hα hα1 hr hr1 (by positivity) small hM (cδ'.mono e1) (cl₂.mono e2) hu
  rw [← mul_assoc C E] at res
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := res
  exact ⟨r1, r2, r3, r4, r5, r6, cδ'.mono e1, cl₂.mono e2⟩


end Steklov.Realization.Analytic.Jets
