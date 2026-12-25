module

public import SteklovLean.Realization.Analytic.SheetOperator
public import SteklovLean.Realization.Finite.AnnulusGraphExp

@[expose] public section

/-! **prop:operator, the sheets, uniformly in the base.** The auxiliary normal exponential graph of a small height `h` over a point `p` with `|p| ≥ 1` in the direction
of a unit vector differs from `p` by `C |h|` in `C³`, and so does the factor `Ω`. The estimate is pointwise in the parameter: for `|p| < 5` it follows from the compactness of
the phase set, for `|p| > 4` the graph is Euclidean and `Ω = 1`. No bound for `|p|` is needed, which matters in the doubling, where the sheets are considered up to the
height `artanh c + 10 log(1/d)`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Jets
set_option backward.isDefEq.respectTransparency false

/-- The derivatives of a composition at a point. -/
theorem comp_jet {X G H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : G → H} {f : X → G} {x : X} (hg : ContDiffAt ℝ 3 g (f x)) (hf : ContDiffAt ℝ 3 f x) {A B : ℝ} (hB : 1 ≤ B)
    (gb : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ A) (fb : ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ContDiffAt ℝ 3 (g ∘ f) x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ 6 * A * B ^ 3 := by
  refine ⟨hg.comp x hf, fun j hj => ?_⟩
  have A0 : 0 ≤ A := (norm_nonneg _).trans (gb 0 (by norm_num))
  obtain ⟨V, hV, cV⟩ := hg.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨V', hV', oV', mV'⟩ := _root_.mem_nhds_iff.mp (by simpa using hV : V ∈ 𝓝 (f x))
  obtain ⟨U, hU, cU⟩ := hf.contDiffOn (m := 3) le_rfl (by simp)
  have hU' : U ∩ f ⁻¹' V' ∈ 𝓝 x := inter_mem (by simpa using hU) (hf.continuousAt (oV'.mem_nhds mV'))
  obtain ⟨U', hU', oU', mU'⟩ := _root_.mem_nhds_iff.mp hU'
  have j3 : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
  have h := norm_iteratedFDerivWithin_comp_le (n := j) (N := 3) (cV.mono hV') (cU.mono fun y hy => (hU' hy).1) j3 oV'.uniqueDiffOn oU'.uniqueDiffOn
    (fun y hy => (hU' hy).2) mU' (C := A) (D := B)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i oV' mV']; exact gb i (hi.trans hj))
    (fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i oU' mU']; exact (fb i h1 (hi.trans hj)).trans (le_self_pow₀ hB (by omega)))
  rw [iteratedFDerivWithin_of_isOpen j oU' mU'] at h
  refine h.trans ?_
  have f6 : (j.factorial : ℝ) ≤ 6 := by exact_mod_cast (Nat.factorial_le hj).trans (by decide)
  exact mul_le_mul (mul_le_mul_of_nonneg_right f6 A0) (pow_le_pow_right₀ hB hj) (by positivity) (by positivity)

/-- **A smooth map vanishing for `s = 0`, along a small height.** -/
theorem vanishing_comp_at {X G H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : G × ℝ → H} {W : Set (G × ℝ)} (hW : IsOpen W) (hP : ContDiffOn ℝ ∞ P W) (h0 : ∀ q, P (q, 0) = 0) {K : Set G} (hK : IsCompact K)
    (hKW : ∀ q ∈ K, (q, (0 : ℝ)) ∈ W) {B : ℝ} (hB : 1 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ (q : X → G) (h : X → ℝ) (x : X) (κ : ℝ), 0 < κ → κ ≤ η → q x ∈ K → ContDiffAt ℝ 3 q x → ContDiffAt ℝ 3 h x →
      (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j q x‖ ≤ B) → (∀ j ≤ 3, ‖iteratedFDeriv ℝ j h x‖ ≤ κ) →
      (q x, h x) ∈ W ∧ ContDiffAt ℝ 3 (fun y => P (q y, h y)) x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun y => P (q y, h y)) x‖ ≤ C * κ := by
  obtain ⟨V, I, hV, hI, KV, I0, VI⟩ := generalized_tube_lemma hK (isCompact_singleton (x := (0 : ℝ))) hW (by
    rintro ⟨q, s⟩ ⟨hq, hs⟩
    obtain rfl : s = 0 := hs
    exact hKW q hq)
  obtain ⟨ρ', hρ', bI⟩ := Metric.isOpen_iff.mp hI 0 (I0 rfl)
  let ρ := ρ' / 2
  have r0 : 0 < ρ := by positivity
  let L : ℝ × (G × ℝ) → G × ℝ := fun z => (z.2.1, ρ * (z.1 * z.2.2))
  have cL : ContDiff ℝ ∞ L := by fun_prop
  have inW (q) (hq : q ∈ K) (s : ℝ) (hs : |s| ≤ ρ) : (q, s) ∈ W :=
    VI ⟨KV hq, bI (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; simp only [ρ] at hs; linarith)⟩
  obtain ⟨C, hC, main⟩ := vanishing_family (Ψ := P ∘ L) (hW.preimage cL.continuous) (hP.comp cL.contDiffOn fun _ h => h) (fun z => by simp [L, h0])
    (hK.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) (by
      rintro ⟨t, q, s⟩ ⟨ht, hq, hs⟩
      refine inW q hq _ ?_
      have h1 : |t * s| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) (abs_le.mpr hs) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [abs_mul, abs_of_pos r0]
      exact mul_le_of_le_one_right r0.le h1) 3
  refine ⟨ρ, 6 * (C * ρ⁻¹) * B ^ 3, r0, by positivity, ?_⟩
  intro q h x κ hκ hκη hq cq ch bq bh
  have hx : |h x| ≤ κ := by simpa using bh 0 (by norm_num)
  have m1 : κ / ρ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one r0).mpr hκη⟩
  have m2 : κ⁻¹ • h x ∈ Icc (-1 : ℝ) 1 := by
    refine abs_le.mp ?_
    rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hκ), inv_mul_le_iff₀ hκ, mul_one]; exact hx
  let f : X → G × ℝ := fun y => (q y, κ⁻¹ • h y)
  have cf : ContDiffAt ℝ 3 f x := cq.prodMk (ch.const_smul _)
  obtain ⟨s1, s2⟩ := main (κ / ρ) m1 (f x) ⟨hq, m2⟩
  have eq : (fun z : G × ℝ => (P ∘ L) (κ / ρ, z)) ∘ f = fun y => P (q y, h y) := by
    funext y
    simp only [Function.comp, L, f, smul_eq_mul]
    congr 2
    field_simp
  obtain ⟨c1, c2⟩ := comp_jet (g := fun z : G × ℝ => (P ∘ L) (κ / ρ, z)) (f := f) (x := x) (s1.of_le (by simp)) cf hB s2 (fun j h1 hj => by
    have cj : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    have e : iteratedFDeriv ℝ j f x = _ := iteratedFDeriv_prodMk (cq.of_le cj) ((ch.const_smul κ⁻¹).of_le cj) le_rfl
    rw [e, ContinuousMultilinearMap.opNorm_prod]
    refine max_le (bq j h1 hj) ?_
    have e' : iteratedFDeriv ℝ j (fun y => κ⁻¹ • h y) x = _ := iteratedFDeriv_const_smul_apply (a := κ⁻¹) (ch.of_le cj)
    rw [e', norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hκ]
    exact (bh j hj).trans (le_mul_of_one_le_right hκ.le hB))
  rw [eq] at c1 c2
  exact ⟨inW _ hq _ (hx.trans hκη), c1, fun j hj => (c2 j hj).trans (le_of_eq (by field_simp))⟩

theorem omega_eq_one {X : ExteriorAmbient} (h : 3 ≤ ‖X‖) : articleAuxiliaryRadialOmegaAmbient X = 1 := by
  simp only [articleAuxiliaryRadialOmegaAmbient, articleAuxiliaryRadialOmegaProfile]
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul, Real.exp_zero]

theorem endpoint_flat {p N : ExteriorAmbient} {h : ℝ} (hp : 4 ≤ ‖p‖) (hN : ‖N‖ = 1) (hh : |h| ≤ 1 / 2) : endpoint ((p, N), h) = p + h • N := by
  have ex : ∃ q, ExpEndpoint p N h q := ⟨_, (flat_exp hp hN hh).mpr rfl⟩
  rw [endpoint, dif_pos ex]
  exact ((flat_exp hp hN hh).mp ex.choose_spec).symm

/-- The near part: `1 ≤ |p| < 5`. -/
theorem displacement_near {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : ℝ} (hB : 1 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ (q : X → ExteriorAmbient × ExteriorAmbient) (h : X → ℝ) (x : X) (κ : ℝ), 0 < κ → κ ≤ η → ‖(q x).2‖ = 1 → 1 ≤ ‖(q x).1‖ →
      ‖(q x).1‖ ≤ 5 → ContDiffAt ℝ 3 q x → ContDiffAt ℝ 3 h x → (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j q x‖ ≤ B) → (∀ j ≤ 3, ‖iteratedFDeriv ℝ j h x‖ ≤ κ) →
      let F := fun y => (endpoint (q y, h y) - (q y).1, articleAuxiliaryRadialOmegaAmbient (endpoint (q y, h y)) - articleAuxiliaryRadialOmegaAmbient (q y).1)
      ContDiffAt ℝ 3 F x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j F x‖ ≤ C * κ := by
  classical
  obtain ⟨η₀, hη₀, V, hV, hSV, β, hβ, β0, -, hβe⟩ := compact_flow
  let O := articleAuxiliaryRadialOmegaAmbient
  let W₀ : Set ((ExteriorAmbient × ExteriorAmbient) × ℝ) := V ×ˢ ball 0 η₀
  have oW₀ : IsOpen W₀ := hV.prod isOpen_ball
  have cβ : ContDiffOn ℝ ∞ (fun z => (β z).1) W₀ := contDiff_fst.comp_contDiffOn hβ
  let W := (W₀ ∩ (fun z => (β z).1) ⁻¹' {0}ᶜ) ∩ (fun z => z.1.1) ⁻¹' {0}ᶜ
  have oW : IsOpen W := (cβ.continuousOn.isOpen_inter_preimage oW₀ isOpen_compl_singleton).inter
    (isOpen_compl_singleton.preimage (continuous_fst.comp continuous_fst))
  let P : (ExteriorAmbient × ExteriorAmbient) × ℝ → ExteriorAmbient × ℝ := fun z => if z.1 ∈ V then ((β z).1 - z.1.1, O (β z).1 - O z.1.1) else 0
  have cO (X : ExteriorAmbient) (hX : X ≠ 0) : ContDiffAt ℝ ∞ O X := articleAuxiliaryRadialOmegaAmbient_contDiffAt X hX
  have sP : ContDiffOn ℝ ∞ P W := by
    have c1 : ContDiffOn ℝ ∞ (fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => z.1.1) W := (contDiff_fst.comp contDiff_fst).contDiffOn
    have c2 : ContDiffOn ℝ ∞ (fun z => (β z).1) W := cβ.mono fun z hz => hz.1.1
    have c3 : ContDiffOn ℝ ∞ (fun z => O (β z).1) W := fun z hz =>
      ContDiffAt.comp_contDiffWithinAt (g := O) (f := fun z => (β z).1) z (cO _ hz.1.2) (c2 z hz)
    have c4 : ContDiffOn ℝ ∞ (fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => O z.1.1) W := fun z hz =>
      ContDiffAt.comp_contDiffWithinAt (g := O) (f := fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => z.1.1) z (cO _ hz.2) (c1 z hz)
    exact ((c2.sub c1).prodMk (c3.sub c4)).congr fun z hz => if_pos hz.1.1.1
  let K : Set (ExteriorAmbient × ExteriorAmbient) := (closedBall 0 5 ∩ (ball 0 (1 / 2))ᶜ) ×ˢ closedBall 0 5
  have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl).prod (isCompact_closedBall _ _)
  have KV : K ⊆ V := hSV
  have nz (z) (hz : z ∈ K) : z.1 ≠ 0 := fun e => hz.1.2 (by rw [e]; exact mem_ball_self (by norm_num))
  obtain ⟨η₁, C, hη₁, hC, main⟩ := vanishing_comp_at (X := X) oW sP (fun q => by
      by_cases hq : q ∈ V
      · simp only [P, hq, ite_true, β0 q hq, sub_self]; rfl
      · simp only [P, hq, ite_false]) hK (fun q hq => ⟨⟨⟨KV hq, mem_ball_self hη₀⟩, by
        change (β (q, 0)).1 ≠ 0
        rw [β0 q (KV hq)]; exact nz q hq⟩, nz q hq⟩) hB
  refine ⟨min η₁ (η₀ / 4), C, by positivity, hC, ?_⟩
  intro q h x κ hκ hκη n1 p1 p5 cq ch bq bh F
  obtain ⟨k1, k2⟩ := le_min_iff.mp hκη
  have qK : q x ∈ K := ⟨⟨mem_closedBall_zero_iff.mpr p5, fun hh => by linarith [mem_ball_zero_iff.mp hh]⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩
  obtain ⟨-, m1, m2⟩ := main q h x κ hκ k1 qK cq ch bq bh
  have hx : |h x| < η₀ / 2 := by
    have : |h x| ≤ κ := by simpa using bh 0 (by norm_num)
    linarith
  have ev : F =ᶠ[𝓝 x] fun y => P (q y, h y) := by
    filter_upwards [cq.continuousAt.preimage_mem_nhds (hV.mem_nhds (KV qK)), ch.continuousAt.abs.eventually (gt_mem_nhds hx)] with y y1 y2
    have e := (hβe (q y) y1 (h y) y2).1
    have y1' : q y ∈ V := y1
    simp only [F, P, y1', ite_true, e, O]
  exact ⟨m1.congr_of_eventuallyEq ev, fun j hj => by rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]; exact m2 j hj⟩

/-- The far part: `|p| > 4`, where the graph is Euclidean and `Ω = 1`. Only the normal vector has to be bounded with its derivatives. -/
theorem displacement_far {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : ℝ} (hB : 1 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ (q : X → ExteriorAmbient × ExteriorAmbient) (h : X → ℝ) (x : X) (κ : ℝ), 0 < κ → κ ≤ η → (∀ y, ‖(q y).2‖ = 1) → 4 < ‖(q x).1‖ →
      ContDiffAt ℝ 3 q x → ContDiffAt ℝ 3 h x → (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (q y).2) x‖ ≤ B) → (∀ j ≤ 3, ‖iteratedFDeriv ℝ j h x‖ ≤ κ) →
      let F := fun y => (endpoint (q y, h y) - (q y).1, articleAuxiliaryRadialOmegaAmbient (endpoint (q y, h y)) - articleAuxiliaryRadialOmegaAmbient (q y).1)
      ContDiffAt ℝ 3 F x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j F x‖ ≤ C * κ := by
  let P : ExteriorAmbient × ℝ → ExteriorAmbient × ℝ := fun z => (z.2 • z.1, 0)
  have sP : ContDiff ℝ ∞ P := (contDiff_snd.smul contDiff_fst).prodMk contDiff_const
  obtain ⟨η, C, hη, hC, main⟩ := vanishing_comp_at (X := X) isOpen_univ sP.contDiffOn (fun q => by simp [P]) (isCompact_closedBall (0 : ExteriorAmbient) 1) (fun _ _ => mem_univ _) hB
  refine ⟨min η (1 / 4), C, by positivity, hC, ?_⟩
  intro q h x κ hκ hκη n1 p4 cq ch bq bh F
  obtain ⟨k1, k2⟩ := le_min_iff.mp hκη
  obtain ⟨-, m1, m2⟩ := main (fun y => (q y).2) h x κ hκ k1 (mem_closedBall_zero_iff.mpr (n1 x).le) (contDiffAt_snd.comp x cq) ch bq bh
  have hx : |h x| < 1 / 2 := by
    have : |h x| ≤ κ := by simpa using bh 0 (by norm_num)
    linarith
  have ev : F =ᶠ[𝓝 x] fun y => P ((q y).2, h y) := by
    filter_upwards [cq.continuousAt.fst.norm.eventually (lt_mem_nhds p4), ch.continuousAt.abs.eventually (gt_mem_nhds hx)] with y y1 y2
    have e : endpoint (q y, h y) = (q y).1 + h y • (q y).2 := endpoint_flat (p := (q y).1) (N := (q y).2) y1.le (n1 y) y2.le
    have l : 3 ≤ ‖(q y).1 + h y • (q y).2‖ := by
      have h1 : ‖h y • (q y).2‖ < 1 / 2 := by rw [norm_smul, n1, mul_one]; exact y2
      have h2 := norm_sub_le ((q y).1 + h y • (q y).2) (h y • (q y).2)
      rw [add_sub_cancel_right] at h2
      linarith
    simp only [F, P, e, add_sub_cancel_left, omega_eq_one l, omega_eq_one (by linarith : (3 : ℝ) ≤ ‖(q y).1‖), sub_self]
  exact ⟨m1.congr_of_eventuallyEq ev, fun j hj => by rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]; exact m2 j hj⟩

/-- **The displacement of an auxiliary graph.** Uniformly for `|p| ≥ 1`: if the unit normal has derivatives bounded by `B`, and the position has derivatives bounded by
`B` where `|p| ≤ 5`, then the graph of a height bounded by `κ ≤ η` in `C³` differs from the base by `C κ` in `C³`, and so does `Ω`. -/
theorem sheet_displacement {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : ℝ} (hB : 1 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ (q : X → ExteriorAmbient × ExteriorAmbient) (h : X → ℝ) (x : X) (κ : ℝ), 0 < κ → κ ≤ η → (∀ y, ‖(q y).2‖ = 1) → 1 ≤ ‖(q x).1‖ →
      ContDiffAt ℝ 3 q x → ContDiffAt ℝ 3 h x → (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (q y).2) x‖ ≤ B) →
      (‖(q x).1‖ ≤ 5 → ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun y => (q y).1) x‖ ≤ B) → (∀ j ≤ 3, ‖iteratedFDeriv ℝ j h x‖ ≤ κ) →
      let F := fun y => (endpoint (q y, h y) - (q y).1, articleAuxiliaryRadialOmegaAmbient (endpoint (q y, h y)) - articleAuxiliaryRadialOmegaAmbient (q y).1)
      ContDiffAt ℝ 3 F x ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j F x‖ ≤ C * κ := by
  obtain ⟨η₁, C₁, h1, c1, near⟩ := displacement_near (X := X) hB
  obtain ⟨η₂, C₂, h2, c2, far⟩ := displacement_far (X := X) hB
  refine ⟨min η₁ η₂, max C₁ C₂, lt_min h1 h2, c1.trans (le_max_left _ _), ?_⟩
  intro q h x κ hκ hκη n1 p1 cq ch bn bp bh F
  obtain ⟨k1, k2⟩ := le_min_iff.mp hκη
  rcases le_or_gt ‖(q x).1‖ 5 with p5 | p5
  · obtain ⟨a1, a2⟩ := near q h x κ hκ k1 (n1 x) p1 p5 cq ch (fun j j1 j3 => by
      have cj : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast j3
      have e : iteratedFDeriv ℝ j (fun y => ((q y).1, (q y).2)) x = _ :=
        iteratedFDeriv_prodMk ((contDiffAt_fst.comp x cq).of_le cj) ((contDiffAt_snd.comp x cq).of_le cj) le_rfl
      change ‖iteratedFDeriv ℝ j (fun y => ((q y).1, (q y).2)) x‖ ≤ B
      rw [e, ContinuousMultilinearMap.opNorm_prod]
      exact max_le (bp p5 j j1 j3) (bn j j1 j3)) bh
    exact ⟨a1, fun j hj => (a2 j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hκ.le)⟩
  · obtain ⟨a1, a2⟩ := far q h x κ hκ k2 n1 (by linarith) cq ch bn bh
    exact ⟨a1, fun j hj => (a2 j hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hκ.le)⟩


end Steklov.Realization.Analytic.Jets
