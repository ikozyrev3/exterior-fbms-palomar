module

public import SteklovLean.Realization.Analytic.OuterGraph
public import SteklovLean.Realization.Analytic.TubeInverse

@[expose] public section

/-! **prop:operator, the interpolated graph near a cut as a normal graph over the base.** `blend_within`: the weighted mean of two functions with three bounded derivatives.
`blended_height`: the graph that interpolates between the plateau `B + a` and the outer sheet of height `F` over the base is a normal graph over the base, with a height bounded in `C³` by
the bounds for `a` and `F`, up to the edge of a half centre. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
namespace Steklov.Realization.Analytic.Collar
open Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "V" => ℂ × ℝ

/-- The outer part of the ring. -/
def outerRing (half : Bool) : Set ℂ := side half ∩ {w | 11 / 10 < ‖w‖ ∧ ‖w‖ < 2}

theorem outerRing_open : IsOpen {w : ℂ | 11 / 10 < ‖w‖ ∧ ‖w‖ < 2} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem outerRing_unique (half : Bool) : UniqueDiffOn ℝ (outerRing half) := (side_unique half).inter outerRing_open

theorem within_add {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : UniqueDiffOn ℝ s) {f g : E → F} {n : ℕ} {M N : ℝ}
    (cf : ContDiffOn ℝ n f s) (cg : ContDiffOn ℝ n g s) (bf : ∀ j ≤ n, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ M) (bg : ∀ j ≤ n, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j g s x‖ ≤ N) :
    ∀ j ≤ n, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j (fun x => f x + g x) s x‖ ≤ M + N := fun j hj x hx => by
  have e : iteratedFDerivWithin ℝ j (fun x => f x + g x) s x = _ := iteratedFDerivWithin_add_apply ((cf x hx).of_le (by exact_mod_cast hj)) ((cg x hx).of_le (by exact_mod_cast hj)) hs hx
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (bf j hj x hx) (bg j hj x hx))

theorem within_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : UniqueDiffOn ℝ s) {f g : E → ℝ} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (cf : ContDiffOn ℝ 3 f s) (cg : ContDiffOn ℝ 3 g s) (bf : ∀ j ≤ 3, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ M) (bg : ∀ j ≤ 3, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j g s x‖ ≤ N) :
    ∀ j ≤ 3, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j (fun x => f x * g x) s x‖ ≤ 8 * M * N := fun j hj x hx => by
  refine (norm_iteratedFDerivWithin_mul_le (N := 3) cf cg hs hx (by exact_mod_cast hj)).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * N := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
        exact mul_le_mul (mul_le_mul_of_nonneg_left (bf i (hi'.trans hj) x hx) (by positivity)) (bg (j - i) (by omega) x hx) (norm_nonneg _) (by positivity)
    _ = 2 ^ j * M * N := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose j
    _ ≤ 2 ^ 3 * M * N := by gcongr; norm_num
    _ = _ := by norm_num

/-- **The weighted mean on the ring.** The weight is `1` up to `6/5` and `0` from `8/5` on; `h` is only used outside `11/10`. -/
theorem blend_within {χ : ℂ → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ1 : ∀ w, ‖w‖ ≤ 6 / 5 → χ w = 1) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (half : Bool) (a h : ℂ → ℝ) (M N : ℝ), 0 ≤ M → 0 ≤ N →
    ContDiffOn ℝ 3 a (unitRing half) → (∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j a (unitRing half) w‖ ≤ M) →
    ContDiffOn ℝ 3 h (outerRing half) → (∀ j ≤ 3, ∀ w ∈ outerRing half, ‖iteratedFDerivWithin ℝ j h (outerRing half) w‖ ≤ N) →
    ContDiffOn ℝ 3 (fun w => χ w * a w + (1 - χ w) * h w) (unitRing half) ∧
      ∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (fun w => χ w * a w + (1 - χ w) * h w) (unitRing half) w‖ ≤ C * (M + N) := by
  obtain ⟨D₁, hD₁, d₁⟩ := smooth_ball sχ 3 2
  obtain ⟨D₂, hD₂, d₂⟩ := smooth_ball (contDiff_const.sub sχ : ContDiff ℝ ∞ fun w => 1 - χ w) 3 2
  refine ⟨8 * D₁ + 8 * D₂, by linarith, fun half a h M N hM hN ca ba ch bh => ?_⟩
  have uR := unitRing_unique half
  have uO := outerRing_unique half
  have cχ {s : Set ℂ} : ContDiffOn ℝ 3 χ s := (contDiff_infty.mp sχ 3).contDiffOn
  have cχ' {s : Set ℂ} : ContDiffOn ℝ 3 (fun w => 1 - χ w) s := contDiffOn_const.sub cχ
  have c1 := cχ.mul ca
  have b1 := within_mul uR (by linarith) hM cχ ca (fun j hj w hw => d₁ _ uR j hj w hw hw.2.2.le) ba
  -- the outer part
  let g : ℂ → ℝ := fun w => (1 - χ w) * h w
  have c2 : ContDiffOn ℝ 3 g (outerRing half) := cχ'.mul ch
  have b2 := within_mul uO (by linarith) hN cχ' ch (fun j hj w hw => d₂ _ uO j hj w hw hw.2.2.le) bh
  have near (w : ℂ) (hw : ‖w‖ < 6 / 5) : g =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with y hy
    have hy : ‖y‖ < 6 / 5 := hy
    simp only [g, χ1 y hy.le, sub_self, zero_mul]
  have e1 : outerRing half = unitRing half ∩ {w | 11 / 10 < ‖w‖ ∧ ‖w‖ < 2} := by
    ext w
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith, h3⟩, h2, h3⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  have c3 : ContDiffOn ℝ 3 g (unitRing half) := fun w hw => by
    rcases lt_or_ge ‖w‖ (6 / 5) with h | h
    · exact (contDiffAt_const.congr_of_eventuallyEq (near w h)).contDiffWithinAt
    · have m : w ∈ outerRing half := ⟨hw.1, by linarith, hw.2.2⟩
      have := c2 w m
      rw [e1] at this
      exact (contDiffWithinAt_inter (outerRing_open.mem_nhds m.2)).mp this
  have b3 : ∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j g (unitRing half) w‖ ≤ 8 * D₂ * N := fun j hj w hw => by
    rcases lt_or_ge ‖w‖ (6 / 5) with h | h
    · rw [((near w h).filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq (near w h).self_of_nhds j, iteratedFDerivWithin_fun_zero]
      simp only [Pi.zero_apply, norm_zero]; positivity
    · have m : w ∈ outerRing half := ⟨hw.1, by linarith, hw.2.2⟩
      have := b2 j hj w m
      rwa [e1, iteratedFDerivWithin_inter_open outerRing_open m.2] at this
  refine ⟨c1.add c3, fun j hj w hw => (within_add uR c1 c3 b1 b3 j hj w hw).trans ?_⟩
  have h1 : 0 ≤ D₁ * N := by positivity
  have h2 : 0 ≤ D₂ * M := by positivity
  nlinarith

/-- Dilation of the argument by a factor at most one. -/
theorem within_dilate {s t : Set ℂ} (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) {f : ℂ → ℝ} {q N : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hN : 0 ≤ N) (m : MapsTo (fun w : ℂ => q • w) s t)
    (cf : ContDiffOn ℝ 3 f t) (bf : ∀ j ≤ 3, ∀ w ∈ t, ‖iteratedFDerivWithin ℝ j f t w‖ ≤ N) :
    ContDiffOn ℝ 3 (fun w => f (q • w)) s ∧ ∀ j ≤ 3, ∀ w ∈ s, ‖iteratedFDerivWithin ℝ j (fun w => f (q • w)) s w‖ ≤ 6 * N := by
  have cq : ContDiff ℝ 3 fun w : ℂ => q • w := contDiff_id.const_smul q
  refine ⟨cf.comp cq.contDiffOn m, fun j hj w hw => ?_⟩
  have nL : ‖q • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact (mul_le_mul hq1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h := norm_iteratedFDerivWithin_comp_le (n := j) (N := 3) cf cq.contDiffOn (by exact_mod_cast hj) ht hs m hw (C := N) (D := 1) (fun a ha => bf a (ha.trans hj) _ (m hw)) (fun a h1 ha => by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (cq.contDiffAt.of_le (by exact_mod_cast ha.trans hj)) hw, one_pow]
    have := affine_jets_one (q • ContinuousLinearMap.id ℝ ℂ) nL 0 w a h1
    simpa only [zero_add, _root_.smul_apply, ContinuousLinearMap.id_apply] using this)
  refine h.trans ?_
  have f6 : (j.factorial : ℝ) ≤ 6 := by exact_mod_cast (Nat.factorial_le hj).trans (by decide)
  rw [one_pow, mul_one]
  exact mul_le_mul_of_nonneg_right f6 hN

/-- **The interpolated graph near a cut as a normal graph over the base.** `R` is the scale of the ring, `B` the graph of the base, `B (R w) + a w` the plateau, `o` the graph of the outer
sheet, whose height over the base point `x` is `F x`, and `g` the interpolation with the weight `χ`. The surface point over `R p` has the height `H p`. -/
theorem blended_height (half : Bool) {χ : ℂ → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ1 : ∀ w, ‖w‖ ≤ 6 / 5 → χ w = 1) {r r₁ r₂ K : ℝ} {M N : ℕ → ℝ} (hr : 0 < r) (hr₁ : 0 < r₁)
    (hM : ∀ n, 0 ≤ M n) (hN : ∀ n, 0 ≤ N n) (hK : 0 ≤ K) :
    ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ 0 ≤ C ∧ ∀ (T G : V → V) (B a F o g : ℂ → ℝ) (R μ κ : ℝ), TubeBounds half T r M → TubeInverse half T G r₁ r₂ →
      (∀ n, ∀ j ≤ n, ∀ y ∈ tube half r₁, ‖iteratedFDerivWithin ℝ j G (tube half r₁) y‖ ≤ N n) → MapsTo (fun y => (T y).1) (tube half r) (side half) →
      (∀ y ∈ tube half r, ‖T y‖ ≤ 2 * ‖y‖) → ContDiffOn ℝ ∞ B (side half ∩ ball 0 r) → (∀ j ≤ 5, ∀ x ∈ side half ∩ ball 0 r, ‖iteratedFDerivWithin ℝ j B (side half ∩ ball 0 r) x‖ ≤ K) →
      (∀ x : ℂ, (x, (0 : ℝ)) ∈ tube half (r / 4) → (T (x, 0)).2 = B (T (x, 0)).1) → (∀ w ∈ unitRing half, (G (R • w, B (R • w))).2 = 0) →
      0 < R → R ≤ ρ₀ → 0 ≤ μ → μ ≤ ρ₀ → μ ^ 2 ≤ ρ₀ * R → 0 < κ → κ ≤ ρ₀ → κ ^ 2 ≤ ρ₀ * R →
      ContDiffOn ℝ 3 (fun w => B (R • w)) (unitRing half) → (∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (fun w => B (R • w)) (unitRing half) w‖ ≤ μ) →
      ContDiffOn ℝ 3 a (unitRing half) → (∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j a (unitRing half) w‖ ≤ κ) →
      ContDiffOn ℝ 3 (fun w => F ((5 / 4 * R) • w)) (unitRing half) →
      (∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j (fun w => F ((5 / 4 * R) • w)) (unitRing half) w‖ ≤ κ) →
      (∀ w ∈ outerRing half, ∃ x ∈ side half, ‖x - R • w‖ ≤ R / 10 ∧ T (x, F x) = (R • w, o w)) →
      (∀ w ∈ unitRing half, g w = χ w * (B (R • w) + a w) + (1 - χ w) * o w) →
      ∃ (ξ : ℂ → ℂ) (H : ℂ → ℝ), ContinuousOn ξ (midRing half) ∧
        (∀ p ∈ midRing half, p + ξ p ∈ unitRing half ∧ ‖ξ p‖ ≤ C * (R + (μ + κ) ^ 2 / R) ∧ T (R • p, H p) = (R • (p + ξ p), g (p + ξ p)) ∧
          ∀ x ∈ side half, ‖x - p‖ ≤ 1 / 10 → (G (R • x, g x)).1 = R • p → x = p + ξ p) ∧
        ContDiffOn ℝ 3 H (midRing half) ∧ (∀ j ≤ 3, ∀ p ∈ interior (midRing half), ‖iteratedFDeriv ℝ j H p‖ ≤ C * κ) ∧
        ∀ j ≤ 3, ∀ p ∈ midRing half, ‖iteratedFDerivWithin ℝ j H (midRing half) p‖ ≤ C * κ := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, outer⟩ := outer_graph_height half hr hM hK
  obtain ⟨C₂, hC₂, blend⟩ := blend_within sχ χ1
  let s := min r₁ 1
  have hs : 0 < s := lt_min hr₁ one_pos
  have s1 : s ≤ r₁ := min_le_left _ _
  obtain ⟨ρ₂, C₃, hρ₂, hC₃, height⟩ := tube_graph_height half hs (min_le_right _ _) (hN 5)
  -- the constant for the difference to the base
  let L := C₂ * (1 + 6 * C₁)
  have hL : 1 ≤ L := by
    have : 1 ≤ 1 + 6 * C₁ := by linarith
    exact one_le_mul_of_one_le_of_one_le hC₂ this
  let ρ₀ := min (ρ₁ / 2) (min (ρ₂ / (4 * L ^ 2)) (1 / (4 * L ^ 2)))
  refine ⟨ρ₀, C₃ * L ^ 2, by positivity, by positivity, ?_⟩
  intro T G B a F o g R μ κ hT hG bG mT nT sB bB zB zG hR hRρ hμ hμρ hμR hκ hκρ hκR cb bb ca ba cF bF ho hg
  have L2 : L ≤ L ^ 2 := le_self_pow₀ hL (by norm_num)
  have p1 : ρ₀ ≤ ρ₁ / 2 := min_le_left _ _
  have p2 : ρ₀ ≤ ρ₂ / (4 * L ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have p3 : ρ₀ ≤ 1 / (4 * L ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  have q2 : 4 * L ^ 2 * ρ₀ ≤ ρ₂ := by rw [le_div_iff₀ (by positivity)] at p2; linarith
  have q3 : 4 * L ^ 2 * ρ₀ ≤ 1 := by rw [le_div_iff₀ (by positivity)] at p3; linarith
  have ρ0 : 0 < ρ₀ := by positivity
  have R1 : 0 < 5 / 4 * R := by positivity
  obtain ⟨ξ₁, H₁, -, d2, d3, -, d5⟩ := outer T B (fun w => F ((5 / 4 * R) • w)) (5 / 4 * R) κ hT mT nT sB bB zB R1 (by linarith) hκ (by linarith) (by nlinarith) cF bF
  -- the outer graph
  let h : ℂ → ℝ := fun w => H₁ ((4 / 5 : ℝ) • w)
  have mO : MapsTo (fun w : ℂ => (4 / 5 : ℝ) • w) (outerRing half) (midRing half) := fun w hw => by
    refine ⟨by change (4 / 5 : ℝ) • w ∈ side half; rw [Complex.real_smul]; exact side_smul (by norm_num) hw.1, ?_⟩
    have n : ‖(4 / 5 : ℝ) • w‖ = 4 / 5 * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 := hw.2.1
    have h2 := hw.2.2
    change 13 / 20 < ‖(4 / 5 : ℝ) • w‖ ∧ ‖(4 / 5 : ℝ) • w‖ < 37 / 20
    rw [n]; constructor <;> linarith
  have oM : IsOpen {p : ℂ | 13 / 20 < ‖p‖ ∧ ‖p‖ < 37 / 20} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have uM : UniqueDiffOn ℝ (midRing half) := (side_unique half).inter oM
  obtain ⟨ch, bh⟩ := within_dilate (outerRing_unique half) uM (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num) (by positivity) mO d3 d5
  have eo (w) (hw : w ∈ outerRing half) : o w = B (R • w) + h w := by
    obtain ⟨x, hx, hd, he⟩ := ho w hw
    obtain ⟨-, -, e1, e2⟩ := d2 _ (mO hw)
    have k1 : (5 / 4 * R) • ((4 / 5 : ℝ) • w) = R • w := by rw [smul_smul]; congr 1; ring
    let y : ℂ := (5 / 4 * R)⁻¹ • x
    have k2 : (5 / 4 * R) • y = x := by simp only [y]; rw [smul_smul, mul_inv_cancel₀ R1.ne', one_smul]
    have hy : y ∈ side half := by simp only [y]; rw [Complex.real_smul]; exact side_smul (by positivity) hx
    have dy : ‖y - (4 / 5 : ℝ) • w‖ ≤ 1 / 10 := by
      have : (5 / 4 * R) • (y - (4 / 5 : ℝ) • w) = x - R • w := by rw [smul_sub, k2, k1]
      have n := congrArg norm this
      rw [norm_smul, Real.norm_of_nonneg R1.le] at n
      have : 5 / 4 * R * ‖y - (4 / 5 : ℝ) • w‖ ≤ R / 10 := by rw [n]; exact hd
      by_contra hc
      have := mul_lt_mul_of_pos_left (not_le.mp hc) R1
      linarith
    have := e2 y hy dy (by rw [k2, he, k1])
    rw [← this] at e1
    simp only [k2, k1, he] at e1
    exact congrArg Prod.snd e1
  obtain ⟨cδ, bδ⟩ := blend half a h κ (6 * (C₁ * κ)) hκ.le (by positivity) ca ba ch bh
  have Lκ : C₂ * (κ + 6 * (C₁ * κ)) = L * κ := by simp only [L]; ring
  rw [Lκ] at bδ
  let δ : ℂ → ℝ := fun w => χ w * a w + (1 - χ w) * h w
  have eg (w) (hw : w ∈ unitRing half) : g w = B (R • w) + δ w := by
    rw [hg w hw]
    rcases le_or_gt ‖w‖ (6 / 5) with h1 | h1
    · simp only [δ, χ1 w h1]; ring
    · rw [eo w ⟨hw.1, by linarith, hw.2.2⟩]; simp only [δ]; ring
  have uR := unitRing_unique half
  have cg : ContDiffOn ℝ 3 g (unitRing half) := (cb.add cδ).congr eg
  have bg : ∀ j ≤ 3, ∀ w ∈ unitRing half, ‖iteratedFDerivWithin ℝ j g (unitRing half) w‖ ≤ μ + L * κ := fun j hj w hw => by
    rw [iteratedFDerivWithin_congr eg hw]
    exact within_add uR cb cδ bb bδ j hj w hw
  have hG' : tube half s ⊆ tube half r₁ := tube_mono half s1
  have e1 : tube half s = tube half r₁ ∩ ball 0 s := by
    rw [tube, tube, inter_assoc, inter_eq_self_of_subset_right (ball_subset_ball s1)]
  have Lκ0 : 0 < L * κ := by positivity
  have t1 : L * κ ≤ L * ρ₀ := mul_le_mul_of_nonneg_left hκρ (by linarith)
  have t2 : L * ρ₀ ≤ L ^ 2 * ρ₀ := mul_le_mul_of_nonneg_right L2 ρ0.le
  have t3 : ρ₀ ≤ L ^ 2 * ρ₀ := le_mul_of_one_le_left ρ0.le (hL.trans L2)
  have sq : (μ + L * κ) ^ 2 ≤ ρ₂ * R := by
    have h1 : (μ + L * κ) ^ 2 ≤ 2 * μ ^ 2 + 2 * L ^ 2 * κ ^ 2 := by nlinarith [sq_nonneg (μ - L * κ)]
    have h2 : 2 * L ^ 2 * κ ^ 2 ≤ 2 * L ^ 2 * (ρ₀ * R) := mul_le_mul_of_nonneg_left hκR (by positivity)
    have h3 : ρ₀ * R ≤ L ^ 2 * ρ₀ * R := mul_le_mul_of_nonneg_right t3 hR.le
    have h4 : 4 * L ^ 2 * ρ₀ * R ≤ ρ₂ * R := mul_le_mul_of_nonneg_right q2 hR.le
    linarith
  obtain ⟨ξ, H, a1, a2, -, -, a5, a6, a7⟩ := height G R (μ + L * κ) (L * κ) g (fun w => B (R • w)) (hG.smooth.mono hG')
    (fun j hj y hy => by rw [e1, iteratedFDerivWithin_inter_open isOpen_ball hy.2]; exact bG 5 j hj y (hG' hy)) hG.zero
    (by rw [e1, fderivWithin_inter (isOpen_ball.mem_nhds (mem_ball_self hs))]; exact hG.deriv) (fun h y hy h0 => hG.edge h y (hG' hy) h0) hR (by linarith) (by positivity) (by linarith) sq Lκ0 (by linarith)
    cg bg (cb.mono interior_subset)
    (fun j hj w hw => by
      have hn := mem_interior_iff_mem_nhds.mp hw
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv uR ((cb.contDiffAt hn).of_le (by exact_mod_cast hj)) (interior_subset hw)]
      exact (bb j hj w (interior_subset hw)).trans (by linarith))
    (fun j hj w hw => by
      have hn := mem_interior_iff_mem_nhds.mp hw
      have ev : (fun w => g w - B (R • w)) =ᶠ[𝓝 w] δ := by
        filter_upwards [hn] with y hy
        rw [eg y hy, add_sub_cancel_left]
      rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds, ← iteratedFDerivWithin_eq_iteratedFDeriv uR ((cδ.contDiffAt hn).of_le (by exact_mod_cast hj)) (interior_subset hw)]
      exact bδ j hj w (interior_subset hw))
    (fun w hw => zG w (interior_subset hw))
  have c0 : C₃ * (L * κ) ≤ C₃ * L ^ 2 * κ := by
    rw [mul_assoc C₃]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L2 hκ.le) hC₃
  refine ⟨ξ, H, a1, fun p hp => ?_, a5, fun j hj p hp => (a6 j hj p hp).trans c0, fun j hj p hp => (a7 j hj p hp).trans c0⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := a2 p hp
  refine ⟨b1, b3.trans ?_, by rw [← b4]; exact (hG.right _ (hG' b2)).2, b5⟩
  rw [mul_assoc C₃]
  refine mul_le_mul_of_nonneg_left ?_ hC₃
  have k1 : (μ + L * κ) ^ 2 ≤ L ^ 2 * (μ + κ) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have := le_mul_of_one_le_left hμ hL
    linarith
  have k2 : R ≤ L ^ 2 * R := le_mul_of_one_le_left hR.le (hL.trans L2)
  calc R + (μ + L * κ) ^ 2 / R ≤ L ^ 2 * R + L ^ 2 * (μ + κ) ^ 2 / R := add_le_add k2 (div_le_div_of_nonneg_right k1 hR.le)
    _ = _ := by ring


end Steklov.Realization.Analytic.Collar
