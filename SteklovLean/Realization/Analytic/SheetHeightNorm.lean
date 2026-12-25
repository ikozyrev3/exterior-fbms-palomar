module

public import SteklovLean.Realization.Analytic.FullPoleField
public import SteklovLean.Realization.Analytic.HoleSourceHeight

@[expose] public section

/-! For lem:sheet: the height norm on a sheet with several holes, its sums, and its bounds for the solution with a source near one
hole and for the solution with a source away from the holes. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_70c8ddaa_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The height norm on the sheet `t ≥ a` with holes of radii `Sh j` around `(τ j, c j)` is at most `M`**: the `C^{2,α}` norm in
log-polar coordinates around every centre on `Sh j ≤ r ≤ κ j` (the norm at scale `r`); the `C^{2,α}` norm in `(t, θ)` on the part
of `a ≤ t ≤ S` at distance at least `κ j` from every centre; and on the end `t ≥ S` the limit together with the `C^{2,α}` norm
of `e^{δt}(u - u_∞)`. -/
def SheetHeightBound {ι : Type*} (α : ℝ≥0) (δ a : ℝ) (τ c Sh κ : ι → ℝ) (S : ℝ) (u : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  (∀ j, PatchC2Bound α {z | a ≤ (centrePolar (τ j) (c j) z).1 ∧ Sh j ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ κ j}
    (fun z => u (centrePolar (τ j) (c j) z)) M) ∧
  PatchC2Bound α {p | a ≤ p.1 ∧ p.1 ≤ S ∧ ∀ j, κ j ≤ holeDist (τ j) (c j) p} u M ∧
  ∃ (l : ℝ) (w : ℝ × ℝ → ℝ), |l| ≤ M ∧ (∀ p : ℝ × ℝ, S ≤ p.1 → u p = l + Real.exp (-δ * p.1) * w p) ∧
    PatchC2Bound α {p | S ≤ p.1} w M

/-- The radii `κ j` of the annuli in the height norm: larger than the holes, at most one, with disjoint closed disks, and with
inverses at most `K`. -/
structure SheetHeightRadii {ι : Type*} (τ c Sh κ : ι → ℝ) (K : ℝ) : Prop where
  above : ∀ j, Sh j < κ j
  le_one : ∀ j, κ j ≤ 1
  disjoint : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ κ i → κ j < holeDist (τ j) (c j) p
  inv_le : ∀ j, (κ j)⁻¹ ≤ K

theorem PatchC2Bound.add {α : ℝ≥0} {D : Set (ℝ × ℝ)} {g g' : ℝ × ℝ → ℝ} {M M' : ℝ} (h : PatchC2Bound α D g M)
    (h' : PatchC2Bound α D g' M') : PatchC2Bound α D (fun z => g z + g' z) (M + M') :=
  ((h.sub (patchC2Bound_zero.sub h')).mono (by linarith)).congr fun z _ => by ring

section
variable {ι : Type*} {α : ℝ≥0} {δ a S M M' : ℝ} {τ c Sh κ : ι → ℝ} {u v : ℝ × ℝ → ℝ}

theorem SheetHeightBound.mono (h : SheetHeightBound α δ a τ c Sh κ S u M) (hM : M ≤ M') :
    SheetHeightBound α δ a τ c Sh κ S u M' := by
  obtain ⟨h1, h2, l, w, h3, h4, h5⟩ := h
  exact ⟨fun j => (h1 j).mono hM, h2.mono hM, l, w, h3.trans hM, h4, h5.mono hM⟩

theorem sheetHeightBound_zero : SheetHeightBound α δ a τ c Sh κ S (fun _ => 0) 0 :=
  ⟨fun _ => patchC2Bound_zero, patchC2Bound_zero, 0, fun _ => 0, abs_zero.le, fun _ _ => by simp, patchC2Bound_zero⟩

theorem SheetHeightBound.add (h : SheetHeightBound α δ a τ c Sh κ S u M) (h' : SheetHeightBound α δ a τ c Sh κ S v M') :
    SheetHeightBound α δ a τ c Sh κ S (fun p => u p + v p) (M + M') := by
  obtain ⟨h1, h2, l, w, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', l', w', h3', h4', h5'⟩ := h'
  refine ⟨fun j => (h1 j).add (h1' j), h2.add h2', l + l', fun p => w p + w' p, (abs_add_le _ _).trans (add_le_add h3 h3'),
    fun p hp => ?_, h5.add h5'⟩
  beta_reduce
  rw [h4 p hp, h4' p hp]
  ring

theorem SheetHeightBound.sum {β : Type*} (s : Finset β) {N : β → ℝ} {w : β → ℝ × ℝ → ℝ}
    (h : ∀ i, SheetHeightBound α δ a τ c Sh κ S (w i) (N i)) :
    SheetHeightBound α δ a τ c Sh κ S (fun p => ∑ i ∈ s, w i p) (∑ i ∈ s, N i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact sheetHeightBound_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end

/-- The Euclidean distance to a centre is at most `3/2` times the maximum distance. -/
theorem centreDist_le_dist {a : ℝ} (t : Ici a) (c : ℝ) (p : FilledCylinder a) :
    centreDist t.val c p ≤ 3 / 2 * dist p (t, (c : AddCircle (2 * Real.pi))) := by
  set D := dist p (t, (c : AddCircle (2 * Real.pi))) with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have h1 : |p.1.val - t.val| ≤ D := le_max_left (dist p.1 t) _
  have h2 : ‖p.2 - (c : AddCircle (2 * Real.pi))‖ ≤ D := by
    rw [← dist_eq_norm]
    exact le_max_right (dist p.1 t) _
  have h3 : (p.1.val - t.val) ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith

theorem holeDist_le_dist {a τ c : ℝ} (hτ : a ≤ τ) {p : ℝ × ℝ} (hp : a ≤ p.1) :
    holeDist τ c p ≤ 3 / 2 * dist (cylinderPoint a p) ((⟨τ, hτ⟩ : Ici a), (c : AddCircle (2 * Real.pi))) := by
  rw [← centreDist_sheetJetPoint τ c hp]
  exact centreDist_le_dist ⟨τ, hτ⟩ c _

theorem holeDist_le_plane {a τ c : ℝ} (hτ : a ≤ τ) {p : ℝ × ℝ} (hp : a ≤ p.1) : holeDist τ c p ≤ 3 / 2 * dist p (τ, c) := by
  refine (holeDist_le_dist hτ hp).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have e : cylinderPoint a (τ, c) = ((⟨τ, hτ⟩ : Ici a), (c : AddCircle (2 * Real.pi))) :=
    Prod.ext (Subtype.ext (halfLineRetraction_eq hτ)) rfl
  rw [← e]
  exact dist_cylinderPoint_le hp hτ

/-- The half disk of radius `ϱ` around a point of the sheet, and log-polar coordinates in it. -/
theorem mapsTo_halfDisk {a τ c ϱ : ℝ} {z : ℝ × ℝ} (h1 : a ≤ (centrePolar τ c z).1) (h2 : Real.exp (-z.1) ≤ ϱ) :
    centrePolar τ c z ∈ {p : ℝ × ℝ | a ≤ p.1 ∧ dist p (τ, c) ≤ ϱ} := by
  refine ⟨h1, ?_⟩
  have he := Real.exp_pos (-z.1)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  change max |τ + _ - τ| |c + _ - c| ≤ _
  rw [add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos he]
  exact max_le ((mul_le_of_le_one_right he.le (Real.abs_cos_le_one _)).trans h2)
    ((mul_le_of_le_one_right he.le (Real.abs_sin_le_one _)).trans h2)

theorem convex_halfDisk (a τ c ϱ : ℝ) : Convex ℝ {p : ℝ × ℝ | a ≤ p.1 ∧ dist p (τ, c) ≤ ϱ} :=
  ((convex_Ici a).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter (convex_closedBall (τ, c) ϱ)

/-- Values of the reflected jet around a centre in log-polar coordinates. -/
theorem reflectedDiskJet_centrePolar {b a : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (J : FilledC2HolderJet b α)
    (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) (ha : 0 ≤ a) (s θ : ℝ) {z : ℝ × ℝ} (hz : a ≤ z.1)
    (hc : b ≤ (centrePolar s θ z).1) :
    values (((reflectedDiskJet hα J hB s θ a).jet ha hα1).val 0) (cylinderPoint a z) =
      values (J.val 0) (cylinderPoint b (centrePolar s θ z)) := by
  have hp : cylinderPoint a z = ((⟨z.1, hz⟩ : Ici a), (z.2 : AddCircle (2 * Real.pi))) :=
    Prod.ext (Subtype.ext (halfLineRetraction_eq hz)) rfl
  rw [hp]
  refine (((reflectedDiskJet hα J hB s θ a).coordinates_real ha hα1 ⟨z.1, hz⟩ z.2).1).trans ?_
  refine (filledNeumannReflectedCoordinates_restrict hα J hB 0 ⟨(centrePolar s θ z).1, hc⟩ _).trans ?_
  exact congrArg _ (Prod.ext (Subtype.ext (halfLineRetraction_eq hc).symm) rfl)

/-- **The height norm on the sheet with all holes, for a source near the hole `i`.** The centres `(τ j, c j)` have pairwise
distance at least `g`. There are `B₁`, `n₁`, and for all `E`, `e` constants `B`, `n`, depending only on `α`, `δ`, `C`, `g`, `E` and
`e`, such that for every `k` with `B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e`, `Y = 1 + |log R|`, the height norm of the solution with the
radius `stripRadius d (τ i) k` at the centre `i` and arbitrary radii `κ j ≤ g/4` elsewhere is at most `B Y^n M`. -/
theorem holeSourceField_sheet_height {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ C g : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hC : 1 ≤ C) (hg : 0 < g) (hg1 : g ≤ 1) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ,
    ∃ (B : ℝ) (n : ℕ), 1 ≤ B ∧ ∀ {ι : Type*} {d R M : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (τ c Sh : ι → ℝ)
      (hτ : ∀ j, filledDoublingA d ≤ τ j), (∀ j, τ j ≤ filledDoublingT d + 1) →
      (∀ i j, i ≠ j → ∀ p, g ≤ holeDist (τ i) (c i) p + holeDist (τ j) (c j) p) → 0 < R → R ≤ 1 →
      1 / |d| ≤ C * (1 + |Real.log R|) → 0 < M → ∀ i, (τ i = filledDoublingA d ∨ filledDoublingA d + 1 ≤ τ i) →
      ∀ q : CompactFourSource α,
      IsAnnularHoleSource (filledDoublingComplexEndDomain d (filledDoublingScale d (τ i)) (τ i, c i)) R M q →
      ∀ k : ℕ, B1 * (1 + |Real.log R|) ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * (1 + |Real.log R|) ^ e →
        ∀ κ : ι → ℝ, κ i = stripRadius d (τ i) k → (∀ j, κ j ≤ g / 4) →
          SheetHeightBound α δ (filledDoublingA d) τ c Sh κ (filledDoublingT d + 12)
            (holeSourceField hd0 hd hα hα1 hδ hδ1 ⟨τ i, hτ i⟩ (c i) q) (B * (1 + |Real.log R|) ^ n * M) := by
  obtain ⟨B1, n1, hB1, h⟩ := holeSource_height_norm_at (L := 12) hα hα1 hδ hδ1 (by norm_num) hC
  refine ⟨B1, n1, hB1, fun {E} hE e => ?_⟩
  obtain ⟨B, n, hB, h⟩ := h hE e
  refine ⟨120 * B, n, by linarith, ?_⟩
  intro ι d R M hd0 hd τ c Sh hτ hT hgap hR hR1 hdY hM i hcase q hq k hk1 hk2 κ hκi hκ
  obtain ⟨x1, hx1d⟩ : ∃ x1, x1 = Real.log (centreScale d (τ i)) + 5 * (k : ℝ) := ⟨_, rfl⟩
  obtain ⟨h2, h3, h4, h5, h6⟩ := h hd0 hd ⟨τ i, hτ i⟩ (c i) hcase (by have := hT i; change τ i + 11 ≤ _; linarith)
    hR hR1 hdY hM q hq k hk1 hk2 x1 hx1d
  replace hκi : κ i = Real.exp (-x1) := by rw [hκi, hx1d]; rfl
  set Y := 1 + |Real.log R| with hY
  have hY0 : 0 < Y := by positivity
  set N := B * Y ^ n * M with hN
  have hN0 : 0 ≤ N := by positivity
  have hNe : 120 * B * Y ^ n * M = 120 * N := by rw [hN]; ring
  have hκ0 := log_centreScale_nonneg d (τ i)
  have hx1 : Real.log (centreScale d (τ i)) ≤ x1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hκg : Real.exp (-x1) ≤ g / 4 := hκi ▸ hκ i
  rw [hNe]
  -- the compact part of the field `i`, on every set at distance `≥ (2/3) e^{-x₁}`
  have hcomp {D : Set (ℝ × ℝ)} (hD : ∀ p ∈ D, filledDoublingA d ≤ p.1 ∧ p.1 ≤ filledDoublingT d + 12 ∧
      Real.exp (-x1) ≤ holeDist (τ i) (c i) p) :
      PatchC2Bound α D (holeSourceField hd0 hd hα hα1 hδ hδ1 ⟨τ i, hτ i⟩ (c i) q) N := by
    have hT' (p : ℝ × ℝ) (hp : p ∈ D) : filledDoublingA d ≤ p.1 ∧ cylinderPoint (filledDoublingA d) p ∈
        {p : FilledCylinder (filledDoublingA d) | p.1.val ≤ filledDoublingT d + 12 ∧ 4 * (Real.exp (-x1) / 6) ≤
          dist p ((⟨τ i, hτ i⟩ : Ici (filledDoublingA d)), (c i : AddCircle (2 * Real.pi)))} := by
      refine ⟨(hD p hp).1, ?_, ?_⟩
      · change (halfLineRetraction (filledDoublingA d) p.1).val ≤ _
        rw [halfLineRetraction_eq (hD p hp).1]
        exact (hD p hp).2.1
      · have h7 := holeDist_le_dist (c := c i) (hτ i) (hD p hp).1
        have h8 := (hD p hp).2.2
        linarith
    exact (patchC2Bound_of_scaledNorm _ hT' h4).congr
      fun p hp => holeSourceJet_value hd0 hd _ _ hα hα1 hδ hδ1 q p (hD p hp).1
  refine ⟨fun j => ?_, (hcomp fun p hp => ⟨hp.1, hp.2.1, hκi ▸ hp.2.2 i⟩).mono (by linarith), ?_⟩
  · by_cases hij : i = j
    · subst hij
      have hz1 (z : ℝ × ℝ) (hz : Real.exp (-z.1) ≤ κ i) : x1 ≤ z.1 := by
        rw [hκi] at hz
        linarith [Real.exp_le_exp.mp hz]
      refine ((patchC2Bound_of_unitSize _ (D := {z | filledDoublingA d ≤ (centrePolar (τ i) (c i) z).1 ∧
        Sh i ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ κ i}) h3
        (fun z hz => ⟨hx1.trans (hz1 z hz.2.2), hz1 z hz.2.2⟩) hN0).mono (by linarith)).congr fun z hz => ?_
      refine (reflectedDiskJet_centrePolar hα hα1.le _ _ hκ0 (τ i) (c i) (hx1.trans (hz1 z hz.2.2)) hz.1).trans ?_
      exact holeSourceJet_value hd0 hd _ _ hα hα1 hδ hδ1 q _ hz.1
    · refine (hcomp (D := {p | filledDoublingA d ≤ p.1 ∧ dist p (τ j, c j) ≤ g / 4}) fun p hp => ⟨hp.1, ?_, ?_⟩).comp_centrePolar
        hα1.le hN0 (convex_halfDisk _ _ _ _) (fun z hz => ?_) (fun z hz => mapsTo_halfDisk hz.1 (hz.2.2.trans (hκ j)))
      · have h7 : |p.1 - τ j| ≤ g / 4 := (le_max_left (dist p.1 (τ j)) (dist p.2 (c j))).trans hp.2
        have := hT j
        linarith [(abs_le.mp h7).2]
      · have h7 := holeDist_le_plane (c := c j) (hτ j) hp.1
        have h8 := hgap i j hij p
        have h9 := hp.2
        linarith
      · have h7 : Real.exp (-z.1) ≤ 1 := hz.2.2.trans ((hκ j).trans (by linarith))
        linarith [Real.exp_le_one_iff.mp h7]
  · have ha := hτ i
    have hTi := hT i
    refine ⟨_, _, h5.trans (by linarith), fun p hp => omegaCorrection_end_value hd0 hd hα1.le hδ.le hδ1.le _ _ p (by linarith), ?_⟩
    refine (patchC2Bound_of_jet _ (T := {p | τ i + 8 + 2 < p.1.val}) (fun p hp => ?_) ((abs_nonneg _).trans h5)
      (fun p hp k => (abs_values_le_norm (sourceRestriction _ (_ : FilledCylinderSource _ α)) ⟨p, hp⟩).trans (h6 k))
      (fun k _ p hp r hr => (values_holder_bound (sourceRestriction _ (_ : FilledCylinderSource _ α)) ⟨p, hp⟩
        ⟨r, hr⟩).trans (mul_le_mul_of_nonneg_right (h6 k) (Real.rpow_nonneg dist_nonneg _)))).mono (by linarith)
    have hp' : filledDoublingT d + 12 ≤ p.1 := hp
    refine ⟨by linarith, ?_⟩
    change τ i + 8 + 2 < (halfLineRetraction (filledDoublingA d) p.1).val
    rw [halfLineRetraction_eq (by linarith)]
    linarith

/-- **The height norm of the solution with a source away from the holes.** -/
theorem farSourceField_sheet_height {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ι : Type*} {d : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (τ c Sh κ : ι → ℝ), (∀ j, κ j ≤ 1) →
      ∀ F : FilledCylinderSource (filledDoublingA d) α,
        SheetHeightBound α δ (filledDoublingA d) τ c Sh κ (filledDoublingT d + 12) (farSourceField hd0 hd hα hα1 hδ hδ1 F)
          (B * (1 + |d|⁻¹) * ‖F‖) := by
  have hK := filledCylinderCompleteC2Constant_nonneg α hδ hδ1
  have hΩ := filledOmegaC2JetBound_nonneg
  set K := filledCylinderCompleteC2Constant α δ with hKd
  refine ⟨(120 * (128 * filledOmegaC2JetBound) + 1) * K, by positivity, ?_⟩
  intro ι d hd0 hd τ c Sh κ hκ F
  have hc := (filledDoublingInverseCLM_spec hd0 hd hα hα1 hδ hδ1 F).2.2.2.1
  set z := filledDoublingInverseCLM hd0 hd hα hα1 hδ hδ1 F with hz
  set N := K * (1 + |d|⁻¹) * ‖F‖ with hN
  have hN0 : 0 ≤ N := by positivity
  have hc' : |z.1| + ‖z.2‖ ≤ N := hc
  have h0 := abs_nonneg z.1
  have h0' := norm_nonneg z.2
  have hJ : ‖filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2‖ ≤ 128 * filledOmegaC2JetBound * N := by
    refine (norm_filledNativeCorrectionC2Jet_le hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2).trans ?_
    calc _ ≤ 8 * filledOmegaC2JetBound * (16 * N) := by gcongr; linarith
      _ = _ := by ring
  have hΩN : 0 ≤ 128 * filledOmegaC2JetBound * N := by positivity
  have hv (p : ℝ × ℝ) (hp : filledDoublingA d ≤ p.1) := filledNativeCorrectionC2Jet_value hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2 p hp
  have hall : PatchC2Bound α {p : ℝ × ℝ | filledDoublingA d ≤ p.1} (farSourceField hd0 hd hα hα1 hδ hδ1 F)
      (128 * filledOmegaC2JetBound * N) :=
    (patchC2Bound_of_norm _ (fun _ hp => hp) hJ).congr hv
  have hconv : Convex ℝ {p : ℝ × ℝ | filledDoublingA d ≤ p.1} := (convex_Ici _).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have e : (120 * (128 * filledOmegaC2JetBound) + 1) * K * (1 + |d|⁻¹) * ‖F‖ = 120 * (128 * filledOmegaC2JetBound * N) + N := by
    rw [hN]; ring
  rw [e]
  refine ⟨fun j => ((hall.comp_centrePolar hα1.le hΩN hconv (fun y hy => ?_) (fun y hy => hy.1)).mono (by linarith)),
    (hall.restrict fun p hp => hp.1).mono (by linarith), z.1, fun p => values (z.2.val 0) (cylinderPoint (filledDoublingA d) p),
    by linarith, fun p hp => ?_, (patchC2Bound_of_norm z.2 (fun p hp => ?_) (by linarith : ‖z.2‖ ≤ N)).mono (by linarith)⟩
  · have h7 : Real.exp (-y.1) ≤ 1 := hy.2.2.trans (hκ j)
    linarith [Real.exp_le_one_iff.mp h7]
  · have := doublingA_le_T hd0 hd
    exact omegaCorrection_end_value hd0 hd hα1.le hδ.le hδ1.le z.1 z.2 p (by linarith)
  · have := doublingA_le_T hd0 hd
    have hp' : filledDoublingT d + 12 ≤ p.1 := hp
    linarith


end Steklov.Realization.Analytic
