module

public import SteklovLean.Realization.Analytic.AnnulusSheetOperator
public import SteklovLean.Realization.Finite.DoublingSheetPatch

@[expose] public section

/-! **prop:operator on the outer sheets of the doubling.** The heights `∓u` of the sheets have the derivatives `ρ^{-n} τ (d⁻¹ + |log ρ|)` at chord distance `ρ` from the
centres (`region_jets`), up to the height `artanh c + 10 log(1/d) + 3`. Hence on patches of size `r ≤ ρ` the bound `κ` of `annulus_sheet_operator` is
`C τ (1 + m) (d⁻¹ + |log ρ|)`, with `m` the total mass of the weights and an explicit power of `d⁻¹`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.FieldChord SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic.Jets
set_option backward.isDefEq.respectTransparency false
variable {I J : Type} [Fintype I] [Fintype J]

theorem HB1.congr_on {S : Set ℝ} {α B : ℝ} {f g : ℝ → ℝ} (hf : HB1 S α B f) (e : ∀ s ∈ S, g s = f s) : HB1 S α B g := by
  obtain ⟨h1, f', h2, h3⟩ := hf
  exact ⟨h1.congr e, f', fun t ht => (h2 t ht).congr (fun s hs => e s hs) (e t ht), h3⟩

theorem IsJet.congr {D : Set (ℝ × ℝ)} {u v : Fin 6 → ℝ × ℝ → ℝ} (hu : IsJet D u) (e : ∀ p ∈ D, ∀ j, v j p = u j p) : IsJet D v where
  d1 p hp := ((hu.d1 p hp).congr (fun _ ht => e _ ht 0) (e p hp 0)).congr_deriv (e p hp 1).symm
  d2 p hp := ((hu.d2 p hp).congr (fun _ ht => e _ ht 0) (e p hp 0)).congr_deriv (e p hp 2).symm
  d11 p hp := ((hu.d11 p hp).congr (fun _ ht => e _ ht 1) (e p hp 1)).congr_deriv (e p hp 3).symm
  d12 p hp := ((hu.d12 p hp).congr (fun _ ht => e _ ht 1) (e p hp 1)).congr_deriv (e p hp 4).symm
  d21 p hp := ((hu.d21 p hp).congr (fun _ ht => e _ ht 2) (e p hp 2)).congr_deriv (e p hp 4).symm
  d22 p hp := ((hu.d22 p hp).congr (fun _ ht => e _ ht 2) (e p hp 2)).congr_deriv (e p hp 5).symm

/-- The height of the sheet `i` of a doubling on the patch of size `r` at `(t, θ)`. -/
def doublingHeight (τ d : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J) (i : Fin 2) (t θ r : ℝ) (v : ℝ × ℝ) : ℝ :=
  sheetFactor τ i * StripJacobi.translated d A (t + r * v.1, θ + r * v.2)

/-- The bound for the height with its derivatives on patches of size `r ≤ ρ` at chord distance `ρ` from the centres. -/
def heightBound (τ d ρ : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) I J) : ℝ := τ * ((1 + mass A) * (d⁻¹ + |Real.log ρ|))

theorem doubling_height_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J,
    (∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) → ∀ (τ ρ r t θ : ℝ) (i : Fin 2) (D : Set (ℝ × ℝ)), 0 < τ → 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ →
      (∀ v ∈ D, (t + r * v.1, θ + r * v.2) ∈ chordRegion A ρ) →
      C3Bound D (C * heightBound τ d ρ A) (doublingHeight τ d A i t θ r) ∧
      ∀ v ∈ D, doublingSheets τ d A i (cylinderPoint (Real.artanh (realizationCriticalParameter d)) (t + r * v.1, θ + r * v.2)) = doublingHeight τ d A i t θ r v := by
  choose C hC jets using region_jets (I := I) (J := J)
  let K := ∑ n ∈ Finset.range 4, C n
  have K0 : 0 < K := Finset.sum_pos (fun n _ => hC n) ⟨0, by simp⟩
  have CK (n : ℕ) (hn : n ≤ 3) : C n ≤ K := Finset.single_le_sum (f := C) (fun n _ => (hC n).le) (Finset.mem_range.mpr (by omega))
  refine ⟨K, K0, ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.range 4)).mpr fun n _ => jets n, self_mem_nhdsWithin] with d hj hd
  change 0 < d at hd
  intro A hA τ ρ r t θ i D hτ hρ hρ1 hr hrρ hD
  have J (n : ℕ) (hn : n ≤ 3) := hj n (Finset.mem_range.mpr (by omega)) A hA ρ hρ hρ1
  have m0 := mass_nonneg A
  have L0 : 0 ≤ d⁻¹ + |Real.log ρ| := by positivity
  have pt (v) (hv : v ∈ D) (n : ℕ) (hn : n ≤ 3) : ContDiffAt ℝ 3 (doublingHeight τ d A i t θ r) v ∧ ‖iteratedFDeriv ℝ n (doublingHeight τ d A i t θ r) v‖ ≤ K * heightBound τ d ρ A := by
    let g : ℝ × ℝ → ℝ := fun y => StripJacobi.translated d A ((t, θ) + y)
    have mv : (t, θ) + r • v ∈ chordRegion A ρ := hD v hv
    have cg : ContDiffAt ℝ 3 g (r • v) :=
      ContDiffAt.comp (r • v) (g := StripJacobi.translated d A) (f := fun y => (t, θ) + y) ((J 0 (by norm_num) _ mv).2.1.of_le (by simp)) (contDiffAt_const.add contDiffAt_id)
    have cs : ContDiffAt ℝ 3 (fun v => g (r • v)) v := ContDiffAt.comp v (g := g) (f := fun v => r • v) cg (contDiffAt_id.const_smul r)
    have e : doublingHeight τ d A i t θ r = fun v => sheetFactor τ i • g (r • v) := rfl
    have cj : (n : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hn
    have e1 : iteratedFDeriv ℝ n (fun v => sheetFactor τ i • g (r • v)) v = _ := iteratedFDeriv_const_smul_apply (a := sheetFactor τ i) (cs.of_le cj)
    refine ⟨by rw [e]; exact cs.const_smul _, ?_⟩
    rw [e, e1, norm_smul, Real.norm_eq_abs, sheetFactor_abs hτ.le]
    have gb (j : ℕ) (hj : j ≤ 3) : ρ ^ j * ‖iteratedFDeriv ℝ j g (r • v)‖ ≤ K * (mass A * (d⁻¹ + |Real.log ρ|)) := by
      have e2 : iteratedFDeriv ℝ j g (r • v) = iteratedFDeriv ℝ j (StripJacobi.translated d A) ((t, θ) + r • v) := iteratedFDeriv_comp_add_left j (t, θ) (r • v)
      rw [e2]
      refine (J j hj _ mv).2.2.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (CK j hj) (by positivity)
    have key : ‖iteratedFDeriv ℝ n (fun v => g (r • v)) v‖ ≤ ρ ^ n * ‖iteratedFDeriv ℝ n g (r • v)‖ :=
      (dilate_jet_apply g v hr n).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrρ n) (norm_nonneg _))
    calc τ * _ ≤ τ * (K * (mass A * (d⁻¹ + |Real.log ρ|))) := mul_le_mul_of_nonneg_left (key.trans (gb n hn)) hτ.le
      _ ≤ τ * (K * ((1 + mass A) * (d⁻¹ + |Real.log ρ|))) := by gcongr; linarith
      _ = _ := by simp only [heightBound]; ring
  refine ⟨⟨fun v hv => (pt v hv 0 (by norm_num)).1.contDiffWithinAt, fun n hn v hv => (pt v hv n hn).2⟩, fun v hv => ?_⟩
  rw [doublingSheets_factor]
  exact congrArg _ (J 0 (by norm_num) _ (hD v hv)).1.symm

/-- **prop:operator on the outer sheets of the doubling.** On every patch of size `r ≤ ρ`, at chord distance at least `ρ` from the centres and below the height
`artanh c + 10 log(1/d) + 3`, the sheet is an immersion, and its operator at the scale `λ(t) r`, and its conormals, differ from those of the critical catenoid by
`C κ/r`, `κ = τ (1 + m) (d⁻¹ + |log ρ|)`, as soon as `κ ≤ ε₀ r`. -/
theorem doubling_sheet_operator : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J,
    (∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) → ∀ (α τ ρ r t θ M : ℝ) (i : Fin 2) (D : Set (ℝ × ℝ)) (u : Fin 6 → ℝ × ℝ → ℝ),
      IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → 0 ≤ α → α ≤ 1 → 0 < τ → 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ → heightBound τ d ρ A ≤ ε₀ * r → 0 ≤ M →
      Real.artanh (realizationCriticalParameter d) ≤ t → (∀ v ∈ D, (t + r * v.1, θ + r * v.2) ∈ chordRegion A ρ) → (∀ m, HB D (hd α) M (u m)) →
      let c := realizationCriticalParameter d
      let Y := fun v : ℝ × ℝ => annulusPosition c (t + r * v.1) (θ + r * v.2)
      let Y' := fun v : ℝ × ℝ => outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) (t + r * v.1, θ + r * v.2))
      let w := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)
      let w' := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y' v)
      let R := annulusRadius c t * r
      (∀ k, IsJet D (jetOf Y' k)) ∧ IsJet D w' ∧ (∀ p ∈ D, 0 < gdet (entries (jetOf Y') w' p)) ∧ (∀ p ∈ D, 0 < w' 0 p) ∧
      (HB D (hd α) (C * (heightBound τ d ρ A / r) * M) fun p =>
        R ^ 2 * conjJacobi (entries (jetOf Y) w p) (fun m => u m p) - R ^ 2 * conjJacobi (entries (jetOf Y') w' p) fun m => u m p) ∧
      (IsJet D u → ∀ v₀ : ℝ, HB1 {s | (v₀, s) ∈ D} α (C * (heightBound τ d ρ A / r) * M) fun s =>
        R * conormal (entries (jetOf Y) w (v₀, s)) (fun m => u m (v₀, s)) - R * conormal (entries (jetOf Y') w' (v₀, s)) fun m => u m (v₀, s)) := by
  obtain ⟨ε, C, hε, hC, main⟩ := annulus_sheet_operator
  obtain ⟨K, hK, bound⟩ := doubling_height_bound (I := I) (J := J)
  refine ⟨ε / K, C * K, by positivity, by positivity, ?_⟩
  filter_upwards [bound, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d hb hd hd1
  change 0 < d at hd
  intro A hA α τ ρ r t θ M i D u hD hDc hDb hα hα1 hτ hρ hρ1 hr hrρ hκ hM ht hreg hu c Y Y' w w' R
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩).2
  have hc : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  obtain ⟨b1, b2⟩ := hb A hA τ ρ r t θ i D hτ hρ hρ1 hr hrρ hreg
  have m0 := mass_nonneg A
  have κ0 : 0 < heightBound τ d ρ A := by unfold heightBound; positivity
  have hκ' : K * heightBound τ d ρ A ≤ ε * r := by
    have := mul_le_mul_of_nonneg_left hκ hK.le
    rwa [show K * (ε / K * r) = ε * r by field_simp] at this
  let h := doublingHeight τ d A i t θ r
  let Z := fun v => endpoint (patchPhase c t θ r v, h v)
  let wZ := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Z v)
  have eq (v) (hv : v ∈ D) : Y' v = Z v := by
    have e := outerSheet_lift (c := c) (doublingSheets τ d A i) (fun _ => h v) (x := (t + r * v.1, θ + r * v.2)) (hreg v hv).1 (b2 v hv)
    exact e
  have ev (p) (hp : p ∈ D) : Y' =ᶠ[𝓝 p] Z := Filter.eventuallyEq_of_mem (hD.mem_nhds hp) eq
  have jet {n : ℕ} {f g : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ × ℝ} (e : f =ᶠ[𝓝 p] g) (k : Fin n) (j : Fin 6) : jetOf f k j p = jetOf g k j p := by
    fin_cases j <;> simp [jetOf, e.eq_of_nhds, e.fderiv_eq, e.fderiv.fderiv_eq]
  have jw (p) (hp : p ∈ D) (j) : w' j p = wZ j p := jet ((ev p hp).fun_comp fun X => scalarEmb (articleAuxiliaryRadialOmegaAmbient X)) 0 j
  have je (p) (hp : p ∈ D) : entries (jetOf Y') w' p = entries (jetOf Z) wZ p := by
    funext a
    rcases a with ⟨k, j⟩ | j
    · exact jet (ev p hp) k j.succ
    · exact jw p hp j
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := main α c t θ r (K * heightBound τ d ρ A) M h D u hD hDc hDb hc hc1 ht (fun v hv => (hreg v hv).1) hα hα1 hr (hrρ.trans hρ1)
    (by positivity) hκ' hM b1 hu
  have le : C * (K * heightBound τ d ρ A / r) * M = C * K * (heightBound τ d ρ A / r) * M := by ring
  rw [le] at a5 a6
  refine ⟨fun k => (a1 k).congr fun p hp j => jet (ev p hp) k j, a2.congr fun p hp j => jw p hp j, fun p hp => by rw [je p hp]; exact a3 p hp,
    fun p hp => by rw [jw p hp]; exact a4 p hp, a5.congr fun p hp => ?_, fun hj v₀ => HB1.congr_on (a6 hj v₀) fun s hs => ?_⟩
  · rw [je p hp]; rfl
  · rw [je _ hs]; rfl


end Steklov.Realization.Analytic.Jets
