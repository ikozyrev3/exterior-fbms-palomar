module

public import SteklovLean.Realization.Analytic.DoublingSheetOperator
public import SteklovLean.Realization.Finite.DoublingEndPatch
public import SteklovLean.Realization.Nonlinear.HeightOrderFour
public import SteklovLean.Realization.Nonlinear.SheetOrderFour

@[expose] public section

/-! **The heights of the sheets through order four**, for lem:nonlinear: `normal_displacement`, `doubling_height_bound`, `end_height_bound` and `wall_height_bound`, stated there through order three. The bounds for the fields (`region_jets`, `end_field_jets`, `wallField_jets`) hold through every order, and the proofs are the same. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.FieldChord SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
set_option backward.isDefEq.respectTransparency false

theorem normal_displacement_four {B : ℝ} (hB : 1 ≤ B) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℝ × ℝ → ExteriorAmbient) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) (κ : ℝ), IsOpen D → 0 < κ →
    (∀ v ∈ D, ‖N v‖ = 1 ∧ ContDiffAt ℝ 4 N v ∧ ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j N v‖ ≤ B) → C4Bound D κ h → C4Bound D (C * κ) fun v => h v • N v := by
  let P : ExteriorAmbient × ℝ → ExteriorAmbient := fun z => z.2 • z.1
  have sP : ContDiff ℝ ∞ P := contDiff_snd.smul contDiff_fst
  obtain ⟨η, C, hη, hC, main⟩ := vanishing_comp_at_four (X := ℝ × ℝ) isOpen_univ sP.contDiffOn (fun q => by simp [P]) (isCompact_closedBall (0 : ExteriorAmbient) 1)
    (fun _ _ => mem_univ _) hB
  refine ⟨C + 1, by positivity, fun N h D κ hD hκ hN hh => ?_⟩
  have h' : C4Bound D η fun v => (η / κ) • h v := (hh.smul hD (by positivity)).mono (le_of_eq (by field_simp))
  have k (v) (hv : v ∈ D) := main N (fun v => (η / κ) • h v) v η hη le_rfl (mem_closedBall_zero_iff.mpr (hN v hv).1.le) (hN v hv).2.1
    (h'.smooth.contDiffAt (hD.mem_nhds hv)) (hN v hv).2.2 fun j hj => h'.bound j hj v hv
  have c : C4Bound D (C * η) fun v => P (N v, (η / κ) • h v) := ⟨fun v hv => (k v hv).2.1.contDiffWithinAt, fun j hj v hv => (k v hv).2.2 j hj⟩
  refine ((c.smul hD (by positivity : 0 ≤ κ / η)).congr hD fun v _ => ?_).mono ?_
  · simp only [P, smul_eq_mul, smul_smul]
    congr 1
    field_simp
  · have : κ / η * (C * η) = C * κ := by field_simp
    rw [this]; linarith

section Doubling
variable {I J : Type} [Fintype I] [Fintype J]

theorem doubling_height_bound_four : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J,
    (∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) → ∀ (τ ρ r t θ : ℝ) (i : Fin 2) (D : Set (ℝ × ℝ)), 0 < τ → 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ →
      (∀ v ∈ D, (t + r * v.1, θ + r * v.2) ∈ chordRegion A ρ) →
      C4Bound D (C * heightBound τ d ρ A) (doublingHeight τ d A i t θ r) ∧
      ∀ v ∈ D, doublingSheets τ d A i (cylinderPoint (Real.artanh (realizationCriticalParameter d)) (t + r * v.1, θ + r * v.2)) = doublingHeight τ d A i t θ r v := by
  choose C hC jets using region_jets (I := I) (J := J)
  let K := ∑ n ∈ Finset.range 5, C n
  have K0 : 0 < K := Finset.sum_pos (fun n _ => hC n) ⟨0, by simp⟩
  have CK (n : ℕ) (hn : n ≤ 4) : C n ≤ K := Finset.single_le_sum (f := C) (fun n _ => (hC n).le) (Finset.mem_range.mpr (by omega))
  refine ⟨K, K0, ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.range 5)).mpr fun n _ => jets n, self_mem_nhdsWithin] with d hj hd
  change 0 < d at hd
  intro A hA τ ρ r t θ i D hτ hρ hρ1 hr hrρ hD
  have J (n : ℕ) (hn : n ≤ 4) := hj n (Finset.mem_range.mpr (by omega)) A hA ρ hρ hρ1
  have m0 := mass_nonneg A
  have L0 : 0 ≤ d⁻¹ + |Real.log ρ| := by positivity
  have pt (v) (hv : v ∈ D) (n : ℕ) (hn : n ≤ 4) : ContDiffAt ℝ 4 (doublingHeight τ d A i t θ r) v ∧ ‖iteratedFDeriv ℝ n (doublingHeight τ d A i t θ r) v‖ ≤ K * heightBound τ d ρ A := by
    let g : ℝ × ℝ → ℝ := fun y => StripJacobi.translated d A ((t, θ) + y)
    have mv : (t, θ) + r • v ∈ chordRegion A ρ := hD v hv
    have cg : ContDiffAt ℝ 4 g (r • v) :=
      ContDiffAt.comp (r • v) (g := StripJacobi.translated d A) (f := fun y => (t, θ) + y) ((J 0 (by norm_num) _ mv).2.1.of_le (by simp)) (contDiffAt_const.add contDiffAt_id)
    have cs : ContDiffAt ℝ 4 (fun v => g (r • v)) v := ContDiffAt.comp v (g := g) (f := fun v => r • v) cg (contDiffAt_id.const_smul r)
    have e : doublingHeight τ d A i t θ r = fun v => sheetFactor τ i • g (r • v) := rfl
    have cj : (n : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hn
    have e1 : iteratedFDeriv ℝ n (fun v => sheetFactor τ i • g (r • v)) v = _ := iteratedFDeriv_const_smul_apply (a := sheetFactor τ i) (cs.of_le cj)
    refine ⟨by rw [e]; exact cs.const_smul _, ?_⟩
    rw [e, e1, norm_smul, Real.norm_eq_abs, sheetFactor_abs hτ.le]
    have gb (j : ℕ) (hj : j ≤ 4) : ρ ^ j * ‖iteratedFDeriv ℝ j g (r • v)‖ ≤ K * (mass A * (d⁻¹ + |Real.log ρ|)) := by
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

end Doubling

theorem end_height_bound_four {I J : Type} [Fintype I] [Fintype J] {L : ℝ} (hL : 0 < L) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) I J,
    mass A ≤ L → (∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) → (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d + 1) →
    ∀ (τ t θ : ℝ) (i : Fin 2) (D : Set (ℝ × ℝ)), 0 < τ → 0 ≤ t → D ⊆ ball 0 1 → (∀ v ∈ D, realizationCriticalHeight d + 3 / 2 ≤ t + v.1) →
      C4Bound D (K * (τ / d) * (1 + t)) fun v => sheetFactor τ i * StripJacobi.translated d A (t + v.1, θ + v.2) := by
  choose M hM jets using fun n => end_field_jets (U := I) (V := J) n hL
  let K := ∑ n ∈ Finset.range 5, M n
  have K0 : 0 < K := Finset.sum_pos (fun n _ => hM n) ⟨0, by simp⟩
  have CK (n : ℕ) (hn : n ≤ 4) : M n ≤ K := Finset.single_le_sum (f := M) (fun n _ => (hM n).le) (Finset.mem_range.mpr (by omega))
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.range 5)).mpr fun n _ => jets n, self_mem_nhdsWithin] with d hj hd
  change 0 < d at hd
  intro A hm hp top τ t θ i D hτ ht hDb hreg
  have pt (v) (hv : v ∈ D) (n : ℕ) (hn : n ≤ 4) := hj n (Finset.mem_range.mpr (by omega)) A hp hm top ((t, θ) + v) (hreg v hv)
  have cs (v) (hv : v ∈ D) : ContDiffAt ℝ 4 (fun y => StripJacobi.translated d A ((t, θ) + y)) v :=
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

theorem wall_height_bound_four : ∃ K : ℝ, 0 < K ∧ ∀ {J : Type} [Fintype J] (b : ℝ) (v w : J → ℝ) (ρ r t θ S : ℝ) (D : Set (ℝ × ℝ)), 0 < ρ → ρ ≤ 1 → 0 < r → r ≤ ρ →
    (∀ x ∈ D, (t + r * x.1, θ + r * x.2) ∈ wallRegion v ρ ∧ t + r * x.1 ≤ S) →
    C4Bound D (K * (|b| * (1 + S) + ∑ j, |w j|) * (1 + |Real.log ρ|)) fun x => wallField b v w (t + r * x.1, θ + r * x.2) := by
  choose M hM jets using wallField_jets
  let K := ∑ n ∈ Finset.range 5, M n
  have K0 : 0 < K := Finset.sum_pos (fun n _ => hM n) ⟨0, by simp⟩
  have CK (n : ℕ) (hn : n ≤ 4) : M n ≤ K := Finset.single_le_sum (f := M) (fun n _ => (hM n).le) (Finset.mem_range.mpr (by omega))
  refine ⟨3 * K, by positivity, ?_⟩
  intro J _ b v w ρ r t θ S D hρ hρ1 hr hrρ hreg
  let f := wallField b v w
  let g : ℝ × ℝ → ℝ := fun y => f ((t, θ) + y)
  have cg (x) (hx : x ∈ D) : ContDiffAt ℝ 4 g (r • x) :=
    ContDiffAt.comp (r • x) (g := f) (f := fun y => (t, θ) + y) ((jets 0 b v w hρ hρ1 _ (hreg x hx).1).1.of_le (by simp)) (contDiffAt_const.add contDiffAt_id)
  refine ⟨fun x hx => (ContDiffAt.comp x (g := g) (f := fun v => r • v) (cg x hx) (contDiffAt_id.const_smul r)).contDiffWithinAt, fun n hn x hx => ?_⟩
  obtain ⟨hw, hS⟩ := hreg x hx
  have j := (jets n b v w hρ hρ1 _ hw).2
  have e2 : iteratedFDeriv ℝ n g (r • x) = iteratedFDeriv ℝ n f ((t, θ) + r • x) := iteratedFDeriv_comp_add_left n (t, θ) (r • x)
  have s0 : 0 ≤ ∑ j, |w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have t0 : 0 ≤ t + r * x.1 := wall_pos.trans hw.1
  have m : |b| * (1 + (t + r * x.1)) + ∑ j, |w j| ≤ |b| * (1 + S) + ∑ j, |w j| := by gcongr
  have m0 : 0 ≤ |b| * (1 + (t + r * x.1)) + ∑ j, |w j| := by positivity
  have hs : ρ ^ n * sharp ρ n = 3 + |Real.log ρ| := by unfold sharp; field_simp
  have s1 : 0 ≤ sharp ρ n := by unfold sharp; positivity
  change ‖iteratedFDeriv ℝ n (fun x => g (r • x)) x‖ ≤ _
  calc _ ≤ r ^ n * ‖iteratedFDeriv ℝ n g (r • x)‖ := dilate_jet_apply g x hr n
    _ ≤ ρ ^ n * (M n * (|b| * (1 + (t + r * x.1)) + ∑ j, |w j|) * sharp ρ n) := by
      rw [e2]; exact mul_le_mul (pow_le_pow_left₀ hr.le hrρ n) j (norm_nonneg _) (by positivity)
    _ = M n * (|b| * (1 + (t + r * x.1)) + ∑ j, |w j|) * (3 + |Real.log ρ|) := by rw [← hs]; ring
    _ ≤ K * (|b| * (1 + S) + ∑ j, |w j|) * (3 * (1 + |Real.log ρ|)) := by
      refine mul_le_mul (mul_le_mul (CK n hn) m m0 K0.le) (by linarith [abs_nonneg (Real.log ρ)]) (by positivity) (mul_nonneg K0.le (m0.trans m))
    _ = _ := by ring


end Steklov.Realization.Nonlinear
