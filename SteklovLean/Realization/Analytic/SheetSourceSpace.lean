module

public import SteklovLean.Realization.Analytic.BoundNorm
public import SteklovLean.Realization.Analytic.MixedNormalizedSource

@[expose] public section

/-! The space of normalized sources on a sheet with holes: functions on the closed sheet outside the open disks `|·| < Sh j` with the weighted
`C^{0,α}` norm of `IsMixNormalizedSource` (weight `e^{δt}`, local scale `ρ`). It is complete. -/
noncomputable section
open scoped NNReal
open Filter Topology
namespace Steklov.Realization.Analytic

variable {ι : Type*} {a : ℝ}

/-- The closed sheet outside the open holes. -/
def sheetClosedDomain (τ c Sh : ι → ℝ) : Set (FilledCylinder a) := {p | ∀ j, Sh j ≤ centreDist (τ j) (c j) p}

section bounds
variable {α : ℝ≥0} {δ : ℝ} {τ c Sh : ι → ℝ} {c0 : ℝ} {ρ q q' : FilledCylinder a → ℝ} {M M' : ℝ}

theorem IsMixNormalizedSource.mono (h : IsMixNormalizedSource α δ τ c Sh c0 M ρ q) (hρ : ∀ p ∈ sheetClosedDomain τ c Sh, 0 ≤ ρ p) (hM : M ≤ M') :
    IsMixNormalizedSource α δ τ c Sh c0 M' ρ q :=
  ⟨fun p hp => (h.size p hp).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le), fun p p' hp hp' hd => (h.holder p p' hp hp' hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)
      (Real.rpow_nonneg (div_nonneg dist_nonneg (hρ p hp)) _))⟩

theorem IsMixNormalizedSource.add (h : IsMixNormalizedSource α δ τ c Sh c0 M ρ q) (h' : IsMixNormalizedSource α δ τ c Sh c0 M' ρ q') :
    IsMixNormalizedSource α δ τ c Sh c0 (M + M') ρ (q + q') := by
  refine ⟨fun p hp => ?_, fun p p' hp hp' hd => ?_⟩
  · rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.size p hp) (h'.size p hp))
  · have e : (q + q') p - (q + q') p' = (q p - q p') + (q' p - q' p') := by simp only [Pi.add_apply]; ring
    rw [e, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.holder p p' hp hp' hd) (h'.holder p p' hp hp' hd))

theorem IsMixNormalizedSource.smul (h : IsMixNormalizedSource α δ τ c Sh c0 M ρ q) (k : ℝ) :
    IsMixNormalizedSource α δ τ c Sh c0 (|k| * M) ρ (k • q) := by
  refine ⟨fun p hp => ?_, fun p p' hp hp' hd => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.size p hp) (abs_nonneg k)
  · rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc, mul_assoc, ← mul_assoc M]
    exact mul_le_mul_of_nonneg_left (h.holder p p' hp hp' hd) (abs_nonneg k)

/-- The bounds pass to pointwise limits. -/
theorem IsMixNormalizedSource.of_tendsto {u : ℕ → FilledCylinder a → ℝ} (h : ∀ᶠ n in atTop, IsMixNormalizedSource α δ τ c Sh c0 M ρ (u n))
    (hq : ∀ p, Tendsto (fun n => u n p) atTop (𝓝 (q p))) : IsMixNormalizedSource α δ τ c Sh c0 M ρ q :=
  ⟨fun p hp => le_of_tendsto (hq p).abs (h.mono fun _ hn => hn.size p hp),
    fun p p' hp hp' hd => le_of_tendsto ((hq p).sub (hq p')).abs (h.mono fun _ hn => hn.holder p p' hp hp' hd)⟩
end bounds

/-- The data of the source norm. -/
structure SheetSourceData (ι : Type*) (a : ℝ) where
  α : ℝ≥0
  δ : ℝ
  τ : ι → ℝ
  c : ι → ℝ
  Sh : ι → ℝ
  c0 : ℝ
  ρ : FilledCylinder a → ℝ
  ρ_nonneg : ∀ p ∈ sheetClosedDomain τ c Sh, 0 ≤ ρ p

namespace SheetSourceData
variable (D : SheetSourceData ι a)

/-- `‖q‖ ≤ M`. -/
def Bound (M : ℝ) (q : FilledCylinder a → ℝ) : Prop := IsMixNormalizedSource D.α D.δ D.τ D.c D.Sh D.c0 M D.ρ q

/-- Sources of finite norm on the closed sheet outside the holes; they are extended by zero into the holes. -/
def submodule : Submodule ℝ (FilledCylinder a → ℝ) where
  carrier := {q | (∀ p, p ∉ sheetClosedDomain D.τ D.c D.Sh → q p = 0) ∧ ∃ M, 0 ≤ M ∧ D.Bound M q}
  zero_mem' := ⟨fun _ _ => rfl, 0, le_rfl, by
    refine ⟨fun p _ => ?_, fun p p' _ _ _ => ?_⟩ <;> simp⟩
  add_mem' := by
    rintro q q' ⟨h1, M, hM, h⟩ ⟨h1', M', hM', h'⟩
    exact ⟨fun p hp => by rw [Pi.add_apply, h1 p hp, h1' p hp, add_zero], M + M', add_nonneg hM hM', h.add h'⟩
  smul_mem' := by
    rintro k q ⟨h1, M, hM, h⟩
    exact ⟨fun p hp => by rw [Pi.smul_apply, h1 p hp, smul_zero], |k| * M, mul_nonneg (abs_nonneg k) hM, h.smul k⟩

/-- **The source space of a sheet with holes.** -/
def Space : Type := D.submodule
instance : AddCommGroup D.Space := inferInstanceAs (AddCommGroup D.submodule)
instance : Module ℝ D.Space := inferInstanceAs (Module ℝ D.submodule)

/-- The source as a function. -/
def toFun : D.Space →ₗ[ℝ] (FilledCylinder a → ℝ) := D.submodule.subtype

theorem toFun_injective : Function.Injective D.toFun := Subtype.val_injective
theorem toFun_off (q : D.Space) {p : FilledCylinder a} (hp : p ∉ sheetClosedDomain D.τ D.c D.Sh) : D.toFun q p = 0 := q.2.1 p hp

/-- A function with a finite bound defines a source. -/
def ofFun (q : FilledCylinder a → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : D.Bound M q) : D.Space :=
  ⟨(sheetClosedDomain D.τ D.c D.Sh).indicator q, fun _ hp => Set.indicator_of_notMem hp q, M, hM,
    ⟨fun p hp => by rw [Set.indicator_of_mem (show p ∈ sheetClosedDomain D.τ D.c D.Sh from hp)]; exact h.size p hp,
      fun p p' hp hp' hd => by
        rw [Set.indicator_of_mem (show p ∈ sheetClosedDomain D.τ D.c D.Sh from hp),
          Set.indicator_of_mem (show p' ∈ sheetClosedDomain D.τ D.c D.Sh from hp')]
        exact h.holder p p' hp hp' hd⟩⟩

theorem ofFun_apply (q : FilledCylinder a → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : D.Bound M q) {p : FilledCylinder a}
    (hp : p ∈ sheetClosedDomain D.τ D.c D.Sh) : D.toFun (D.ofFun q hM h) p = q p := Set.indicator_of_mem hp q

theorem isNormBound : IsNormBound (fun (q : D.Space) M => D.Bound M (D.toFun q)) where
  finite q := q.2.2
  mono h hM := IsMixNormalizedSource.mono h D.ρ_nonneg hM
  add h h' := by rw [map_add]; exact IsMixNormalizedSource.add h h'
  smul k _ _ h := by rw [map_smul]; exact IsMixNormalizedSource.smul h k
  separating {q} h := by
    refine D.toFun_injective (funext fun p => ?_)
    rw [map_zero, Pi.zero_apply]
    by_cases hp : p ∈ sheetClosedDomain D.τ D.c D.Sh
    · have hE := Real.exp_pos (-D.δ * p.1.val)
      refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
      have := (h (ε / Real.exp (-D.δ * p.1.val)) (by positivity)).size p hp
      rwa [div_mul_cancel₀ _ hE.ne', ← zero_add ε] at this
    · exact D.toFun_off q hp

instance : Norm D.Space := ⟨boundNorm fun (q : D.Space) M => D.Bound M (D.toFun q)⟩
instance : NormedAddCommGroup D.Space := NormedAddCommGroup.ofCore (𝕜 := ℝ) (D.isNormBound.core fun _ => rfl)
instance : NormedSpace ℝ D.Space := NormedSpace.ofCore (D.isNormBound.core fun _ => rfl)

theorem norm_le {q : D.Space} {M : ℝ} (hM : 0 ≤ M) (h : D.Bound M (D.toFun q)) : ‖q‖ ≤ M :=
  IsNormBound.norm_le (B := fun (q : D.Space) M => D.Bound M (D.toFun q)) hM h
theorem bound_of_lt {q : D.Space} {M : ℝ} (h : ‖q‖ < M) : D.Bound M (D.toFun q) := D.isNormBound.bound_of_lt h

/-- The norm is attained. -/
theorem bound_norm (q : D.Space) : D.Bound ‖q‖ (D.toFun q) := by
  have key {x y : ℝ} (hy : 0 ≤ y) (h : ∀ ε : ℝ, 0 < ε → x ≤ (‖q‖ + ε) * y) : x ≤ ‖q‖ * y := by
    refine le_of_forall_pos_le_add fun ε hε => (h (ε / (y + 1)) (by positivity)).trans ?_
    have : ε / (y + 1) * y ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hb (ε : ℝ) (hε : 0 < ε) := D.bound_of_lt (lt_add_of_pos_right ‖q‖ hε)
  refine ⟨fun p hp => key (Real.exp_pos _).le fun ε hε => (hb ε hε).size p hp, fun p p' hp hp' hd => ?_⟩
  rw [mul_assoc]
  refine key (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (div_nonneg dist_nonneg (D.ρ_nonneg p hp)) _)) fun ε hε => ?_
  rw [← mul_assoc]
  exact (hb ε hε).holder p p' hp hp' hd

theorem norm_ofFun_le (q : FilledCylinder a → ℝ) {M : ℝ} (hM : 0 ≤ M) (h : D.Bound M q) : ‖D.ofFun q hM h‖ ≤ M := by
  refine D.norm_le hM ⟨fun p hp => ?_, fun p p' hp hp' hd => ?_⟩
  · rw [D.ofFun_apply q hM h hp]
    exact h.size p hp
  · rw [D.ofFun_apply q hM h hp, D.ofFun_apply q hM h hp']
    exact h.holder p p' hp hp' hd

/-- **The source space is complete.** -/
instance : CompleteSpace D.Space := by
  refine complete_of_bounds (B := fun (q : D.Space) M => D.Bound M (D.toFun q)) D.bound_of_lt D.norm_le fun u hu => ?_
  have hc (p) : CauchySeq fun n => D.toFun (u n) p := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    by_cases hp : p ∈ sheetClosedDomain D.τ D.c D.Sh
    · have hE := Real.exp_pos (-D.δ * p.1.val)
      obtain ⟨N, hN⟩ := hu (ε / 2 / Real.exp (-D.δ * p.1.val)) (by positivity)
      refine ⟨N, fun n hn m hm => ?_⟩
      have := (hN n hn m hm).size p hp
      rw [div_mul_cancel₀ _ hE.ne', map_sub, Pi.sub_apply] at this
      rw [Real.dist_eq]
      linarith
    · exact ⟨0, fun n _ m _ => by rw [D.toFun_off _ hp, D.toFun_off _ hp, dist_self]; exact hε⟩
  choose v hv using fun p => cauchySeq_tendsto_of_complete (hc p)
  have hlim (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ n ≥ N, D.Bound ε (D.toFun (u n) - v) := by
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn => IsMixNormalizedSource.of_tendsto (u := fun m => D.toFun (u n) - D.toFun (u m)) ?_ fun p => ?_⟩
    · filter_upwards [eventually_ge_atTop N] with m hm
      rw [← map_sub]
      exact hN n hn m hm
    · exact tendsto_const_nhds.sub (hv p)
  have hoff (p) (hp : p ∉ sheetClosedDomain D.τ D.c D.Sh) : v p = 0 :=
    tendsto_nhds_unique (hv p) (tendsto_const_nhds.congr fun n => (D.toFun_off (u n) hp).symm)
  obtain ⟨N, hN⟩ := hlim 1 one_pos
  have hmem : v ∈ D.submodule := by
    have h1 : D.toFun (u N) - v ∈ D.submodule :=
      ⟨fun p hp => by rw [Pi.sub_apply, D.toFun_off _ hp, hoff p hp, sub_zero], 1, zero_le_one, hN N le_rfl⟩
    have h2 := D.submodule.sub_mem (u N).2 h1
    have e : (u N).1 - (D.toFun (u N) - v) = v := sub_sub_cancel _ _
    rwa [e] at h2
  exact ⟨⟨v, hmem⟩, fun ε hε => hlim ε hε⟩

end SheetSourceData


end Steklov.Realization.Analytic
