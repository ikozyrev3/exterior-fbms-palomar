module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Order.KonigLemma
public import SteklovLean.Realization.Analytic.BridgeJets

@[expose] public section

/-! **Jets of a family of charts at the parameter zero**, for lem:nonlinear: the jet of `X + s Y + s² Z(s, ·)` moves at `s = 0` with the velocity `jetOf Y`; the jet of a product of a scalar
function and a map is `prodJet`. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets SteklovLean.Realization.Finite Filter Set
open scoped Topology ContDiff
set_option autoImplicit false

/-- Jets on an open set are determined by the function. -/
theorem IsJet.unique {D : Set (ℝ × ℝ)} (hD : IsOpen D) {u v : Fin 6 → ℝ × ℝ → ℝ} (hu : IsJet D u) (hv : IsJet D v) (h : ∀ p ∈ D, u 0 p = v 0 p) : ∀ m, ∀ p ∈ D, u m p = v m p := by
  have n1 {p : ℝ × ℝ} (hp : p ∈ D) : {t : ℝ | (t, p.2) ∈ D} ∈ 𝓝 p.1 := (hD.preimage (by fun_prop : Continuous fun t : ℝ => (t, p.2))).mem_nhds hp
  have n2 {p : ℝ × ℝ} (hp : p ∈ D) : {t : ℝ | (p.1, t) ∈ D} ∈ 𝓝 p.2 := (hD.preimage (by fun_prop : Continuous fun t : ℝ => (p.1, t))).mem_nhds hp
  have k1 {f g f' g' : ℝ × ℝ → ℝ} (hf : ∀ p ∈ D, HasDerivWithinAt (fun t => f (t, p.2)) (f' p) {t | (t, p.2) ∈ D} p.1)
      (hg : ∀ p ∈ D, HasDerivWithinAt (fun t => g (t, p.2)) (g' p) {t | (t, p.2) ∈ D} p.1) (e : ∀ p ∈ D, f p = g p) (p) (hp : p ∈ D) : f' p = g' p :=
    ((hf p hp).hasDerivAt (n1 hp)).unique (((hg p hp).hasDerivAt (n1 hp)).congr_of_eventuallyEq (Filter.mem_of_superset (n1 hp) fun t ht => e _ ht))
  have k2 {f g f' g' : ℝ × ℝ → ℝ} (hf : ∀ p ∈ D, HasDerivWithinAt (fun t => f (p.1, t)) (f' p) {t | (p.1, t) ∈ D} p.2)
      (hg : ∀ p ∈ D, HasDerivWithinAt (fun t => g (p.1, t)) (g' p) {t | (p.1, t) ∈ D} p.2) (e : ∀ p ∈ D, f p = g p) (p) (hp : p ∈ D) : f' p = g' p :=
    ((hf p hp).hasDerivAt (n2 hp)).unique (((hg p hp).hasDerivAt (n2 hp)).congr_of_eventuallyEq (Filter.mem_of_superset (n2 hp) fun t ht => e _ ht))
  have e1 := k1 hu.d1 hv.d1 h
  have e2 := k2 hu.d2 hv.d2 h
  intro m
  fin_cases m
  exacts [h, e1, e2, k1 hu.d11 hv.d11 e1, k2 hu.d12 hv.d12 e1, k2 hu.d22 hv.d22 e2]

/-- The jet of `A + s B + t C`. -/
theorem jetOf_combination {A B C : ℝ × ℝ → ExteriorAmbient} {p : ℝ × ℝ} (hA : ContDiffAt ℝ 2 A p) (hB : ContDiffAt ℝ 2 B p) (hC : ContDiffAt ℝ 2 C p) (s t : ℝ) (k : Fin 3) (m : Fin 6) :
    jetOf (fun q => A q + s • B q + t • C q) k m p = jetOf A k m p + s * jetOf B k m p + t * jetOf C k m p := by
  have d {f : ℝ × ℝ → ExteriorAmbient} (hf : ContDiffAt ℝ 2 f p) : ∀ᶠ q in 𝓝 p, HasFDerivAt f (fderiv ℝ f q) q :=
    (hf.eventually (by simp)).mono fun q hq => (hq.differentiableAt (by norm_num)).hasFDerivAt
  have dd {f : ℝ × ℝ → ExteriorAmbient} (hf : ContDiffAt ℝ 2 f p) : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have e : fderiv ℝ (fun q => A q + s • B q + t • C q) =ᶠ[𝓝 p] fun q => fderiv ℝ A q + s • fderiv ℝ B q + t • fderiv ℝ C q := by
    filter_upwards [d hA, d hB, d hC] with q h1 h2 h3 using ((h1.add (h2.const_smul s)).add (h3.const_smul t)).fderiv
  have e' : fderiv ℝ (fderiv ℝ fun q => A q + s • B q + t • C q) p = fderiv ℝ (fderiv ℝ A) p + s • fderiv ℝ (fderiv ℝ B) p + t • fderiv ℝ (fderiv ℝ C) p := by
    rw [e.fderiv_eq]
    exact (((dd hA).add ((dd hB).const_smul s)).add ((dd hC).const_smul t)).fderiv
  fin_cases m <;> simp [jetOf, e.self_of_nhds, e']

/-- The jet of the slices of a `C²` family is continuous in the parameter. -/
theorem jetOf_slice_continuousAt {Z : ℝ × (ℝ × ℝ) → ExteriorAmbient} {p : ℝ × ℝ} (hZ : ContDiffAt ℝ 2 Z (0, p)) (k : Fin 3) (m : Fin 6) :
    ContinuousAt (fun s => jetOf (fun q => Z (s, q)) k m p) 0 := by
  let J := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have ln : ContinuousAt (fun s : ℝ => (s, p)) 0 := by fun_prop
  have near : ∀ᶠ y in 𝓝 ((0 : ℝ), p), HasFDerivAt Z (fderiv ℝ Z y) y ∧ HasFDerivAt (fderiv ℝ Z) (fderiv ℝ (fderiv ℝ Z) y) y :=
    (hZ.eventually (by simp)).mono fun y hy => ⟨(hy.differentiableAt (by norm_num)).hasFDerivAt, ((hy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt⟩
  have sl {y : ℝ × (ℝ × ℝ)} (hy : HasFDerivAt Z (fderiv ℝ Z y) y) : fderiv ℝ (fun q => Z (y.1, q)) y.2 = (fderiv ℝ Z y).comp J :=
    (hy.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)).fderiv
  have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ (fun q => Z (s, q)) p = (fderiv ℝ Z (s, p)).comp J := (ln.eventually near).mono fun s hs => sl (y := (s, p)) hs.1
  have e2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v w, fderiv ℝ (fderiv ℝ fun q => Z (s, q)) p v w = fderiv ℝ (fderiv ℝ Z) (s, p) (0, v) (0, w) := by
    filter_upwards [ln.eventually near, ln.eventually near.eventually_nhds] with s hs hs' v w
    have q1 : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun q => Z (s, q)) q = (fderiv ℝ Z (s, q)).comp J :=
      ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ => (s, q)) p).eventually hs').mono fun q hq => sl (y := (s, q)) hq.1
    have q2 : HasFDerivAt (fun q => fderiv ℝ Z (s, q)) ((fderiv ℝ (fderiv ℝ Z) (s, p)).comp J) p := hs.2.comp p (hasFDerivAt_prodMk_right s p)
    rw [Filter.EventuallyEq.fderiv_eq q1, (q2.clm_comp (hasFDerivAt_const J p)).fderiv]
    simp [J]
  have c0 : ContinuousAt (fun s => Z (s, p)) 0 := ContinuousAt.comp (x := (0 : ℝ)) (f := fun s : ℝ => (s, p)) hZ.continuousAt ln
  have c1 : ContinuousAt (fun s => fderiv ℝ Z (s, p)) 0 :=
    ContinuousAt.comp (x := (0 : ℝ)) (f := fun s : ℝ => (s, p)) (hZ.fderiv_right (m := 1) (by norm_num)).continuousAt ln
  have c2 : ContinuousAt (fun s => fderiv ℝ (fderiv ℝ Z) (s, p)) 0 :=
    ContinuousAt.comp (x := (0 : ℝ)) (f := fun s : ℝ => (s, p)) ((hZ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt ln
  have pr (y : ExteriorAmbient) : ContinuousAt (fun z : ExteriorAmbient => z k) y := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt
  have a1 (v) : ContinuousAt (fun s => fderiv ℝ (fun q => Z (s, q)) p v k) 0 := by
    refine (ContinuousAt.comp (x := (0 : ℝ)) (pr _) (c1.clm_apply (continuousAt_const (y := ((0 : ℝ), v))))).congr ?_
    filter_upwards [e1] with s hs
    simp [hs, J]
  have a2 (v w) : ContinuousAt (fun s => fderiv ℝ (fderiv ℝ fun q => Z (s, q)) p v w k) 0 := by
    refine (ContinuousAt.comp (x := (0 : ℝ)) (pr _) ((c2.clm_apply (continuousAt_const (y := ((0 : ℝ), v)))).clm_apply (continuousAt_const (y := ((0 : ℝ), w))))).congr ?_
    filter_upwards [e2] with s hs
    simp [hs]
  fin_cases m
  exacts [ContinuousAt.comp (x := (0 : ℝ)) (pr _) c0, a1 _, a1 _, a2 _ _, a2 _ _, a2 _ _]

/-- **The velocity of the jet** of `X + s Y + s² Z(s, ·)` at `s = 0`. -/
theorem hasDerivAt_jetOf {X Y : ℝ × ℝ → ExteriorAmbient} {Z : ℝ × (ℝ × ℝ) → ExteriorAmbient} {p : ℝ × ℝ} (hX : ContDiffAt ℝ 2 X p) (hY : ContDiffAt ℝ 2 Y p) (hZ : ContDiffAt ℝ 2 Z (0, p))
    (k : Fin 3) (m : Fin 6) : HasDerivAt (fun s : ℝ => jetOf (fun q => X q + s • Y q + s ^ 2 • Z (s, q)) k m p) (jetOf Y k m p) 0 := by
  have cz : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (fun q => Z (s, q)) p :=
    ((by fun_prop : ContinuousAt (fun s : ℝ => (s, p)) 0).eventually (hZ.eventually (by simp))).mono fun s hs => hs.comp p (by fun_prop)
  have e : (fun s : ℝ => jetOf (fun q => X q + s • Y q + s ^ 2 • Z (s, q)) k m p) =ᶠ[𝓝 0]
      fun s => jetOf X k m p + s * jetOf Y k m p + s ^ 2 * jetOf (fun q => Z (s, q)) k m p := cz.mono fun s hs => jetOf_combination hX hY hs s (s ^ 2) k m
  have q : HasDerivAt (fun s : ℝ => s ^ 2 * jetOf (fun q => Z (s, q)) k m p) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have t : Tendsto (fun s : ℝ => s * jetOf (fun q => Z (s, q)) k m p) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuousAt_id (x := (0 : ℝ))).mul (jetOf_slice_continuousAt hZ k m)
      have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rw [Pi.mul_apply, id, zero_mul] at h
      exact h
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    simp only [slope_def_field, sub_zero]
    field_simp
    simp
  have l : HasDerivAt (fun s : ℝ => jetOf X k m p + s * jetOf Y k m p) (jetOf Y k m p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (jetOf Y k m p)).const_add (jetOf X k m p)
  exact ((l.add q).congr_deriv (add_zero _)).congr_of_eventuallyEq e

/-- The jet of `f N` for a scalar function `f` with the jet `w`. -/
theorem jetOf_smul {D : Set (ℝ × ℝ)} (hD : IsOpen D) {N : ℝ × ℝ → ExteriorAmbient} (hN : ContDiffOn ℝ 2 N D) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) {w : Fin 6 → ℝ × ℝ → ℝ}
    (hw : IsJet D w) (h0 : ∀ q ∈ D, w 0 q = f q) (k : Fin 3) (m : Fin 6) {p : ℝ × ℝ} (hp : p ∈ D) :
    jetOf (fun q => f q • N q) k m p = prodJet (fun j => w j p) (fun j => jetOf N k j p) m :=
  IsJet.unique hD (isJet_jetOf hD (hf.smul hN) k) (hw.mul (isJet_jetOf hD hN k)) (fun q hq => by simp [jetOf, prodJet, h0 q hq]) m p hp


end Steklov.Realization.Nonlinear
