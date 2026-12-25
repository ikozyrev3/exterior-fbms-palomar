module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import SteklovLean.Realization.Analytic.ChartDilation
public import SteklovLean.Realization.Analytic.NeckConormal

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Collar
end Steklov.Realization.Analytic.Collar

@[expose] public section

/-! **lem:continuity: comparisons of charts on patches.** The comparison of the operators of two charts passes to patch coordinates `(t, θ) + r v`, to a larger scale, and from small discs to a larger set. The constants
depend on the sizes only. -/
noncomputable section
open scoped Topology ContDiff NNReal
open Set Filter Metric Function
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite
open Collar Neck
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem IsJet.translate {D E : Set (ℝ × ℝ)} {u : Fin 6 → ℝ × ℝ → ℝ} (hu : IsJet E u) (t θ : ℝ) (h : ∀ p ∈ D, (p.1 - t, p.2 - θ) ∈ E) : IsJet D fun m p => u m (p.1 - t, p.2 - θ) := by
  have go {f : ℝ → ℝ} {f' : ℝ} {S S' : Set ℝ} {x a : ℝ} (hf : HasDerivWithinAt f f' S (x - a)) (m : ∀ y ∈ S', y - a ∈ S) : HasDerivWithinAt (fun y => f (y - a)) f' S' x := by
    have := hf.scomp x ((hasDerivWithinAt_id x S').sub_const a) m
    rwa [one_smul] at this
  exact ⟨fun p hp => go (hu.d1 _ (h p hp)) fun y hy => h (y, p.2) hy, fun p hp => go (hu.d2 _ (h p hp)) fun y hy => h (p.1, y) hy, fun p hp => go (hu.d11 _ (h p hp)) fun y hy => h (y, p.2) hy,
    fun p hp => go (hu.d12 _ (h p hp)) fun y hy => h (p.1, y) hy, fun p hp => go (hu.d21 _ (h p hp)) fun y hy => h (y, p.2) hy, fun p hp => go (hu.d22 _ (h p hp)) fun y hy => h (p.1, y) hy⟩

/-- **The comparison in translated coordinates.** -/
theorem ChartComparison.translate {α R e : ℝ} {D E : Set (ℝ × ℝ)} {Y Y' : ℝ × ℝ → ExteriorAmbient} (h : ChartComparison α R e D Y Y') (t θ : ℝ) (hE : ∀ w, w ∈ E ↔ patchPoint t θ 1 w ∈ D) :
    ChartComparison α R e E (fun w => Y (patchPoint t θ 1 w)) fun w => Y' (patchPoint t θ 1 w) := by
  have jY (Z : ℝ × ℝ → ExteriorAmbient) (k) (m) (w) : jetOf (fun w => Z (patchPoint t θ 1 w)) k m w = jetOf Z k m (patchPoint t θ 1 w) := by rw [jetOf_patch, one_pow, one_mul]
  have jW (Z : ℝ × ℝ → ExteriorAmbient) (m) (w) : scalarJet (fun w => articleAuxiliaryRadialOmegaAmbient (Z (patchPoint t θ 1 w))) m w =
      scalarJet (fun w => articleAuxiliaryRadialOmegaAmbient (Z w)) m (patchPoint t θ 1 w) := by
    have := jetOf_patch (fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Z v))) t θ 1 0 m w
    rwa [one_pow, one_mul] at this
  have en (Z : ℝ × ℝ → ExteriorAmbient) (w) : entries (jetOf fun w => Z (patchPoint t θ 1 w)) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Z (patchPoint t θ 1 w))) w =
      entries (jetOf Z) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Z w)) (patchPoint t θ 1 w) := by
    funext x
    rcases x with ⟨k, j⟩ | j
    · exact jY Z k j.succ w
    · exact jW Z j w
  have pp (w : ℝ × ℝ) : ((patchPoint t θ 1 w).1 - t, (patchPoint t θ 1 w).2 - θ) = w := by simp [patchPoint]
  have qq (p : ℝ × ℝ) : patchPoint t θ 1 (p.1 - t, p.2 - θ) = p := by simp [patchPoint]
  have ds (x y : ℝ × ℝ) : dist (patchPoint t θ 1 x) (patchPoint t θ 1 y) = dist x y := by simp [patchPoint, Prod.dist_eq, Real.dist_eq]
  have back (p) (hp : p ∈ D) : (p.1 - t, p.2 - θ) ∈ E := (hE _).mpr (by rwa [qq])
  have jet {u : Fin 6 → ℝ × ℝ → ℝ} (hu : IsJet D u) : IsJet E fun m w => u m (patchPoint t θ 1 w) := by
    have := hu.translate (D := E) (-t) (-θ) fun p hp => by
      have := (hE p).mp hp
      simpa [patchPoint, add_comm] using this
    refine this.congr fun p _ j => ?_
    simp [patchPoint, add_comm]
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨fun k => (jet (a1 k)).congr fun p _ j => jY Y' k j p, (jet a2).congr fun p _ j => jW Y' j p, fun p hp => by rw [en]; exact a3 _ ((hE p).mp hp), fun p hp => by rw [jW]; exact a4 _ ((hE p).mp hp), fun M u hM hu => ?_⟩
  have hU (m) : HB D (hd α) M fun p => u m (p.1 - t, p.2 - θ) := ⟨fun p hp => (hu m).bound _ (back p hp), fun p hp q hq => by
    have := (hu m).incr _ (back p hp) _ (back q hq)
    unfold hd at this ⊢
    rwa [← ds, qq, qq] at this⟩
  obtain ⟨b1, b2⟩ := a5 M (fun m p => u m (p.1 - t, p.2 - θ)) hM hU
  refine ⟨⟨fun w hw => ?_, fun w hw w' hw' => ?_⟩, fun hj v₀ => ?_⟩
  · have := b1.bound _ ((hE w).mp hw)
    simp only [pp] at this
    rw [en, en]; exact this
  · have := b1.incr _ ((hE w).mp hw) _ ((hE w').mp hw')
    simp only [pp] at this
    rw [en, en, en, en]
    unfold hd at this ⊢
    rwa [ds] at this
  · obtain ⟨c1, f', c2, c3⟩ := b2 (hj.translate t θ back) (t + 1 * v₀)
    have mem (s : ℝ) (hs : (v₀, s) ∈ E) : (t + 1 * v₀, θ + 1 * s) ∈ D := (hE _).mp hs
    have dl (x y : ℝ) : dist (θ + 1 * x) (θ + 1 * y) = dist x y := by simp
    have eq (s : ℝ) : R * conormal (entries (jetOf fun w => Y (patchPoint t θ 1 w)) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y (patchPoint t θ 1 w))) (v₀, s)) (fun m => u m (v₀, s)) -
        R * conormal (entries (jetOf fun w => Y' (patchPoint t θ 1 w)) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y' (patchPoint t θ 1 w))) (v₀, s)) (fun m => u m (v₀, s)) =
        (fun s => R * conormal (entries (jetOf Y) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y w)) (t + 1 * v₀, s)) (fun m => u m (t + 1 * v₀ - t, s - θ)) -
          R * conormal (entries (jetOf Y') (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y' w)) (t + 1 * v₀, s)) fun m => u m (t + 1 * v₀ - t, s - θ)) (θ + 1 * s) := by
      rw [en, en]
      have : ((t + 1 * v₀ - t, θ + 1 * s - θ) : ℝ × ℝ) = (v₀, s) := pp (v₀, s)
      simp only [this]
      rfl
    refine HB1.congr_on (f := fun s => (fun s => R * conormal (entries (jetOf Y) (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y w)) (t + 1 * v₀, s)) (fun m => u m (t + 1 * v₀ - t, s - θ)) -
          R * conormal (entries (jetOf Y') (scalarJet fun w => articleAuxiliaryRadialOmegaAmbient (Y' w)) (t + 1 * v₀, s)) fun m => u m (t + 1 * v₀ - t, s - θ)) (θ + 1 * s)) ?_ fun s _ => eq s
    refine ⟨⟨fun s hs => c1.bound _ (mem s hs), fun s hs s' hs' => ?_⟩, fun s => f' (θ + 1 * s), fun s hs => ?_, ⟨fun s hs => c3.bound _ (mem s hs), fun s hs s' hs' => ?_⟩⟩
    · have := c1.incr _ (mem s hs) _ (mem s' hs')
      unfold hd at this ⊢
      rwa [dl] at this
    · have := (c2 _ (mem s hs)).scomp s (((hasDerivWithinAt_id s {s | (v₀, s) ∈ E}).const_mul 1).const_add θ) fun s hs => mem s hs
      rwa [mul_one, one_smul] at this
    · have := c3.incr _ (mem s hs) _ (mem s' hs')
      unfold hd at this ⊢
      rwa [dl] at this

/-- **The comparison in patch coordinates.** -/
theorem ChartComparison.patch {α R e r : ℝ} {D E : Set (ℝ × ℝ)} {Y Y' : ℝ × ℝ → ExteriorAmbient} (h : ChartComparison α R e D Y Y') (hα : 0 ≤ α) (hα1 : α ≤ 1) (he : 0 ≤ e) (hr : 0 < r) (hr1 : r ≤ 1) (t θ : ℝ)
    (hE : ∀ w, w ∈ E ↔ patchPoint t θ r w ∈ D) : ChartComparison α (R * r) (e * r⁻¹ ^ 2) E (fun w => Y (patchPoint t θ r w)) fun w => Y' (patchPoint t θ r w) := by
  have e1 (w : ℝ × ℝ) : patchPoint t θ 1 (r • w) = patchPoint t θ r w := by simp [patchPoint]
  have := (h.translate t θ (E := {w | patchPoint t θ 1 w ∈ D}) fun _ => Iff.rfl).dilate hα hα1 he hr hr1 (E := E) fun w => by rw [hE, ← e1]; rfl
  simpa only [e1] using this

/-- **A larger scale.** -/
theorem ChartComparison.scale {α R e k k' : ℝ} {D : Set (ℝ × ℝ)} {Y Y' : ℝ × ℝ → ExteriorAmbient} (h : ChartComparison α R e D Y Y') (he : 0 ≤ e) (hk : 0 ≤ k) (hk' : k ≤ k') (h1 : 1 ≤ k') :
    ChartComparison α (k * R) (k' ^ 2 * e) D Y Y' := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨a1, a2, a3, a4, fun M u hM hu => ?_⟩
  obtain ⟨b1, b2⟩ := a5 M u hM hu
  have eM : 0 ≤ e * M := mul_nonneg he hM
  refine ⟨((b1.const_mul (a := k ^ 2) (by positivity)).mono (hd_nonneg α) ?_).congr fun p _ => by ring, fun hj v₀ => HB1.congr_on (HB1.const_mul (b2 hj v₀) (r := k) (R := k' ^ 2) hk (by nlinarith) eM |>.mono' (by rw [mul_assoc])) fun s _ => by ring⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk hk' 2) eM

theorem HB.of_local {X : Type} [PseudoMetricSpace X] {D : Set X} {α B s : ℝ} {f : X → ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hB : 0 ≤ B) (hs : 0 < s) (hs1 : s ≤ 1) (h : ∀ q ∈ D, HB (D ∩ ball q s) (hd α) B f) :
    HB D (hd α) (2 * s⁻¹ * B) f := by
  have si : 1 ≤ s⁻¹ := (one_le_inv₀ hs).mpr hs1
  have b (x) (hx : x ∈ D) : |f x| ≤ B := (h x hx).bound x ⟨hx, mem_ball_self hs⟩
  have k : B ≤ 2 * s⁻¹ * B := le_mul_of_one_le_left hB (by linarith)
  refine ⟨fun x hx => (b x hx).trans k, fun x hx y hy => ?_⟩
  have h0 := hd_nonneg α x y
  by_cases hxy : dist y x < s
  · exact ((h x hx).incr x ⟨hx, mem_ball_self hs⟩ y ⟨hy, hxy⟩).trans (mul_le_mul_of_nonneg_right k h0)
  · push Not at hxy
    have h1 : s ≤ hd α x y := by
      unfold hd
      rw [dist_comm]
      calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
        _ ≤ s ^ α := Real.rpow_le_rpow_of_exponent_ge hs hs1 hα1
        _ ≤ _ := Real.rpow_le_rpow hs.le hxy hα
    have h2 : 1 ≤ s⁻¹ * hd α x y := by rw [← inv_mul_cancel₀ hs.ne']; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    calc |f x - f y| ≤ 2 * B := (abs_sub _ _).trans (by linarith [b x hx, b y hy])
      _ ≤ 2 * B * (s⁻¹ * hd α x y) := le_mul_of_one_le_right (by positivity) h2
      _ = _ := by ring

theorem HB1.of_local {J : Set ℝ} (hJ : IsOpen J) {α B s : ℝ} {f : ℝ → ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hB : 0 ≤ B) (hs : 0 < s) (hs1 : s ≤ 1) (h : ∀ x ∈ J, HB1 (J ∩ ball x s) α B f) : HB1 J α (2 * s⁻¹ * B) f := by
  have op (x) : IsOpen (J ∩ ball x s) := hJ.inter isOpen_ball
  have dv (x) (hx : x ∈ J) : HB (J ∩ ball x s) (hd α) B (deriv f) := by
    obtain ⟨-, f', h2, h3⟩ := h x hx
    exact h3.congr fun y hy => ((h2 y hy).hasDerivAt ((op x).mem_nhds hy)).deriv
  refine ⟨HB.of_local hα hα1 hB hs hs1 fun x hx => (h x hx).1, deriv f, fun x hx => ?_, HB.of_local hα hα1 hB hs hs1 dv⟩
  obtain ⟨-, f', h2, -⟩ := h x hx
  have := (h2 x ⟨hx, mem_ball_self hs⟩).hasDerivAt ((op x).mem_nhds ⟨hx, mem_ball_self hs⟩)
  rw [← this.deriv] at this
  exact this.hasDerivWithinAt

theorem IsJet.of_local {D : Set (ℝ × ℝ)} (hD : IsOpen D) {u : Fin 6 → ℝ × ℝ → ℝ} {s : ℝ} (hs : 0 < s) (h : ∀ q ∈ D, IsJet (D ∩ ball q s) u) : IsJet D u := by
  have m (p) (hp : p ∈ D) : p ∈ D ∩ ball p s := ⟨hp, mem_ball_self hs⟩
  have n (p) (hp : p ∈ D) : D ∩ ball p s ∈ 𝓝 p := (hD.inter isOpen_ball).mem_nhds (m p hp)
  have n1 (p) (hp : p ∈ D) : {t | (t, p.2) ∈ D ∩ ball p s} ∈ 𝓝 p.1 := (by fun_prop : Continuous fun t : ℝ => (t, p.2)).continuousAt.preimage_mem_nhds (n p hp)
  have n2 (p) (hp : p ∈ D) : {t | (p.1, t) ∈ D ∩ ball p s} ∈ 𝓝 p.2 := (by fun_prop : Continuous fun t : ℝ => (p.1, t)).continuousAt.preimage_mem_nhds (n p hp)
  exact ⟨fun p hp => (((h p hp).d1 p (m p hp)).hasDerivAt (n1 p hp)).hasDerivWithinAt, fun p hp => (((h p hp).d2 p (m p hp)).hasDerivAt (n2 p hp)).hasDerivWithinAt,
    fun p hp => (((h p hp).d11 p (m p hp)).hasDerivAt (n1 p hp)).hasDerivWithinAt, fun p hp => (((h p hp).d12 p (m p hp)).hasDerivAt (n2 p hp)).hasDerivWithinAt,
    fun p hp => (((h p hp).d21 p (m p hp)).hasDerivAt (n1 p hp)).hasDerivWithinAt, fun p hp => (((h p hp).d22 p (m p hp)).hasDerivAt (n2 p hp)).hasDerivWithinAt⟩

/-- **From small discs to a larger set.** -/
theorem ChartComparison.of_local {α R e s : ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) {Y Y' : ℝ × ℝ → ExteriorAmbient} (hα : 0 ≤ α) (hα1 : α ≤ 1) (he : 0 ≤ e) (hs : 0 < s) (hs1 : s ≤ 1)
    (h : ∀ q ∈ D, ChartComparison α R e (D ∩ ball q s) Y Y') : ChartComparison α R (2 * s⁻¹ * e) D Y Y' := by
  have m (p) (hp : p ∈ D) : p ∈ D ∩ ball p s := ⟨hp, mem_ball_self hs⟩
  refine ⟨fun k => IsJet.of_local hD hs fun q hq => (h q hq).1 k, IsJet.of_local hD hs fun q hq => (h q hq).2.1, fun p hp => (h p hp).2.2.1 p (m p hp), fun p hp => (h p hp).2.2.2.1 p (m p hp), fun M u hM hu => ?_⟩
  have eM : 0 ≤ e * M := mul_nonneg he hM
  have loc (q) (hq : q ∈ D) := (h q hq).2.2.2.2 M u hM fun m => (hu m).subset inter_subset_left
  refine ⟨(HB.of_local hα hα1 eM hs hs1 fun q hq => (loc q hq).1).mono (hd_nonneg α) (by rw [mul_assoc (2 * s⁻¹)]), fun hj v₀ => ?_⟩
  refine (HB1.of_local (hD.preimage (by fun_prop : Continuous fun t : ℝ => (v₀, t))) hα hα1 eM hs hs1 fun x hx => ?_).mono' (by rw [mul_assoc (2 * s⁻¹)])
  have jl : IsJet (D ∩ ball (v₀, x) s) u := by
    have n1 (p : ℝ × ℝ) : {t | (t, p.2) ∈ D ∩ ball (v₀, x) s} ⊆ {t | (t, p.2) ∈ D} := fun t ht => ht.1
    have n2 (p : ℝ × ℝ) : {t | (p.1, t) ∈ D ∩ ball (v₀, x) s} ⊆ {t | (p.1, t) ∈ D} := fun t ht => ht.1
    exact ⟨fun p hp => (hj.d1 p hp.1).mono (n1 p), fun p hp => (hj.d2 p hp.1).mono (n2 p), fun p hp => (hj.d11 p hp.1).mono (n1 p), fun p hp => (hj.d12 p hp.1).mono (n2 p),
      fun p hp => (hj.d21 p hp.1).mono (n1 p), fun p hp => (hj.d22 p hp.1).mono (n2 p)⟩
  have e : {t | (v₀, t) ∈ D ∩ ball (v₀, x) s} = (fun t : ℝ => (v₀, t)) ⁻¹' D ∩ ball x s := by
    ext t
    simp [Prod.dist_eq]
  exact e ▸ (loc (v₀, x) hx).2 jl v₀


end Steklov.Realization.Analytic.Jets
