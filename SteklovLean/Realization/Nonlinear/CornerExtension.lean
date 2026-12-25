module

public import SteklovLean.Realization.Analytic.CutChartHeight
public import SteklovLean.Realization.Nonlinear.HalfSpaceExtension

@[expose] public section

/-! **Sheet heights extend across a half cut**, up to its end points on the free boundary. In the chart `(ρ, φ)` of a half cut the height is `C²` on `{0 ≤ ρ, |φ| ≤ π/2}` near `ρ = 0`. The extension of `half_space_extension` moves points only in the
direction `ρ`, so it preserves the faces `φ = ±π/2`; a second extension passes these faces. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Neck Analytic.Holder
open SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_13c42080_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

section
variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Extension across the edge of a half space, relative to a set `D`** which the reflections preserve. -/
theorem half_space_extension_within {ℓ : V →L[ℝ] ℝ} {e : V} (he : ℓ e = 1) {D : Set V} (hD : ∀ x ∈ D, ∀ k : ℝ, 0 ≤ k → ℓ x ≤ 0 → edgeReflect ℓ e k x ∈ D) {f : V → F} {x₀ : V} (hx : x₀ ∈ D) (h0 : ℓ x₀ = 0)
    (hf : ContDiffWithinAt ℝ 2 f ({x | 0 ≤ ℓ x} ∩ D) x₀) : ∃ E : V → F, ContDiffWithinAt ℝ 2 E D x₀ ∧ ∀ x, 0 ≤ ℓ x → E x = f x := by
  classical
  let A : Set V := {x | 0 ≤ ℓ x}
  let B : Set V := {x | ℓ x ≤ 0}
  have cA : IsClosed A := isClosed_le continuous_const ℓ.continuous
  have cB : IsClosed B := isClosed_le ℓ.continuous continuous_const
  have xA : x₀ ∈ A ∩ D := ⟨h0.ge, hx⟩
  obtain ⟨u, hu, p, hp⟩ := (contDiffWithinAt_nat (n := 2)).mp hf
  rw [insert_eq_of_mem xA] at hu
  obtain ⟨O, oO, xO, sO⟩ := mem_nhdsWithin.mp hu
  let r := edgeReflect ℓ e
  let U : Set V := O ∩ (r 1 ⁻¹' O ∩ (r 2 ⁻¹' O ∩ r 3 ⁻¹' O))
  have oU : IsOpen U := oO.inter ((oO.preimage (r 1).continuous).inter ((oO.preimage (r 2).continuous).inter (oO.preimage (r 3).continuous)))
  have fix (k : ℝ) {x : V} (h : ℓ x = 0) : r k x = x := edgeReflect_edge e k h
  have xU : x₀ ∈ U := ⟨xO, by simpa only [mem_preimage, fix _ h0] using xO, by simpa only [mem_preimage, fix _ h0] using xO, by simpa only [mem_preimage, fix _ h0] using xO⟩
  have pA : HasFTaylorSeriesUpToOn ((2 : ℕ) : ℕ∞ω) f p (A ∩ (U ∩ D)) := hp.mono fun x hx => sO ⟨hx.2.1.1, hx.1, hx.2.2⟩
  have back {k : ℝ} (hk : 0 ≤ k) (sub : U ⊆ r k ⁻¹' O) := (hp.compContinuousLinearMap (r k)).mono (show B ∩ (U ∩ D) ⊆ r k ⁻¹' u from fun x hx => sO ⟨sub hx.2.1, by
    change 0 ≤ ℓ (edgeReflect ℓ e k x)
    rw [edgeReflect_value he]
    have : ℓ x ≤ 0 := hx.1
    nlinarith, hD x hx.2.2 k hk hx.1⟩)
  have b1 := back (k := 1) (by norm_num) fun x hx => hx.2.1
  have b2 := back (k := 2) (by norm_num) fun x hx => hx.2.2.1
  have b3 := back (k := 3) (by norm_num) fun x hx => hx.2.2.2
  have sc (a : ℝ) {g : V → F} {q : V → FormalMultilinearSeries ℝ V F} (h : HasFTaylorSeriesUpToOn ((2 : ℕ) : ℕ∞ω) g q (B ∩ (U ∩ D))) := h.continuousLinearMap_comp (a • ContinuousLinearMap.id ℝ F)
  have pB := ((sc 6 b1).add (sc (-8) b2)).add (sc 3 b3)
  have G := glue_taylor (n := 2) cA cB (fun x _ => le_total 0 (ℓ x)) pA pB fun x hx m hm => by
    have hx0 : ℓ x = 0 := le_antisymm hx.1.2 hx.1.1
    refine (reflect_jet ℓ e m hm (p x m)).trans ?_
    have q (k : ℝ) : p (r k x) = p x := by rw [fix k hx0]
    change _ = ((6 : ℝ) • ContinuousLinearMap.id ℝ F).compContinuousMultilinearMap ((p (r 1 x) m).compContinuousLinearMap fun _ => r 1) +
      ((-8 : ℝ) • ContinuousLinearMap.id ℝ F).compContinuousMultilinearMap ((p (r 2 x) m).compContinuousLinearMap fun _ => r 2) +
      ((3 : ℝ) • ContinuousLinearMap.id ℝ F).compContinuousMultilinearMap ((p (r 3 x) m).compContinuousLinearMap fun _ => r 3)
    rw [q, q, q]
    ext v
    rfl
  exact ⟨_, (contDiffOn_of_taylor G x₀ ⟨xU, hx⟩).mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds (oU.mem_nhds xU)) self_mem_nhdsWithin), fun x hx => ite_eq_left hx⟩
end

/-- The half strip on the side `0 ≤ ρ` of a half cut. -/
def cutStrip : Set Pl := {x | 0 ≤ x.1} ∩ {x | |x.2| ≤ Real.pi / 2}

/-- A function which is `C²` on the half strip near a point of the cut, end points included, extends to a neighbourhood. -/
theorem strip_extension {f : Pl → ℝ} {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) (hf : ContDiffWithinAt ℝ 2 f cutStrip (0, φ)) :
    ∃ E : Pl → ℝ, ContDiffAt ℝ 2 E (0, φ) ∧ ∀ x ∈ cutStrip, E x = f x := by
  obtain ⟨E, cE, eE⟩ := half_space_extension_within (ℓ := ContinuousLinearMap.fst ℝ ℝ ℝ) (e := ((1, 0) : Pl)) rfl (D := {x | |x.2| ≤ Real.pi / 2})
    (fun x hx k _ _ => by simpa [edgeReflect_apply] using hx) (x₀ := (0, φ)) hφ rfl hf
  have hpi := Real.pi_pos
  rcases lt_or_eq_of_le hφ with h | h
  · refine ⟨E, cE.contDiffAt ?_, fun x hx => eE x hx.1⟩
    exact mem_of_superset ((isOpen_lt (by fun_prop : Continuous fun x : Pl => |x.2|) continuous_const).mem_nhds h) fun x hx => (show |x.2| < Real.pi / 2 from hx).le
  · -- the face `s φ = π/2`
    obtain ⟨s, hs, ss⟩ : ∃ s : ℝ, |s| = 1 ∧ s * φ = Real.pi / 2 := by
      rcases abs_cases φ with ⟨a, -⟩ | ⟨a, -⟩
      · exact ⟨1, by simp, by linarith⟩
      · exact ⟨-1, by simp, by linarith⟩
    have s2 : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
    let ℓ : Pl →L[ℝ] ℝ := (-s) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hℓ (q : Pl) : ℓ q = -s * q.2 := rfl
    let v : Pl := (0, φ)
    have near : ∀ᶠ q : Pl in 𝓝 0, 0 ≤ ℓ q → |(q + v).2| ≤ Real.pi / 2 := by
      have c : ContinuousAt (fun q : Pl => s * q.2) 0 := by fun_prop
      have : ∀ᶠ q : Pl in 𝓝 0, -(Real.pi / 2) < s * q.2 := c.eventually (lt_mem_nhds (by simpa using hpi))
      filter_upwards [this] with q h1 h2
      rw [hℓ] at h2
      have : |(q + v).2| = |s * (q.2 + φ)| := by rw [abs_mul, hs, one_mul]; rfl
      rw [this, mul_add, ss, abs_le]
      constructor <;> linarith
    have hg : ContDiffWithinAt ℝ 2 (fun q => E (q + v)) {q | 0 ≤ ℓ q} 0 := by
      have a : ContDiffWithinAt ℝ 2 E {x | |x.2| ≤ Real.pi / 2} ((0 : Pl) + v) := by rw [zero_add]; exact cE
      have b : ContDiffWithinAt ℝ 2 (fun q => E (q + v)) ((fun q : Pl => q + v) ⁻¹' {x | |x.2| ≤ Real.pi / 2}) 0 := ContDiffWithinAt.comp (g := E) 0 a (by fun_prop) fun q hq => hq
      refine b.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds near] with q h1 h2 using h2 h1
    obtain ⟨G, cG, eG⟩ := half_space_extension (ℓ := ℓ) (e := ((0, -s) : Pl)) (by rw [hℓ]; linarith) (x₀ := 0) (map_zero ℓ) hg
    refine ⟨fun q => G (q - v), ContDiffAt.comp (g := G) (0, φ) (by simpa [v] using cG) (by fun_prop), fun x hx => ?_⟩
    have k : 0 ≤ ℓ (x - v) := by
      rw [hℓ]
      change 0 ≤ -s * (x.2 - φ)
      have : s * x.2 ≤ Real.pi / 2 := (le_abs_self _).trans (by rw [abs_mul, hs, one_mul]; exact hx.2)
      linarith
    dsimp only
    rw [eG _ k, sub_add_cancel, eE x hx.1]

/-- A bound of the `C^{2,α}` norm on a convex set with interior points gives `C²` regularity on the set. -/
theorem contDiffOn_of_patch {α : ℝ≥0} (hα : 0 < (α : ℝ)) {D : Set Pl} (cD : Convex ℝ D) (ne : (interior D).Nonempty) {g : Pl → ℝ} {M : ℝ} (h : PatchC2Bound α D g M) : ContDiffOn ℝ 2 g D := by
  have uq : UniqueDiffOn ℝ D := uniqueDiffOn_convex cD ne
  obtain ⟨G, ⟨g0, g1, g2, g3⟩, -, hol⟩ := h
  have c (i : Fin 6) (hi : 3 ≤ i.val) : ContinuousOn (G i) D := fun z hz => by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (g := fun w => M * dist w z ^ (α : ℝ)) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [Real.dist_eq]
      exact hol i hi w hw z hz
    · have k : ContinuousAt (fun w : Pl => M * dist w z ^ (α : ℝ)) z := continuousAt_const.mul ((continuousAt_id.dist continuousAt_const).rpow_const (.inr hα.le))
      have e : (fun w : Pl => M * dist w z ^ (α : ℝ)) z = 0 := by simp [Real.zero_rpow hα.ne']
      have t : Tendsto (fun w : Pl => M * dist w z ^ (α : ℝ)) (𝓝 z) (𝓝 0) := by
        rw [← e]
        exact k.tendsto
      exact t.mono_left nhdsWithin_le_nhds
  have one {f a b : Pl → ℝ} (ha : ContinuousOn a D) (hb : ContinuousOn b D) (d : ∀ z ∈ D, HasFDerivWithinAt f (realCoordinateDifferential (a z) (b z)) D z) : ContDiffOn ℝ 1 f D := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderivWithin uq]
    exact ⟨fun z hz => (d z hz).differentiableWithinAt, by simp, contDiffOn_zero.mpr (((ha.smul continuousOn_const).add (hb.smul continuousOn_const)).congr fun z hz => (d z hz).fderivWithin (uq z hz))⟩
  have G0 : ContDiffOn ℝ 2 (G 0) D := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderivWithin uq]
    refine ⟨fun z hz => (g1 z hz).differentiableWithinAt, by simp, ?_⟩
    exact (((one (c 3 le_rfl) (c 4 (by decide)) g2).smul contDiffOn_const).add ((one (c 4 (by decide)) (c 5 (by decide)) g3).smul contDiffOn_const)).congr fun z hz => (g1 z hz).fderivWithin (uq z hz)
  exact G0.congr fun z hz => (g0 z hz).symm

/-- **A sheet height is `C²` in the chart of a half cut**, on the closed half strip near the cut. -/
theorem halfCut_contDiffWithinAt {ι : Type*} {α : ℝ≥0} (hα : 0 < (α : ℝ)) {δ S M c R θ : ℝ} {τ b Sh κ : ι → ℝ} {u : Pl → ℝ} (h : SheetHeightBound α δ (Real.artanh c) τ b Sh κ S u M) (hc : 0 < c) (hR : 0 < R)
    (i : ι) (h1 : τ i = Real.artanh c) (h2 : b i = θ) (h3 : Sh i = R / c) (h4 : Sh i < κ i) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) : ContDiffWithinAt ℝ 2 (chartHeight c R θ u) cutStrip (0, φ) := by
  have hq : 0 < R / c := div_pos hR hc
  have hk : 0 < κ i := by rw [h3] at h4; exact hq.trans h4
  have hl : Real.log (R / c) < Real.log (κ i) := Real.log_lt_log hq (h3 ▸ h4)
  let D : Set Pl := Icc (-Real.log (κ i)) (-Real.log (R / c)) ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)
  have cD : Convex ℝ D := (convex_Icc _ _).prod (convex_Icc _ _)
  have ne : (interior D).Nonempty := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact (nonempty_Ioo.mpr (by linarith)).prod (nonempty_Ioo.mpr (by linarith [Real.pi_pos]))
  have cd := contDiffOn_of_patch hα cD ne ((h.1 i).restrict (D' := D) fun z hz => by
    obtain ⟨⟨a1, a2⟩, a3⟩ := hz
    refine ⟨?_, ?_, ?_⟩
    · change _ ≤ τ i + Real.exp (-z.1) * Real.cos z.2
      rw [h1]
      linarith [mul_nonneg (Real.exp_pos (-z.1)).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le a3.1 a3.2)]
    · rw [h3, ← Real.log_le_iff_le_exp hq]; linarith
    · rw [← Real.le_log_iff_exp_le hk]; linarith)
  let m : Pl → Pl := fun x => (-(x.1 + Real.log (R / c)), x.2)
  have e : chartHeight c R θ u = (fun z => u (centrePolar (τ i) (b i) z)) ∘ m := by
    funext x
    have ex : (R : ℂ) * Complex.exp (Jets.planeC x) = ⟨R * (Real.exp x.1 * Real.cos x.2), R * (Real.exp x.1 * Real.sin x.2)⟩ := by
      apply Complex.ext <;> simp [Jets.planeC_apply, Complex.exp_re, Complex.exp_im]
    change u (Collar.markPoint c θ _) = u (τ i + Real.exp (-(-(x.1 + Real.log (R / c)))) * Real.cos x.2, b i + Real.exp (-(-(x.1 + Real.log (R / c)))) * Real.sin x.2)
    rw [neg_neg, Real.exp_add, Real.exp_log hq, h1, h2, ex, Collar.markPoint]
    congr 1
    apply Prod.ext
    · change _ + R * (Real.exp x.1 * Real.cos x.2) / c = _; ring
    · change _ + R * (Real.exp x.1 * Real.sin x.2) / c = _; ring
  have hp : m (0, φ) ∈ D := ⟨⟨by change _ ≤ -(0 + _); linarith, by change -(0 + _) ≤ _; linarith⟩, abs_le.mp hφ⟩
  rw [e]
  have b := ContDiffWithinAt.comp (g := fun z => u (centrePolar (τ i) (b i) z)) (0, φ) (cd _ hp) (show ContDiffWithinAt ℝ 2 m (m ⁻¹' D) (0, φ) by fun_prop) fun q hq => hq
  refine b.mono_of_mem_nhdsWithin ?_
  have ev : ∀ᶠ x : Pl in 𝓝 (0, φ), x.1 + Real.log (R / c) < Real.log (κ i) :=
    (by fun_prop : ContinuousAt (fun x : Pl => x.1 + Real.log (R / c)) (0, φ)).eventually (gt_mem_nhds (by simpa using hl))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ev] with x hx h5
  have hx1 : 0 ≤ x.1 := hx.1
  exact ⟨⟨by change _ ≤ -(x.1 + _); linarith, by change -(x.1 + _) ≤ _; linarith⟩, abs_le.mp hx.2⟩

/-- **A sheet height extends across a half cut** as a function of class `C²`, also at the end points of the cut on the free boundary. -/
theorem halfCut_extension {ι : Type*} {α : ℝ≥0} (hα : 0 < (α : ℝ)) {δ S M c R θ : ℝ} {τ b Sh κ : ι → ℝ} {u : Pl → ℝ} (h : SheetHeightBound α δ (Real.artanh c) τ b Sh κ S u M) (hc : 0 < c) (hR : 0 < R)
    (i : ι) (h1 : τ i = Real.artanh c) (h2 : b i = θ) (h3 : Sh i = R / c) (h4 : Sh i < κ i) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    ∃ E : Pl → ℝ, ContDiffAt ℝ 2 E (0, φ) ∧ ∀ x ∈ cutStrip, E x = chartHeight c R θ u x :=
  strip_extension hφ (halfCut_contDiffWithinAt hα h hc hR i h1 h2 h3 h4 hφ)

/-- The same for the elements of the height space of a sheet. -/
theorem sheetHeight_extension (H : SheetHeightData) (hα : 0 < (H.α : ℝ)) (j : Fin H.T.β) (hκ : sheetHole H.R H.T.tF (.inr j) < H.T.κ (.inr j)) (v : H.Space) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    ∃ E : Pl → ℝ, ContDiffAt ℝ 2 E (0, φ) ∧ ∀ x ∈ cutStrip, E x = chartHeight (filledDoublingC H.T.d) H.R (H.T.θH j) (H.toFun v) x := by
  have hs := filledDoublingScale_side H.T.pole.le H.T.le_half
  have hc : 0 < filledDoublingC H.T.d := hs ▸ filledDoublingScale_pos_all H.T.pole.le H.T.le_half _
  exact halfCut_extension hα (H.bound_of_lt (lt_add_one ‖v‖)) hc H.pos (.inr j) rfl rfl (by rw [← hs]; rfl) hκ hφ


end Steklov.Realization.Nonlinear
