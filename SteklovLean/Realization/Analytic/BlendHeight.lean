module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Analytic.MatchingOperator
public import SteklovLean.Realization.Analytic.RingOperator
public import SteklovLean.Realization.Finite.InitialHalfInner

@[expose] public section

/-! **prop:operator, the neck across the beginning of the interpolation.** The interpolation between the tail of the bridge and the plateau begins at `r = √τ`, inside the unit collar
of the neck end at `r = (5/2) √τ`. The height of the interpolated graph over the catenoid is bounded by `C 𝔯²` with three derivatives on the whole ring `√τ/2 < r < 4 √τ`,
in particular across `r = √τ`, where the cutoff vanishes to infinite order. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- **Flat extension by zero.** A function that is smooth on a closed set `s`, multiplied by a cutoff all of whose derivatives vanish on a closed set `t`, is smooth on `s ∪ t`. -/
theorem flat_extend {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ} {s t : Set E} (hs : IsClosed s) (ht : IsClosed t)
    (us : UniqueDiffOn ℝ s) {wt : E → ℝ} {g : E → G} (hwt : ContDiff ℝ n wt) (hg : ContDiffOn ℝ n g s) (z : ∀ x ∈ t, ∀ j ≤ n, iteratedFDeriv ℝ j wt x = 0) :
    ContDiffOn ℝ n (fun x => wt x • g x) (s ∪ t) := by
  classical
  let f := fun x => wt x • g x
  have hf : ContDiffOn ℝ n f s := hwt.contDiffOn.smul hg
  let p : E → FormalMultilinearSeries ℝ E G := fun x => if x ∈ s then ftaylorSeriesWithin ℝ f s x else 0
  have ps (x) (hx : x ∈ s) : p x = ftaylorSeriesWithin ℝ f s x := ite_eq_left hx
  have pt (x) (hx : x ∈ t) (m : ℕ) (hm : m ≤ n) : p x m = 0 := by
    by_cases h : x ∈ s
    · rw [ps x h]
      change iteratedFDerivWithin ℝ m f s x = 0
      rw [← norm_le_zero_iff]
      refine (norm_iteratedFDerivWithin_smul_le hwt.contDiffOn hg us h (by exact_mod_cast hm)).trans (le_of_eq (Finset.sum_eq_zero fun i hi => ?_))
      have hi := Finset.mem_range.mp hi
      rw [iteratedFDerivWithin_eq_iteratedFDeriv us (hwt.contDiffAt.of_le (by exact_mod_cast (by omega : i ≤ n))) h, z x hx i (by omega), norm_zero, mul_zero, zero_mul]
    · simp only [p, ite_eq_right h]; rfl
  have ft (x) (hx : x ∈ t) : f x = 0 := by
    have h := z x hx 0 (Nat.zero_le _)
    have : wt x = 0 := by rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := wt), h, norm_zero]
    simp only [f, this, zero_smul]
  have T := hf.ftaylorSeriesWithin us
  have Ds (m : ℕ) (hm : m < n) (x) (hx : x ∈ s) : HasFDerivWithinAt (p · m) (p x m.succ).curryLeft s x := by
    rw [ps x hx]
    exact (T.fderivWithin m (by exact_mod_cast hm) x hx).congr (fun y hy => by simp only [ps y hy]) (by simp only [ps x hx])
  have Dt (m : ℕ) (hm : m < n) (x) (hx : x ∈ t) : HasFDerivWithinAt (p · m) (p x m.succ).curryLeft t x := by
    rw [pt x hx m.succ (by omega)]
    exact (hasFDerivWithinAt_const (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G) x t).congr (fun y hy => pt y hy m hm.le) (pt x hx m hm.le)
  have key : HasFTaylorSeriesUpToOn n f p (s ∪ t) := by
    refine ⟨fun x hx => ?_, fun m hm x hx => ?_, fun m hm => ?_⟩
    · rcases hx with hx | hx
      · rw [ps x hx]; exact T.zero_eq x hx
      · rw [pt x hx 0 (Nat.zero_le _), ft x hx]; rfl
    · have hm : m < n := by exact_mod_cast hm
      by_cases h1 : x ∈ s <;> by_cases h2 : x ∈ t
      · exact (Ds m hm x h1).union (Dt m hm x h2)
      · refine (Ds m hm x h1).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ht.isOpen_compl.mem_nhds h2)] with y hy hy2
        exact hy.resolve_right hy2
      · refine (Dt m hm x h2).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hs.isOpen_compl.mem_nhds h1)] with y hy hy2
        exact hy.resolve_left hy2
      · exact absurd hx (by simp [h1, h2])
    · have hm : m ≤ n := by exact_mod_cast hm
      refine ContinuousOn.union_of_isClosed ?_ ?_ hs ht
      · exact (T.cont m (by exact_mod_cast hm)).congr fun y hy => by simp only [ps y hy]
      · exact (continuousOn_const (c := (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G))).congr fun y hy => pt y hy m hm
  exact key.contDiffOn

/-- A smooth function that vanishes on a closed ball vanishes there with all its derivatives. -/
theorem flat_on_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {wt : E → ℝ} (hwt : ContDiff ℝ ∞ wt) {ρ : ℝ} (hρ : ρ ≠ 0) (z : ∀ x ∈ closedBall (0 : E) ρ, wt x = 0) (j : ℕ) :
    ∀ x ∈ closedBall (0 : E) ρ, iteratedFDeriv ℝ j wt x = 0 := by
  have cl : IsClosed {x | iteratedFDeriv ℝ j wt x = 0} := isClosed_eq (hwt.continuous_iteratedFDeriv (by exact_mod_cast le_top)) continuous_const
  rw [← closure_ball (0 : E) hρ]
  refine closure_minimal (fun x hx => ?_) cl
  have e : wt =ᶠ[𝓝 x] fun _ => 0 := eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy => z y (ball_subset_closedBall hy)
  change iteratedFDeriv ℝ j wt x = 0
  rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
  simp

theorem matchingRing_closed (half : Bool) (R : ℝ) : IsClosed (matchingRing half R) := by
  have h : IsClosed (closedAnnulus R (4 * R) : Set ℂ) := (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  cases half
  · exact h
  · exact h.inter (isClosed_le continuous_const Complex.continuous_re)

theorem side_open (half : Bool) : IsOpen {y : ℂ | half = true → 0 < y.re} := by
  cases half
  · have e : {y : ℂ | false = true → 0 < y.re} = univ := eq_univ_of_forall fun y h => absurd h (by decide)
    rw [e]; exact isOpen_univ
  · have e : {y : ℂ | true = true → 0 < y.re} = {y | 0 < y.re} := Set.ext fun y => ⟨fun h => h rfl, fun h _ => h⟩
    rw [e]; exact isOpen_lt continuous_const Complex.continuous_re

theorem ringC_smooth (a : ℝ) : ContDiff ℝ ∞ (ringC a) := by
  have e : ringC a = fun x : ℝ × ℝ => (a * (Real.cosh x.1 * Real.cos x.2)) • (1 : ℂ) + (a * (Real.cosh x.1 * Real.sin x.2)) • Complex.I := by
    funext x; apply Complex.ext <;> simp [ringC, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [e]; fun_prop

/-- **The height of the interpolated graph over the catenoid**, on the whole ring `√t/2 < r < 4 √t`: it is `C 𝔯²` with three derivatives. `F` is the tail of the forced bridge
over both rings `√t/2 ≤ r ≤ 2 √t` and `√t ≤ r ≤ 4 √t`. -/
theorem blend_height {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c sign k s η : ℝ) (B : ℝ × ℝ → ℝ) (v : ℂ → ℝ), 0 < a → a ≤ K * t → |b| + |c| ≤ K * a → |sign| = 1 →
      MiddleGraph half α K r₀ k s η B →
      MemScaledHolder (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) →
      scaledHolderNorm (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) ≤ K * (a * |Real.log t| ^ 2 * t) →
      ∃ F : ℂ → ℝ, IsBridgeTail half χ (Real.sqrt t) a k b c sign B F ∧ IsBridgeTail half χ (Real.sqrt t / 2) a k b c sign B F ∧
        ∀ (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)), |x₀.2| ≤ 4 → IsOpen D → D ⊆ ball x₀ 1 → a * Real.cosh x₀.1 ≤ 12 * Real.sqrt t →
          (∀ x ∈ D, Real.sqrt t / 2 < a * Real.cosh x.1 ∧ a * Real.cosh x.1 < 4 * Real.sqrt t ∧ 0 < sign * x.1 ∧ (half = true → |x.2| < Real.pi / 2)) →
          C3Bound D (C * (a * Real.cosh x₀.1) ^ 2) fun x =>
            physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) F (fun x => pull B x + sign * v x) (ringC a x) - a * x.1 := by
  have K0 : 0 < K := by linarith
  have hK4 : 1 ≤ 4 * K := by linarith
  obtain ⟨U₁, hU₁, close₁⟩ := matching_close hc he hs hn hm hK hr₀ half ha ha1 1 2
  obtain ⟨U₂, hU₂, close₂⟩ := matching_close hc he hs hn hm hK4 hr₀ half ha ha1 1 2
  have U₁0 : 0 < U₁ := (by positivity : 0 < K ^ 2).trans_le hU₁
  have U₂0 : 0 < U₂ := (by positivity : 0 < (4 * K) ^ 2).trans_le hU₂
  have KU₁ : K ≤ U₁ := (le_self_pow₀ hK (by norm_num)).trans hU₁
  have KU₂ : 4 * K ≤ U₂ := (le_self_pow₀ hK4 (by norm_num)).trans hU₂
  obtain ⟨ε₁, C₁, hε₁, hC₁, h₁⟩ := ring_height half K0 hr₀ U₁0
  obtain ⟨ε₂, C₂, hε₂, hC₂, h₂⟩ := ring_height half (show 0 < 4 * K by linarith) hr₀ U₂0
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have quarter : Tendsto (fun t : ℝ => t / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const (4 : ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos (show (0 : ℝ) < t from ht) (by norm_num)
  filter_upwards [close₁, quarter.eventually close₂, self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (show 0 < min 1 (min (ε₁ / 12) (ε₂ / 12)) by positivity))] with t close₁ close₂ ht small
  intro a b c sign k s η B v hp hat hbc hsg mid mQ nQ
  change 0 < t at ht
  obtain ⟨s1, s2, s3⟩ : Real.sqrt t < 1 ∧ Real.sqrt t < ε₁ / 12 ∧ Real.sqrt t < ε₂ / 12 := by simpa only [lt_min_iff] using small
  have q4 : Real.sqrt (t / 4) = Real.sqrt t / 2 := by
    rw [Real.sqrt_div ht.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [q4] at close₂
  have R2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  generalize Real.sqrt t = R at *
  have hR2 : 0 < R / 2 := by positivity
  obtain ⟨F₁, tail₁, cF₁, cG₁, cB₁⟩ := close₁ a b c sign k s η B v hp hat hbc hsg mid mQ nQ
  let v₀ := fun x : ℂ => articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im)
  have z0 : (fun x : ℂ => v₀ x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) = 0 := by funext x; exact sub_self _
  obtain ⟨F₂, tail₂, cF₂, -⟩ := close₂ a b c sign k s η B v₀ hp (by linarith) (hbc.trans (by nlinarith)) hsg (middleGraph_mono (by linarith) mid)
    (by rw [z0]; exact memScaledHolder_zero _ (matching_unique half hR2) 4 ha ha1 hR2)
    (by rw [z0, (scaledHolderNorm_eq_zero_iff _ (matching_unique half hR2) (memScaledHolder_zero _ (matching_unique half hR2) 4 ha ha1 hR2)).mpr fun _ _ => rfl]; positivity)
  classical
  let F : ℂ → ℝ := fun x => if x ∈ matchingRing half (R / 2) then F₂ x else F₁ x
  have eF₂ : EqOn F F₂ (matchingRing half (R / 2)) := fun x hx => ite_eq_left hx
  have eF₁ : EqOn F F₁ (matchingRing half R) := by
    intro x hx
    by_cases h : x ∈ matchingRing half (R / 2)
    · rw [eF₂ h]
      obtain ⟨σ, _, _, u, _, _, e⟩ := tail₁ x hx
      obtain ⟨σ', g', r', _, _, _, e'⟩ := tail₂ x h
      obtain rfl := u σ' (by linarith) r'
      exact e'.symm.trans e
    · exact ite_eq_right h
  have tl {R' : ℝ} {F' : ℂ → ℝ} (T : IsBridgeTail half χ R' a k b c sign B F') (e : EqOn F F' (matchingRing half R')) : IsBridgeTail half χ R' a k b c sign B F := by
    intro x hx
    obtain ⟨σ, e1, e2, e3, e4, e5, e6⟩ := T x hx
    exact ⟨σ, e1, e2, e3, e4, e5, e6.trans (e hx).symm⟩
  refine ⟨F, tl tail₁ eF₁, tl tail₂ eF₂, fun x₀ D hx₀ hD hDb hρ hDR => ?_⟩
  let G := fun x : ℂ => pull B x + sign * v x
  let X := physicalPregluingBlend R (2 * R) F G
  let H := fun x : ℝ × ℝ => X (ringC a x) - a * x.1
  let r := fun x : ℝ × ℝ => a * Real.cosh x.1
  have cr : Continuous r := by fun_prop
  -- the part of the bridge tail
  have cF₂' : TailClose half α U₂ (R / 2) a b c sign B F := cF₂.congr eF₂
  have b₂ : C3Bound (D ∩ {x | r x < 2 * R}) (C₂ * (a * Real.cosh x₀.1) ^ 2) fun x => F (ringC a x) - a * x.1 := by
    refine h₂ α k s η a b c sign (R / 2) B F (middleGraph_mono (by linarith) mid) hR2 hp ?_ ?_ hsg cF₂'.1 cF₂'.2 x₀ _ hx₀ (hD.inter (isOpen_lt cr continuous_const))
      (inter_subset_left.trans hDb) (hρ.trans (by linarith)) fun x hx => ?_
    · calc a ≤ K * t := hat
        _ = 4 * K * (R / 2) ^ 2 := by rw [← R2]; ring
        _ ≤ _ := by gcongr
    · calc |b| + |c| ≤ K * (K * R ^ 2) := by rw [R2]; exact hbc.trans (by gcongr)
        _ = K * K * R * (2 * (R / 2)) := by ring
        _ ≤ K * K * 1 * (2 * (R / 2)) := by gcongr
        _ ≤ (4 * K) ^ 2 * (R / 2) := by nlinarith [mul_pos (mul_pos K0 K0) hR2]
        _ ≤ _ := by gcongr
    · obtain ⟨g1, g2, g3, g4⟩ := hDR x hx.1
      exact ⟨g1, by have : r x < 2 * R := hx.2
                    simp only [r] at this; linarith, g3, g4⟩
  -- the interpolated part
  have cB : TailClose half α U₁ R a b c sign B X := by
    rw [one_mul] at cB₁
    refine cB₁.congr fun x hx => ?_
    simp only [X, G, physicalPregluingBlend, eF₁ hx]
  have b₁ : C3Bound (D ∩ {x | R < r x}) (C₁ * (a * Real.cosh x₀.1) ^ 2) H := by
    refine h₁ α k s η a b c sign R B X mid hR hp ?_ ?_ hsg cB.1 cB.2 x₀ _ hx₀ (hD.inter (isOpen_lt continuous_const cr))
      (inter_subset_left.trans hDb) (hρ.trans (by linarith)) fun x hx => ?_
    · rw [R2]; exact hat.trans (by gcongr)
    · calc |b| + |c| ≤ K * (K * R ^ 2) := by rw [R2]; exact hbc.trans (by gcongr)
        _ = K ^ 2 * (R * R) := by ring
        _ ≤ U₁ * (1 * R) := by gcongr
        _ = _ := by ring
    · obtain ⟨g1, g2, g3, g4⟩ := hDR x hx.1
      exact ⟨hx.2, g2, g3, g4⟩
  -- smoothness across `r = R`
  let wt : ℂ → ℝ := fun x => 1 - physicalPregluingWeight R (2 * R) x
  have sw : ContDiff ℝ ∞ wt := contDiff_const.sub (physicalPregluingWeight_smooth _ _)
  have zw : ∀ x ∈ closedBall (0 : ℂ) R, wt x = 0 := fun x hx => by
    have hx : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have e : physicalPregluingWeight R (2 * R) x = 1 := by
      refine articlePregluingRadialWeight_eq_one_of_radiusSq_le hR.le (by linarith) _ ?_
      have : articlePregluingRadiusSq (x.re, x.im) = ‖x‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [articlePregluingRadiusSq, sq]
      rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    simp only [wt, e, sub_self]
  have eX (x : ℂ) : X x = F x + wt x • (G x - F x) := by simp only [X, wt, physicalPregluingBlend, smul_eq_mul]; ring
  have sE : ContDiffOn ℝ 3 (fun x => G x - F x) (matchingRing half R) := by
    have t1 := cG₁.1.2.2.2.1
    have t2 := (cF₁.congr eF₁).1.2.2.2.1
    refine ((t1.sub t2).of_le (by norm_num)).congr fun x _ => ?_
    simp only [G]; ring
  have flat := flat_extend (n := 3) (matchingRing_closed half R) isClosed_closedBall (matching_unique half hR) (sw.of_le (by simp)) sE
    fun x hx j _ => flat_on_ball sw hR.ne' zw j x hx
  have near (x) (hx : x ∈ D) (h : r x < 2 * R) : ContDiffAt ℝ 3 H x := by
    obtain ⟨g1, g2, g3, g4⟩ := hDR x hx
    have nr : ‖ringC a x‖ = r x := norm_ringC hp x
    have hO : IsOpen {y : ℂ | ‖y‖ < 4 * R ∧ (half = true → 0 < y.re)} := by
      refine (isOpen_lt continuous_norm continuous_const).inter (side_open half)
    have mO : ringC a x ∈ {y : ℂ | ‖y‖ < 4 * R ∧ (half = true → 0 < y.re)} := by
      refine ⟨by rw [nr]; exact g2, fun hh => ?_⟩
      have := Real.cos_pos_of_mem_Ioo (abs_lt.mp (g4 hh))
      exact mul_pos hp (mul_pos (Real.cosh_pos _) this)
    have hN : matchingRing half R ∪ closedBall (0 : ℂ) R ∈ 𝓝 (ringC a x) := by
      refine mem_of_superset (hO.mem_nhds mO) fun y hy => ?_
      rcases le_total ‖y‖ R with q | q
      · exact Or.inr (mem_closedBall_zero_iff.mpr q)
      · left
        cases half
        · exact ⟨q, hy.1.le⟩
        · exact ⟨⟨q, hy.1.le⟩, (hy.2 rfl).le⟩
    have f1 := ContDiffAt.comp x (flat.contDiffAt hN) ((ringC_smooth a).contDiffAt.of_le (by simp))
    have f2 := b₂.smooth.contDiffAt ((hD.inter (isOpen_lt cr continuous_const)).mem_nhds ⟨hx, h⟩)
    refine (f2.add f1).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [H, eX, Function.comp]; ring
  have sm : ContDiffOn ℝ 3 H D := fun x hx => by
    rcases lt_or_ge (r x) (2 * R) with h | h
    · exact (near x hx h).contDiffWithinAt
    · exact (b₁.smooth.contDiffAt ((hD.inter (isOpen_lt continuous_const cr)).mem_nhds ⟨hx, show R < r x by linarith⟩)).contDiffWithinAt
  have sq : 0 ≤ (a * Real.cosh x₀.1) ^ 2 := sq_nonneg _
  have up₁ : C₁ * (a * Real.cosh x₀.1) ^ 2 ≤ (C₁ + C₂) * (a * Real.cosh x₀.1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) sq
  have up₂ : C₂ * (a * Real.cosh x₀.1) ^ 2 ≤ (C₁ + C₂) * (a * Real.cosh x₀.1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) sq
  refine ⟨sm, fun j hj x hx => ?_⟩
  rcases lt_trichotomy (r x) R with h | h | h
  · have e : H =ᶠ[𝓝 x] fun x => F (ringC a x) - a * x.1 := by
      filter_upwards [(isOpen_lt cr continuous_const).mem_nhds h] with y hy
      have : wt (ringC a y) = 0 := zw _ (mem_closedBall_zero_iff.mpr (by rw [norm_ringC hp]; exact le_of_lt hy))
      simp only [H, eX, this, zero_smul, add_zero]
    change ‖iteratedFDeriv ℝ j H x‖ ≤ _
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (b₂.bound j hj x ⟨hx, show r x < 2 * R by linarith⟩).trans up₂
  · have ct : ContinuousAt (iteratedFDeriv ℝ j H) x :=
      ((sm.contDiffAt (hD.mem_nhds hx)).continuousAt_iteratedFDeriv (by exact_mod_cast hj))
    have path : Tendsto (fun e : ℝ => x + e • ((sign, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun e : ℝ => x + e • ((sign, 0) : ℝ × ℝ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto (ct.norm.tendsto.comp path) ?_
    filter_upwards [path.eventually (hD.mem_nhds hx), self_mem_nhdsWithin] with e h1 h2
    have h2 : 0 < e := h2
    refine (b₁.bound j hj _ ⟨h1, ?_⟩).trans up₁
    change R < a * Real.cosh (x + e • ((sign, 0) : ℝ × ℝ)).1
    rw [← h]
    refine mul_lt_mul_of_pos_left (Real.cosh_lt_cosh.mpr ?_) hp
    have g3 := (hDR x hx).2.2.1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hsg with rfl | rfl
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · exact (b₁.bound j hj x ⟨hx, h⟩).trans up₁


end Steklov.Realization.Analytic.Jets
