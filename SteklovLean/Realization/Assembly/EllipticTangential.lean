module

public import SteklovLean.Realization.Assembly.EllipticSup
public import SteklovLean.Realization.Assembly.QuotientLimit

@[expose] public section

/-!
# Derivatives of a solution in one direction

`a·D²w=f`, and `a`, `f` have Hölder derivatives in the direction `e`. Then `∂_e w` is `C²` with bounds, and `D²(∂_e w)` is the derivative of
`D²w` in the direction `e`. Nothing is assumed about the other derivatives of `a` and `f`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ
local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

/-- The function and its Hölder constant are bounded by `K` on `U`. -/
def holderOn {F : Type*} [Norm F] [Sub F] (β K : ℝ) (U : Set Plane) (g : Plane → F) : Prop :=
  (∀ y ∈ U, ‖g y‖ ≤ K) ∧ ∀ y ∈ U, ∀ z ∈ U, ‖g y-g z‖ ≤ K*‖y-z‖^β

theorem holderOn.mono {F : Type*} [Norm F] [Sub F] {g : Plane → F} {β K : ℝ} {U V : Set Plane} (h : holderOn β K U g) (s : V ⊆ U) :
    holderOn β K V g :=
  ⟨fun y hy => h.1 y (s hy),fun y hy z hz => h.2 y (s hy) z (s hz)⟩

/-- `g'` is the derivative of `g` in the direction `e` at the points of `U`. -/
def dirDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (e : Plane) (U : Set Plane) (g g' : Plane → F) : Prop :=
  ∀ y ∈ U, HasDerivAt (fun t : ℝ => g (y+t • e)) (g' y) 0

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {e x : Plane} {R r h : ℝ} {g g' : Plane → F}

theorem shift_mem (he : ‖e‖ = 1) {y : Plane} (hy : y ∈ ball x r) (hh : |h| < R-r) {t : ℝ} (ht : |t| ≤ |h|) : y+t • e ∈ ball x R := by
  rw [mem_ball,dist_eq_norm] at hy ⊢
  rw [add_sub_right_comm]
  have := norm_add_le (y-x) (t • e)
  rw [norm_smul,he,mul_one,Real.norm_eq_abs] at this
  linarith

theorem dirDeriv.at (H : dirDeriv e (ball x R) g g') {y : Plane} {t : ℝ} (m : y+t • e ∈ ball x R) :
    HasDerivAt (fun t : ℝ => g (y+t • e)) (g' (y+t • e)) t := by
  have k := H _ m
  have i : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id t).sub_const t
  have k' : HasDerivAt (fun s : ℝ => g (y+t • e+s • e)) (g' (y+t • e)) (t-t) := by rwa [sub_self]
  have c := HasDerivAt.scomp (h := fun s : ℝ => s-t) t k' i
  rw [one_smul] at c
  refine c.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  rw [add_assoc,← add_smul,add_sub_cancel]

/-- The mean value theorem for a quotient. -/
theorem line_quot {φ φ' : ℝ → F} {C : ℝ} (h0 : h ≠ 0) (d : ∀ t, |t| ≤ |h| → HasDerivAt φ (φ' t) t) (b : ∀ t, |t| ≤ |h| → ‖φ' t‖ ≤ C) :
    ‖h⁻¹ • (φ h-φ 0)‖ ≤ C := by
  have m {t : ℝ} (ht : t ∈ closedBall (0:ℝ) |h|) : |t| ≤ |h| := by simpa using ht
  have k := (convex_closedBall (0:ℝ) |h|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ') (C := C)
    (fun t ht => (d t (m ht)).hasDerivWithinAt) (fun t ht => b t (m ht)) (mem_closedBall_self (abs_nonneg h)) (y := h) (by simp)
  rw [sub_zero,Real.norm_eq_abs] at k
  rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr h0)]
  linarith

theorem quot_holder {β K : ℝ} (he : ‖e‖ = 1) (h0 : h ≠ 0) (hh : |h| < R-r) (H : dirDeriv e (ball x R) g g') (b : holderOn β K (ball x R) g') :
    holderOn β K (ball x r) (quot e h g) := by
  refine ⟨fun y hy => ?_,fun y hy z hz => ?_⟩
  · have := line_quot (φ := fun t => g (y+t • e)) (φ' := fun t => g' (y+t • e)) h0 (fun t ht => H.at (shift_mem he hy hh ht))
      fun t ht => b.1 _ (shift_mem he hy hh ht)
    simpa [quot] using this
  · have := line_quot (φ := fun t => g (y+t • e)-g (z+t • e)) (φ' := fun t => g' (y+t • e)-g' (z+t • e)) (C := K*‖y-z‖^β) h0
      (fun t ht => (H.at (shift_mem he hy hh ht)).sub (H.at (shift_mem he hz hh ht))) fun t ht => by
        have := b.2 _ (shift_mem he hy hh ht) _ (shift_mem he hz hh ht)
        rwa [add_sub_add_right_eq_sub] at this
    unfold quot
    rw [← smul_sub]
    convert this using 3
    simp only [zero_smul,add_zero]
    abel

omit [NormedSpace ℝ F] in
/-- Hölder bounds pass to a uniform limit. -/
theorem holderOn.limit {β K : ℝ} {U : Set Plane} {q : ℝ → Plane → F} {G : Plane → F} (hG : TendstoUniformlyOn q G (𝓝[≠] 0) U)
    (h : ∀ᶠ s in 𝓝[≠] (0:ℝ), holderOn β K U (q s)) : holderOn β K U G := by
  refine ⟨fun y hy => ?_,fun y hy z hz => ?_⟩
  · refine le_of_tendsto (hG.tendsto_at hy).norm ?_
    filter_upwards [h] with s hs using hs.1 y hy
  · refine le_of_tendsto ((hG.tendsto_at hy).sub (hG.tendsto_at hz)).norm ?_
    filter_upwards [h] with s hs using hs.2 y hy z hz

omit [NormedSpace ℝ F] in
theorem holderOn.continuousOn {β K : ℝ} (hβ : 0 < β) {U : Set Plane} (h : holderOn β K U g) : ContinuousOn g U := by
  intro y hy
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  have l : Tendsto (fun z => K*‖z-y‖^β) (𝓝[U] y) (𝓝 0) := by
    have c : Continuous fun z : Plane => K*‖z-y‖^β :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr hβ.le)
    have := c.tendsto y
    rw [sub_self,norm_zero,Real.zero_rpow hβ.ne',mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [self_mem_nhdsWithin] with z hz using h.2 z hz y hy
end

theorem norm_four {F : Type*} [NormedAddCommGroup F] (a b c d : F) : ‖a-b-(c-d)‖ ≤ ‖a-c‖+‖b-d‖ := by
  rw [sub_sub_sub_comm]; exact norm_sub_le _ _

theorem second_quot {w : Plane → ℝ} {e x : Plane} {R r h : ℝ} (he : ‖e‖ = 1) (cw : ContDiffOn ℝ 2 w (ball x R)) (hh : |h| < R-r) {y : Plane}
    (hy : y ∈ ball x r) : D2 (quot e h w) y = quot e h (D2 w) y ∧ fderiv ℝ (quot e h w) y = quot e h (fderiv ℝ w) y ∧
      ContDiffAt ℝ 2 (quot e h w) y := by
  have rR : r ≤ R := by linarith [abs_nonneg h]
  have at' {z : Plane} (hz : z ∈ ball x R) : ContDiffAt ℝ 2 w z := cw.contDiffAt (isOpen_ball.mem_nhds hz)
  have m {z : Plane} (hz : z ∈ ball x r) := shift_mem he hz hh le_rfl
  have d₁ {z : Plane} (hz : z ∈ ball x r) : HasFDerivAt (quot e h w) (quot e h (fderiv ℝ w) z) z :=
    quot_hasFDerivAt ((at' (ball_subset_ball rR hz)).differentiableAt (by norm_num)) ((at' (m hz)).differentiableAt (by norm_num))
  have ev : fderiv ℝ (quot e h w) =ᶠ[𝓝 y] quot e h (fderiv ℝ w) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using (d₁ hz).fderiv
  have df {z : Plane} (hz : z ∈ ball x R) : DifferentiableAt ℝ (fderiv ℝ w) z :=
    ((at' hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨?_,(d₁ hy).fderiv,?_⟩
  · rw [ev.fderiv_eq]
    exact (quot_hasFDerivAt (df (ball_subset_ball rR hy)) (df (m hy))).fderiv
  · have s : ContDiffAt ℝ 2 (fun z : Plane => w (z+h • e)) y :=
      ContDiffAt.comp y (g := w) (at' (m hy)) (contDiff_id.add contDiff_const).contDiffAt
    exact (s.sub (at' (ball_subset_ball rR hy))).const_smul h⁻¹

/-- **The derivative in the direction `e` is `C²`**, if the second derivatives of the quotients have a common Hölder bound. -/
theorem c2_of_quotients {w : Plane → ℝ} {e x : Plane} {R r β M B : ℝ} (he : ‖e‖ = 1) (hβ : 0 < β) (hr : 0 < r) (hrR : 2*r ≤ R)
    (cw : ContDiffOn ℝ 2 w (ball x R)) (hM : ∀ y ∈ ball x R, ‖D2 w y‖ ≤ M) {η : ℝ} (hη : 0 < η)
    (hB : ∀ h, h ≠ 0 → |h| < η → holderOn β B (ball x (2*r)) (D2 (quot e h w))) :
    ContDiffOn ℝ 2 (fun y => fderiv ℝ w y e) (ball x r) ∧ holderOn β B (ball x r) (D2 (fun y => fderiv ℝ w y e)) ∧
      dirDeriv e (ball x r) (D2 w) (D2 (fun y => fderiv ℝ w y e)) ∧ ∀ y ∈ ball x r, fderiv ℝ (fun y => fderiv ℝ w y e) y = D2 w y e := by
  have rR : ball x r ⊆ ball x R := ball_subset_ball (by linarith)
  have hx : x ∈ ball x R := mem_ball_self (by linarith)
  have M0 : 0 ≤ M := (norm_nonneg (D2 w x)).trans (hM x hx)
  have at' {z : Plane} (hz : z ∈ ball x R) : ContDiffAt ℝ 2 w z := cw.contDiffAt (isOpen_ball.mem_nhds hz)
  have df {z : Plane} (hz : z ∈ ball x R) : DifferentiableAt ℝ (fderiv ℝ w) z :=
    ((at' hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have lip : ∀ y ∈ ball x R, ∀ z ∈ ball x R, ‖fderiv ℝ w z-fderiv ℝ w y‖ ≤ M*‖z-y‖ := fun y hy z hz =>
    (convex_ball x R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun u hu => df hu) hM hy hz
  have B0 : 0 ≤ B := by
    have := (hB (η/2) (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)).1 x (mem_ball_self (by positivity))
    exact (norm_nonneg (D2 (quot e (η/2) w) x)).trans this
  -- the quotients are uniformly Cauchy in C²
  have cauchy : ∀ ε > 0, ∃ δ > 0, ∀ s t : ℝ, s ≠ 0 → t ≠ 0 → |s| < δ → |t| < δ → ∀ y ∈ ball x r,
      ‖quot e s (fderiv ℝ (fderiv ℝ w)) y-quot e t (fderiv ℝ (fderiv ℝ w)) y‖ ≤ ε := by
    intro ε hε
    obtain ⟨σ,hσ,hσ₁,hσ₂⟩ : ∃ σ : ℝ, 0 < σ ∧ 2*σ < r/2 ∧ 8*B*(2*σ)^β ≤ ε/2 := by
      have c : Tendsto (fun σ : ℝ => 8*B*(2*σ)^β) (𝓝[>] 0) (𝓝 0) := by
        have c : Continuous fun σ : ℝ => 8*B*(2*σ)^β :=
          continuous_const.mul ((continuous_const.mul continuous_id).rpow_const fun _ => Or.inr hβ.le)
        have := c.tendsto 0
        rw [mul_zero,Real.zero_rpow hβ.ne',mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have c₁ : ∀ᶠ σ : ℝ in 𝓝[>] 0, 8*B*(2*σ)^β ≤ ε/2 := c.eventually (ge_mem_nhds (by positivity : 0 < ε/2))
      have c₂ : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ < r/4 := nhdsWithin_le_nhds (gt_mem_nhds (by positivity : 0 < r/4))
      have c₃ : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
      obtain ⟨σ,h₁,h₂,h₃⟩ := (c₁.and (c₂.and c₃)).exists
      exact ⟨σ,h₃,by linarith,h₁⟩
    let δ := min (min η (r/2)) (ε*σ^2/(64*(M+1)))
    have δ0 : 0 < δ := lt_min (lt_min hη (by positivity)) (by positivity)
    refine ⟨δ,δ0,fun s t hs ht s₁ t₁ y hy => ?_⟩
    have u₁ {s : ℝ} (h : |s| < δ) : |s| < η := h.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have u₂ {s : ℝ} (h : |s| < δ) : |s| < r/2 := h.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have u₃ {s : ℝ} (h : |s| < δ) : M*|s| ≤ ε*σ^2/64 := by
      have := h.le.trans (min_le_right (min η (r/2)) (ε*σ^2/(64*(M+1))))
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith [abs_nonneg s]
    have near : ball y (r/2) ⊆ ball x (3/2*r) := ball_subset_ball' (by rw [mem_ball] at hy; linarith)
    have near' : ball y (r/2) ⊆ ball x R := near.trans (ball_subset_ball (by linarith))
    have near₂ : ball y (r/2) ⊆ ball x (2*r) := near.trans (ball_subset_ball (by linarith))
    have hr' {s : ℝ} (h : |s| < δ) : |s| < R-3/2*r := by linarith [u₂ h]
    have q {s : ℝ} (h : |s| < δ) {z : Plane} (hz : z ∈ ball y (r/2)) := second_quot he cw (hr' h) (near hz)
    let v : Plane → ℝ := fun z => quot e s w z-quot e t w z
    have dv {z : Plane} (hz : z ∈ ball y (r/2)) : D2 v z = D2 (quot e s w) z-D2 (quot e t w) z := by
      have ev : fderiv ℝ v =ᶠ[𝓝 z] fun u => fderiv ℝ (quot e s w) u-fderiv ℝ (quot e t w) u := by
        filter_upwards [isOpen_ball.mem_nhds hz] with u hu
        exact fderiv_sub ((q s₁ hu).2.2.differentiableAt (by norm_num)) ((q t₁ hu).2.2.differentiableAt (by norm_num))
      rw [ev.fderiv_eq]
      exact fderiv_sub (((q s₁ hz).2.2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
        (((q t₁ hz).2.2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have yy : y ∈ ball y (r/2) := mem_ball_self (by positivity)
    have it := second_interpolation_at (w := v) (x := y) (A := ε*σ^2/32) (k := 2*B*(2*σ)^β) hσ hσ₁
      (fun z hz => ((q s₁ hz).2.2.sub (q t₁ hz).2.2).contDiffWithinAt) (fun z hz => ?_) (fun z hz => ?_)
    · rw [dv yy,(q s₁ yy).1,(q t₁ yy).1] at it
      refine it.trans ?_
      have : 4*(4*(ε*σ^2/32)/σ^2+2*B*(2*σ)^β) = ε/2+8*B*(2*σ)^β := by field_simp; ring
      rw [this]; linarith
    · have c {s : ℝ} (hs : s ≠ 0) (h : |s| < δ) : |quot e s w z-fderiv ℝ w z e| ≤ ε*σ^2/64 := by
        have hz' := mem_ball.mp (near hz)
        have sub : ball z (r/2) ⊆ ball x R := ball_subset_ball' (by linarith)
        exact (quot_near he hs (u₂ h) (fun u hu => (at' (sub hu)).differentiableAt (by norm_num)) (fun u hu => lip z (near' hz) u (sub hu)) M0).trans
          (u₃ h)
      have c₁ := abs_le.mp (c hs s₁)
      have c₂ := abs_le.mp (c ht t₁)
      simp only [v]
      rw [abs_le]
      constructor <;> linarith
    · have hz' : z ∈ ball y (r/2) := by rw [mem_ball,dist_eq_norm]; linarith
      have k₁ := (hB s hs (u₁ s₁)).2 z (near₂ hz') y (near₂ yy)
      have k₂ := (hB t ht (u₁ t₁)).2 z (near₂ hz') y (near₂ yy)
      have pw : ‖z-y‖^β ≤ (2*σ)^β := Real.rpow_le_rpow (norm_nonneg _) hz hβ.le
      rw [dv hz',dv yy]
      calc _ ≤ B*‖z-y‖^β+B*‖z-y‖^β := (norm_four (F := Plane →L[ℝ] Plane →L[ℝ] ℝ) _ _ _ _).trans (add_le_add k₁ k₂)
        _ ≤ B*(2*σ)^β+B*(2*σ)^β := by gcongr
        _ = _ := by ring
  obtain ⟨G,hG,dG⟩ := limit_derivative (g := fderiv ℝ w) (e := e) (x := x) (R := R) (r := r) he (by linarith) (fun y hy => df hy) cauchy
  -- the derivatives of ∂_e w
  have d₁ : ∀ y ∈ ball x r, HasFDerivAt (fun y => fderiv ℝ w y e) (D2 w y e) y := fun y hy => by
    have k := (df (rR hy)).hasFDerivAt.clm_apply (hasFDerivAt_const e y)
    refine k.congr_fderiv ?_
    have sy : ∀ a b, D2 w y a b = D2 w y b a := (at' (rR hy)).isSymmSndFDerivAt (by simp)
    ext <;> simp [sy e]
  have ev {y : Plane} (hy : y ∈ ball x r) : fderiv ℝ (fun y => fderiv ℝ w y e) =ᶠ[𝓝 y] fun z => D2 w z e := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using (d₁ z hz).fderiv
  have d₂ : ∀ y ∈ ball x r, HasFDerivAt (fderiv ℝ fun y => fderiv ℝ w y e) (G y) y := fun y hy => (dG y hy).congr_of_eventuallyEq (ev hy)
  have eG : ∀ y ∈ ball x r, D2 (fun y => fderiv ℝ w y e) y = G y := fun y hy => (d₂ y hy).fderiv
  have hol : holderOn β B (ball x r) G := by
    refine holderOn.limit hG ?_
    have small : ∀ᶠ s : ℝ in 𝓝[≠] 0, s ≠ 0 ∧ |s| < min η r := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds (0:ℝ) (lt_min hη hr))] with s h₁ h₂
      exact ⟨h₁,by simpa using h₂⟩
    filter_upwards [small] with s hs
    have b := (hB s hs.1 (hs.2.trans_le (min_le_left _ _))).mono (ball_subset_ball (by linarith : r ≤ 2*r))
    have e₁ {y : Plane} (hy : y ∈ ball x r) := (second_quot he cw (r := r) (by linarith [hs.2.trans_le (min_le_right η r)]) hy).1
    refine ⟨fun y hy => ?_,fun y hy z hz => ?_⟩
    · have := b.1 y hy
      rwa [e₁ hy] at this
    · have := b.2 y hy z hz
      rwa [e₁ hy,e₁ hz] at this
  have hol' : holderOn β B (ball x r) (D2 (fun y => fderiv ℝ w y e)) :=
    ⟨fun y hy => by rw [eG y hy]; exact hol.1 y hy,fun y hy z hz => by rw [eG y hy,eG z hz]; exact hol.2 y hy z hz⟩
  refine ⟨?_,hol',fun y hy => ?_,fun y hy => (d₁ y hy).fderiv⟩
  · have c₁ : ContDiffOn ℝ 1 (fderiv ℝ fun y => fderiv ℝ w y e) (ball x r) :=
      (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).mpr
        ⟨fun y hy => (d₂ y hy).differentiableAt.differentiableWithinAt,by simp,contDiffOn_zero.mpr (hol'.continuousOn hβ)⟩
    exact (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).mpr
      ⟨fun y hy => (d₁ y hy).differentiableAt.differentiableWithinAt,by simp,c₁⟩
  · rw [eG y hy]
    have t := hG.tendsto_at hy
    refine hasDerivAt_iff_tendsto_slope_zero.mpr (t.congr fun s => ?_)
    simp [quot]

end SteklovLean.Realization.Assembly
