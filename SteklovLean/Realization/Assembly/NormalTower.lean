module

public import SteklovLean.Realization.Assembly.GraphTower

@[expose] public section

/-!
# The normal derivatives

The derivatives in the direction `e=(0,1)` are known. The equation of a graph, solved for `W₁₁`, gives the derivatives in the other direction,
by induction on their order. Everything is on `V = B ∩ H`, where `H` is the plane or the closed half plane `{y₁≥0}`. The bounds depend only on
the bounds of the data.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ
local notation "Form" => Plane →L[ℝ] Plane →L[ℝ] ℝ
local notation "Dual" => Plane →L[ℝ] ℝ
local notation "Jet" => Plane × ℝ × (Plane →L[ℝ] ℝ)
local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {e x : Plane} {R : ℝ}

/-- **Mixed derivatives.** `g` is the derivative of `Q`, and `g'` is a Hölder derivative of `g` in the direction `e`. Then `g'` is the derivative
of `g e`. -/
theorem mixed_derivative [CompleteSpace F] {β K : ℝ} (hβ : 0 < β) (he : ‖e‖ = 1) {Q : Plane → F} {g g' : Plane → Plane →L[ℝ] F}
    (d : ∀ y ∈ ball x R, HasFDerivAt Q (g y) y) (dd : dirDeriv e (ball x R) g g') (h : holderOn β K (ball x R) g') :
    ∀ y ∈ ball x R, HasFDerivAt (fun z => g z e) (g' y) y := by
  intro y hy
  have K0 : 0 ≤ K := (norm_nonneg _).trans (h.1 y hy)
  obtain ⟨r,hr₁,hr₂⟩ := exists_between (mem_ball.mp hy)
  have sub : ball x r ⊆ ball x R := ball_subset_ball hr₂.le
  have hyr : y ∈ ball x r := mem_ball.mpr hr₁
  have eqf {z : Plane} (hz : z ∈ ball x R) : fderiv ℝ Q z = g z := (d z hz).fderiv
  have near {s : ℝ} (hs : s ≠ 0) (hs₁ : |s| < R-r) {z : Plane} (hz : z ∈ ball x r) :
      ‖quot e s (fderiv ℝ Q) z-g' z‖ ≤ K*|s|^β := by
    have q : quot e s (fderiv ℝ Q) z = quot e s g z := by
      unfold quot; rw [eqf (sub hz),eqf (shift_mem he hz hs₁ le_rfl)]
    have l := line_quot (φ := fun t => g (z+t • e)-t • g' z) (φ' := fun t => g' (z+t • e)-g' z) (C := K*|s|^β) hs
      (fun t ht => by
        have := (dd.at (shift_mem he hz hs₁ ht)).sub ((hasDerivAt_id t).smul_const (g' z))
        rw [one_smul] at this
        exact this) fun t ht => by
          have := h.2 _ (shift_mem he hz hs₁ ht) z (sub hz)
          rw [add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs] at this
          exact this.trans (by gcongr)
    have e₁ : s⁻¹ • (g (z+s • e)-s • g' z-(g (z+(0:ℝ) • e)-(0:ℝ) • g' z)) = quot e s g z-g' z := by
      unfold quot
      have : g' z = s⁻¹ • (s • g' z) := by rw [smul_smul,inv_mul_cancel₀ hs,one_smul]
      conv_rhs => rw [this]
      rw [← smul_sub,zero_smul,zero_smul,add_zero,sub_zero]
      congr 1; abel
    rw [e₁] at l
    rwa [q]
  have small : Tendsto (fun s : ℝ => K*|s|^β) (𝓝 0) (𝓝 0) := by
    have c : Continuous fun s : ℝ => K*|s|^β := continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr hβ.le)
    have := c.tendsto 0
    rwa [abs_zero,Real.zero_rpow hβ.ne',mul_zero] at this
  obtain ⟨G,hG,dG⟩ := limit_derivative (g := Q) (e := e) (x := x) (R := R) (r := r) he hr₂ (fun z hz => (d z hz).differentiableAt) (by
    intro ε hε
    obtain ⟨δ,hδ,k⟩ := Metric.eventually_nhds_iff.mp (small.eventually (gt_mem_nhds (by positivity : 0 < ε/2)))
    refine ⟨min δ (R-r),lt_min hδ (by linarith),fun s t hs ht s₁ t₁ z hz => ?_⟩
    have a₁ := near hs (s₁.trans_le (min_le_right _ _)) hz
    have a₂ := near ht (t₁.trans_le (min_le_right _ _)) hz
    have b₁ := k (y := s) (by simpa using s₁.trans_le (min_le_left _ _))
    have b₂ := k (y := t) (by simpa using t₁.trans_le (min_le_left _ _))
    calc _ = ‖quot e s (fderiv ℝ Q) z-g' z-(quot e t (fderiv ℝ Q) z-g' z)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ ε := by linarith)
  have eG : G y = g' y := by
    refine tendsto_nhds_unique (hG.tendsto_at hyr) ?_
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (small.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds (0:ℝ) (sub_pos.mpr hr₂))] with s h₁ h₂
    exact near h₁ (by simpa using h₂) hyr
  rw [← eG]
  refine (dG y hyr).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  rw [eqf hz]

theorem boundedJets.congr {U : Set Plane} {m : ℕ} {K : ℝ} {g h : Plane → F} (H : boundedJets U m F K g) (s : EqOn g h U) :
    boundedJets U m F K h := by
  cases m with
  | zero => exact ⟨H.1.congr fun y hy => (s hy).symm,fun y hy => by rw [← s hy]; exact H.2 y hy⟩
  | succ m =>
    obtain ⟨a,g',d,b⟩ := H
    exact ⟨fun y hy => by rw [← s hy]; exact a y hy,g',fun y hy => (d y hy).congr (fun z hz => (s hz).symm) (s hy).symm,b⟩

/-- `H` contains the lines in the direction `e` through its points. -/
def lines (e : Plane) (H : Set Plane) : Prop := ∀ y ∈ H, ∀ t : ℝ, y+t • e ∈ H

theorem lines.near {H : Set Plane} (hH : lines e H) {y : Plane} (hy : y ∈ ball x R ∩ H) : ∀ᶠ t : ℝ in 𝓝 0, y+t • e ∈ ball x R ∩ H := by
  have c : Tendsto (fun t : ℝ => y+t • e) (𝓝 0) (𝓝 y) := by
    have : Continuous fun t : ℝ => y+t • e := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [c.eventually (isOpen_ball.mem_nhds hy.1)] with t ht using ⟨ht,hH y hy.2 t⟩

theorem jet_tower_congr {H : Set Plane} (hH : lines e H) {m k : ℕ} {K : ℝ} {g h : Plane → F}
    (T : tower (jetClass m) e (ball x R ∩ H) k K g) (s : EqOn g h (ball x R ∩ H)) : tower (jetClass m) e (ball x R ∩ H) k K h := by
  cases k with
  | zero => exact boundedJets.congr T s
  | succ k =>
    obtain ⟨a,g',d,b⟩ := T
    refine ⟨boundedJets.congr a s,g',fun y hy => (d y hy).congr_of_eventuallyEq ?_,b⟩
    filter_upwards [hH.near hy] with t ht using (s ht).symm

/-- **One more derivative.** `g` is the derivative of `Q`, and its derivatives in the direction `e` are of class `C^m` on `V`. Then the
derivatives of `Q` in the direction `e` are of class `C^{m+1}`. -/
theorem jet_lift [CompleteSpace F] {β : ℝ} (hβ : 0 < β) (he : ‖e‖ = 1) {H : Set Plane} (m k : ℕ) {K K₀ : ℝ} (hK : K₀ ≤ K) :
    ∀ (Q : Plane → F) (g : Plane → Plane →L[ℝ] F),
    (∀ y ∈ ball x R, HasFDerivAt Q (g y) y) → (∀ y ∈ ball x R, ‖Q y‖ ≤ K₀) → tower (holderClass β) e (ball x R) k K₀ g → lines e H →
      tower (jetClass m) e (ball x R ∩ H) k K g → tower (jetClass (m+1)) e (ball x R ∩ H) k K Q := by
  induction k with
  | zero => exact fun Q g d b _ _ T => ⟨fun y hy => (b y hy.1).trans hK,g,fun y hy => (d y hy.1).hasFDerivWithinAt,T⟩
  | succ k ih =>
    intro Q g d b T₀ hH T
    obtain ⟨a₀,g₀,d₀,b₀⟩ := T₀
    obtain ⟨a₁,g₁,d₁,b₁⟩ := T
    have s : EqOn g₁ g₀ (ball x R ∩ H) := fun y hy => (d₁ y hy).unique (d₀ y hy.1)
    refine ⟨⟨fun y hy => (b y hy.1).trans hK,g,fun y hy => (d y hy.1).hasFDerivWithinAt,a₁⟩,fun y => g y e,
      fun y hy => (d y hy.1).hasLineDerivAt e,ih _ g₀ (mixed_derivative hβ he d d₀ b₀.base.2) (fun y hy => ?_) b₀ hH (jet_tower_congr hH b₁ s)⟩
    have := (g y).le_opNorm e
    rw [he,mul_one] at this
    exact this.trans (a₀.2.1 y hy)

theorem boundedJets_const (U : Set Plane) (m : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ}, 0 ≤ K → ∀ c : F, ‖c‖ ≤ K →
    boundedJets U m F K (fun _ => c) := by
  induction m with
  | zero => intro F _ _ K _ c hc; exact ⟨continuousOn_const,fun _ _ => hc⟩
  | succ m ih =>
    intro F _ _ K hK c hc
    exact ⟨fun _ _ => hc,fun _ => 0,fun y _ => hasFDerivWithinAt_const c y U,ih hK 0 (by rw [norm_zero]; exact hK)⟩

theorem jet_tower_id {U : Set Plane} (he : ‖e‖ = 1) {K : ℝ} (hK : 1 ≤ K) (hU : ∀ y ∈ U, ‖y‖ ≤ K) (m k : ℕ) :
    tower (jetClass m) e U k K (fun y => y) := by
  have base : (jetClass m).P U Plane K (fun y => y) := by
    cases m with
    | zero => exact ⟨continuousOn_id,hU⟩
    | succ m => exact ⟨hU,fun _ => ContinuousLinearMap.id ℝ Plane,fun y _ => hasFDerivWithinAt_id y U,
        boundedJets_const U m (by linarith) _ (ContinuousLinearMap.norm_id_le.trans hK)⟩
  have con (k : ℕ) : ∀ c : Plane, ‖c‖ ≤ K → tower (jetClass m) e U k K (fun _ => c) := by
    induction k with
    | zero => exact fun c hc => boundedJets_const U m (by linarith) c hc
    | succ k ih => exact fun c hc => ⟨boundedJets_const U m (by linarith) c hc,fun _ => 0,fun _ _ => hasDerivAt_const _ _,
        ih 0 (by rw [norm_zero]; linarith)⟩
  cases k with
  | zero => exact base
  | succ k =>
    refine ⟨base,fun _ => e,fun y _ => ?_,con k e (by linarith)⟩
    have := ((hasDerivAt_id (0:ℝ)).smul_const e).const_add y
    simpa using this
end

/-! ### The second derivative through the equation -/

/-- The form with the entry `t` at `(1,1)` and the second row `p`. -/
def rowForm (t : ℝ) (p : Dual) : Form :=
  t • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)+
    p (1,0) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)+
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ))+
    p (0,1) • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- `W₁₁` through the equation. -/
def solved (G : Jet → ℝ) (q : Jet × Dual) : ℝ :=
  (G q.1+2*q.1.2.2 (1,0)*q.1.2.2 (0,1)*q.2 (1,0)-(1+q.1.2.2 (1,0)^2)*q.2 (0,1))/(1+q.1.2.2 (0,1)^2)

theorem smooth_smul_const {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (c : F) : ContDiff ℝ ∞ fun q => f q • c := hf.smul contDiff_const

theorem solved_smooth {G : Jet → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ fun q : Jet × Dual => rowForm (solved G q) q.2 := by
  have p (u : Plane) : ContDiff ℝ ∞ fun q : Jet × Dual => q.1.2.2 u := contDiff_fst.snd.snd.clm_apply contDiff_const
  have r (u : Plane) : ContDiff ℝ ∞ fun q : Jet × Dual => q.2 u := contDiff_snd.clm_apply contDiff_const
  have s : ContDiff ℝ ∞ (solved G) :=
    (((hG.comp contDiff_fst).add (((contDiff_const.mul (p _)).mul (p _)).mul (r _))).sub ((contDiff_const.add ((p _).pow 2)).mul (r _))).div
      (contDiff_const.add ((p _).pow 2)) fun q => by positivity
  exact ((smooth_smul_const (F := Form) s _).add (smooth_smul_const (F := Form) (r _) _)).add (smooth_smul_const (F := Form) (r _) _)

theorem solved_eq {G : Jet → ℝ} {j : Jet} {B : Form} (sy : ∀ u v, B u v = B v u) (h : form (graphCoef j.2.2) B = G j) :
    rowForm (solved G (j,B (0,1))) (B (0,1)) = B := by
  have d : (1+j.2.2 (0,1)^2) ≠ 0 := by positivity
  have t : solved G (j,B (0,1)) = B (1,0) (1,0) := by
    unfold solved
    rw [div_eq_iff d,← h]
    simp only [form,graphCoef]
    rw [sy (1,0) (0,1)]
    ring
  rw [t]
  have ex (u : Plane) : u = u.1 • ((1:ℝ),(0:ℝ))+u.2 • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have e : B u v = u.1*v.1*B (1,0) (1,0)+(u.1*v.2+u.2*v.1)*B (0,1) (1,0)+u.2*v.2*B (0,1) (0,1) := by
    conv_lhs => rw [ex u,ex v]
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
    rw [sy (1,0) (0,1)]
    ring
  rw [e]
  simp only [rowForm,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_eq_mul]
  ring

/-- **All derivatives of a solution**, on `V = B ∩ H`. -/
theorem normal_tower {G : Jet → ℝ} (hG : ContDiff ℝ ∞ G) {β : ℝ} (h₀ : 0 < β) (h1 : β ≤ 1) {H : Set Plane} (hH : lines (0,1) H) (m : ℕ) :
    ∀ (k : ℕ) (K : ℝ), 0 ≤ K → ∃ K', K ≤ K' ∧ ∀ (x : Plane) (R : ℝ) (W : Plane → ℝ), R ≤ 1 → ‖x‖ ≤ K → c2On K (ball x R) W →
      graphEq G id (ball x R ∩ H) W → tower (holderClass β) (0,1) (ball x R) (k+m) K (D2 W) →
        tower (jetClass m) (0,1) (ball x R ∩ H) k K' (D2 W) := by
  have he : ‖((0:ℝ),(1:ℝ))‖ = 1 := by simp
  induction m with
  | zero =>
    intro k K hK
    exact ⟨K,le_rfl,fun x R W _ _ _ _ T => tower.change (C := holderClass β) (C' := jetClass 0) inter_subset_left (fun g hg =>
      show boundedJets _ 0 _ _ _ from ⟨(hg.2.continuousOn h₀).mono inter_subset_left,fun y hy => hg.2.1 y hy.1⟩) T⟩
  | succ m ih =>
    intro k K hK
    obtain ⟨K₁,l₁,t₁⟩ := ih (k+1) K hK
    obtain ⟨C,lC,J⟩ := jet_tower (C := 2*K) h₀ h1 hK le_rfl k
    let P := K₁+C+2
    obtain ⟨P₁,p₁,q₁⟩ := tower_prod (E := ℝ) (F := Dual) (jetClass (m+1)) k P
    obtain ⟨P₂,p₂,q₂⟩ := tower_prod (E := Plane) (F := ℝ × Dual) (jetClass (m+1)) k P₁
    obtain ⟨P₃,p₃,q₃⟩ := tower_map₂ (E := Jet) (F := Dual) (jetClass (m+1)) k _ (solved_smooth hG) P₂
    have hP : K₁ ≤ P ∧ C ≤ P ∧ K+1 ≤ P := by simp only [P]; refine ⟨?_,?_,?_⟩ <;> linarith
    refine ⟨P₃,by linarith,fun x R W hR hx cW eq T => ?_⟩
    have at' {y : Plane} (hy : y ∈ ball x R) : ContDiffAt ℝ 2 W y := cW.smooth.contDiffAt (isOpen_ball.mem_nhds hy)
    have d₁ : ∀ y ∈ ball x R, HasFDerivAt W (fderiv ℝ W y) y := fun y hy => ((at' hy).differentiableAt (by norm_num)).hasFDerivAt
    have d₂ : ∀ y ∈ ball x R, HasFDerivAt (fderiv ℝ W) (D2 W y) y := fun y hy =>
      (((at' hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have T' : tower (holderClass β) (0,1) (ball x R) (k+1+m) K (D2 W) := by rw [show k+1+m = k+(m+1) by omega]; exact T
    have low {n j : ℕ} {g : Plane → Form} (h : tower (holderClass β) (0,1) (ball x R) (j+n) K g) :
        tower (holderClass β) (0,1) (ball x R) j K g := by
      induction n with
      | zero => exact h
      | succ n ih' => exact ih' (tower.lower h)
    have T₁ := t₁ x R W hR hx cW eq T'
    have H₁ : tower (holderClass β) (0,1) (ball x R) (k+1) K (D2 W) := low T'
    -- the row `D²W e`
    have row : tower (jetClass (m+1)) (0,1) (ball x R ∩ H) k P (fun y => D2 W y (0,1)) := by
      obtain ⟨a₀,g₀,dd₀,b₀⟩ := H₁
      obtain ⟨a₁,g₁,dd₁,b₁⟩ := T₁
      have s : EqOn g₁ g₀ (ball x R ∩ H) := fun y hy => (dd₁ y hy).unique (dd₀ y hy.1)
      refine (jet_lift h₀ he m k l₁ _ g₀ (mixed_derivative h₀ he d₂ dd₀ b₀.base.2) (fun y hy => ?_) b₀ hH (jet_tower_congr hH b₁ s)).mono hP.1
      have := (D2 W y).le_opNorm (0,1)
      rw [he,mul_one] at this
      exact this.trans (cW.second y hy)
    have first : tower (jetClass (m+1)) (0,1) (ball x R ∩ H) k P (fderiv ℝ W) :=
      (jet_lift h₀ he m k l₁ _ _ d₂ cW.first H₁.lower hH T₁.lower).mono hP.1
    have value : tower (jetClass (m+1)) (0,1) (ball x R ∩ H) k P W := by
      have j := (J (0,1) x R W hR he cW (H₁.lower.mono (by linarith))).1.lower
      exact jet_lift h₀ he m k hP.2.1 _ _ d₁ (fun y hy => (cW.value y hy).trans (by linarith)) j hH
        (tower.change (C := jetClass (m+1)) (C' := jetClass m) subset_rfl (fun g hg => boundedJets.lower _ m hg) first)
    have ident : tower (jetClass (m+1)) (0,1) (ball x R ∩ H) k P (fun y => y) := by
      refine jet_tower_id he (by linarith [hP.2.2]) (fun y hy => ?_) (m+1) k
      have h₁ := mem_ball.mp hy.1
      rw [dist_eq_norm] at h₁
      have := norm_add_le (y-x) x
      rw [sub_add_cancel] at this
      linarith [hP.2.2]
    refine jet_tower_congr hH (q₃ _ _ _ _ (q₂ _ _ _ _ (ident.mono p₁) (q₁ _ _ _ _ value first)) (row.mono (p₁.trans p₂))) fun y hy => ?_
    exact solved_eq (j := (y,W y,fderiv ℝ W y)) ((at' hy.1).isSymmSndFDerivAt (by simp)) (eq y hy)


end SteklovLean.Realization.Assembly
