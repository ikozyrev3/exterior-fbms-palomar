module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Operator.Prod
public import SteklovLean.Realization.Assembly.EllipticTangential

@[expose] public section

/-!
# Towers of derivatives in one direction

A regularity class with bounds which is closed under pairs and smooth functions. `tower C e U k K g`: the derivatives of `g` in the direction
`e` up to the order `k` belong to the class with the bound `K`. Towers are closed under pairs and smooth functions. Two classes are used: the
Hölder functions and the functions of class `C^m` on a set.
-/

noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ

/-- A class of functions on sets with bounds, closed under pairs and smooth functions. The new bounds do not depend on the set. -/
structure RegClass where
  P : Set Plane → ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F], ℝ → (Plane → F) → Prop
  mono : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set Plane} {K K' : ℝ} {g : Plane → F}, K ≤ K' → P U F K g → P U F K' g
  prod : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (K : ℝ), ∃ K', K ≤ K' ∧ ∀ (U : Set Plane) (g : Plane → E) (h : Plane → F), P U E K g → P U F K h →
      P U (E × F) K' (fun y => (g y,h y))
  comp : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (Ψ : E → F), ContDiff ℝ ∞ Ψ → ∀ K, ∃ K', K ≤ K' ∧ ∀ (U : Set Plane) (g : Plane → E), P U E K g → P U F K' (fun y => Ψ (g y))

/-- The derivatives in the direction `e` up to the order `k` belong to the class `C`. -/
def tower (C : RegClass) (e : Plane) (U : Set Plane) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] : ℕ → ℝ → (Plane → F) → Prop
  | 0,K,g => C.P U F K g
  | k+1,K,g => C.P U F K g ∧ ∃ g', dirDeriv e U g g' ∧ tower C e U k K g'

section
variable {C : RegClass} {e : Plane} {U : Set Plane} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tower.base {k : ℕ} {K : ℝ} {g : Plane → F} (h : tower C e U k K g) : C.P U F K g := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem tower.mono {k : ℕ} {K K' : ℝ} (hK : K ≤ K') {g : Plane → F} (h : tower C e U k K g) : tower C e U k K' g := by
  induction k generalizing g with
  | zero => exact C.mono hK h
  | succ k ih =>
    obtain ⟨h₁,g',d,h₂⟩ := h
    exact ⟨C.mono hK h₁,g',d,ih h₂⟩

theorem tower.lower {k : ℕ} {K : ℝ} {g : Plane → F} (h : tower C e U (k+1) K g) : tower C e U k K g := by
  induction k generalizing g with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨h₁,g',d,h₂⟩ := h
    exact ⟨h₁,g',d,ih h₂⟩

theorem tower_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (C : RegClass) (k : ℕ) (K : ℝ) :
    ∃ K', K ≤ K' ∧ ∀ (e : Plane) (U : Set Plane) (g : Plane → E) (h : Plane → F), tower C e U k K g → tower C e U k K h → tower C e U k K' (fun y => (g y,h y)) := by
  obtain ⟨K',l,main⟩ := C.prod (E := E) (F := F) K
  refine ⟨K',l,?_⟩
  induction k with
  | zero => exact fun _ => main
  | succ k ih =>
    rintro e U g h ⟨a₁,g',d₁,a₂⟩ ⟨b₁,h',d₂,b₂⟩
    exact ⟨main _ _ _ a₁ b₁,_,fun y hy => (d₁ y hy).prodMk (d₂ y hy),ih _ _ _ _ a₂ b₂⟩

/-- **Towers and smooth functions.** -/
theorem tower_comp (C : RegClass) (k : ℕ) : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (Ψ : E → F), ContDiff ℝ ∞ Ψ → ∀ K, ∃ K', K ≤ K' ∧
      ∀ (e : Plane) (U : Set Plane) (g : Plane → E), tower C e U k K g → tower C e U k K' (fun y => Ψ (g y)) := by
  induction k with
  | zero =>
    intro E F _ _ _ _ _ _ Ψ hΨ K
    obtain ⟨K',l,h⟩ := C.comp Ψ hΨ K
    exact ⟨K',l,fun _ => h⟩
  | succ k ih =>
    intro E F _ _ _ _ _ _ Ψ hΨ K
    obtain ⟨K₀,l₀,h₀⟩ := C.comp Ψ hΨ K
    obtain ⟨K₁,l₁,h₁⟩ := tower_prod (E := E) (F := E) C k K
    have s : ContDiff ℝ ∞ fun p : E × E => fderiv ℝ Ψ p.1 p.2 :=
      ((hΨ.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_apply contDiff_snd
    obtain ⟨K₂,l₂,h₂⟩ := ih _ s K₁
    refine ⟨max K₀ K₂,l₀.trans (le_max_left _ _),fun e U g hg => ?_⟩
    obtain ⟨a,g',d,b⟩ := hg
    refine ⟨C.mono (le_max_left _ _) (h₀ U g a),fun y => fderiv ℝ Ψ (g y) (g' y),fun y hy => ?_,
      (h₂ e U _ (h₁ e U g g' (tower.lower ⟨a,g',d,b⟩) b)).mono (le_max_right _ _)⟩
    have k₁ : HasFDerivAt Ψ (fderiv ℝ Ψ (g y)) (g (y+(0:ℝ) • e)) := by
      rw [zero_smul,add_zero]; exact (hΨ.differentiable (by simp) _).hasFDerivAt
    exact k₁.comp_hasDerivAt (0:ℝ) (d y hy)

/-- A smooth function of two towers. -/
theorem tower_map₂ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (C : RegClass) (k : ℕ) (Ψ : E × F → G)
    (hΨ : ContDiff ℝ ∞ Ψ) (K : ℝ) : ∃ K', K ≤ K' ∧ ∀ (e : Plane) (U : Set Plane) (g : Plane → E) (h : Plane → F), tower C e U k K g →
      tower C e U k K h → tower C e U k K' (fun y => Ψ (g y,h y)) := by
  obtain ⟨K₁,l₁,h₁⟩ := tower_prod (E := E) (F := F) C k K
  obtain ⟨K₂,l₂,h₂⟩ := tower_comp C k Ψ hΨ K₁
  exact ⟨K₂,l₁.trans l₂,fun e U g h a b => h₂ e U _ (h₁ e U g h a b)⟩

/-- The restriction to a smaller set, for classes which allow it. -/
theorem tower.change {C C' : RegClass} {U V : Set Plane} (s : V ⊆ U) {K K' : ℝ}
    (h : ∀ g : Plane → F, C.P U F K g → C'.P V F K' g) {k : ℕ} {g : Plane → F} (hg : tower C e U k K g) : tower C' e V k K' g := by
  induction k generalizing g with
  | zero => exact h g hg
  | succ k ih =>
    obtain ⟨h₁,g',d,h₂⟩ := hg
    exact ⟨h g h₁,g',fun y hy => d y (s hy),ih h₂⟩
end

/-! ### The Hölder class -/

/-- The Hölder functions on `U`. -/
def holderClass (β : ℝ) : RegClass where
  P U F _ _ K g := 0 ≤ K ∧ holderOn β K U g
  mono h k := ⟨k.1.trans h,fun y hy => (k.2.1 y hy).trans h,fun y hy z hz => (k.2.2 y hy z hz).trans (by gcongr)⟩
  prod K := ⟨K,le_rfl,fun U g h a b => ⟨a.1,fun y hy => max_le (a.2.1 y hy) (b.2.1 y hy),fun y hy z hz =>
    max_le (a.2.2 y hy z hz) (b.2.2 y hy z hz)⟩⟩
  comp {E F} _ _ _ _ _ _ Ψ hΨ K := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) K).exists_bound_of_continuousOn hΨ.continuous.continuousOn
    obtain ⟨N,hN⟩ := (isCompact_closedBall (0:E) K).exists_bound_of_continuousOn (hΨ.continuous_fderiv (by simp)).continuousOn
    refine ⟨|K| + |M| + |N| * |K|,by linarith [le_abs_self K,abs_nonneg M,mul_nonneg (abs_nonneg N) (abs_nonneg K)],fun U g hg => ?_⟩
    have p₁ := abs_nonneg K
    have p₂ := abs_nonneg M
    have p₃ : 0 ≤ |N| * |K| := by positivity
    have m {y : Plane} (hy : y ∈ U) : g y ∈ closedBall (0:E) K := by rw [mem_closedBall_zero_iff]; exact hg.2.1 y hy
    refine ⟨by positivity,fun y hy => ?_,fun y hy z hz => ?_⟩
    · linarith [hM _ (m hy),le_abs_self M]
    · have k := (convex_closedBall (0:E) K).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Ψ) (fun u _ => hΨ.differentiable (by simp) u) hN
        (m hz) (m hy)
      have q : 0 ≤ ‖y-z‖^β := by positivity
      calc _ ≤ N*‖g y-g z‖ := k
        _ ≤ |N| * (|K| * ‖y-z‖^β) := by
          gcongr
          · exact le_abs_self N
          · exact (hg.2.2 y hy z hz).trans (by gcongr; exact le_abs_self K)
        _ = (|N| * |K|)*‖y-z‖^β := by ring
        _ ≤ _ := by gcongr; linarith

/-! ### The class `C^m` -/

/-- The derivatives on `U` up to the order `m` exist, are continuous and at most `K`. -/
def boundedJets (U : Set Plane) : ℕ → ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F], ℝ → (Plane → F) → Prop
  | 0,_,_,_,K,g => ContinuousOn g U ∧ ∀ y ∈ U, ‖g y‖ ≤ K
  | m+1,F,_,_,K,g => (∀ y ∈ U, ‖g y‖ ≤ K) ∧ ∃ g' : Plane → Plane →L[ℝ] F, (∀ y ∈ U, HasFDerivWithinAt g (g' y) U y) ∧
      boundedJets U m (Plane →L[ℝ] F) K g'

theorem boundedJets.mono' {U : Set Plane} (m : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K K' : ℝ} {g : Plane → F}, K ≤ K' →
    boundedJets U m F K g → boundedJets U m F K' g := by
  induction m with
  | zero => intro F _ _ K K' g h k; exact ⟨k.1,fun y hy => (k.2 y hy).trans h⟩
  | succ m ih =>
    intro F _ _ K K' g h k
    obtain ⟨a,g',d,b⟩ := k
    exact ⟨fun y hy => (a y hy).trans h,g',d,ih h b⟩

theorem boundedJets.lower (U : Set Plane) (m : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ} {g : Plane → F},
    boundedJets U (m+1) F K g → boundedJets U m F K g := by
  induction m with
  | zero =>
    intro F _ _ K g h
    obtain ⟨a,g',d,-⟩ := h
    exact ⟨fun y hy => (d y hy).continuousWithinAt,a⟩
  | succ m ih =>
    intro F _ _ K g h
    obtain ⟨a,g',d,b⟩ := h
    exact ⟨a,g',d,ih b⟩

/-- Pairs and smooth functions, together. -/
theorem boundedJets_closed (m : ℕ) :
    (∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
      [FiniteDimensional ℝ F] (K : ℝ), ∃ K', K ≤ K' ∧ ∀ (U : Set Plane) (g : Plane → E) (h : Plane → F), boundedJets U m E K g → boundedJets U m F K h →
        boundedJets U m (E × F) K' (fun y => (g y,h y))) ∧
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
      [FiniteDimensional ℝ F] (Ψ : E → F), ContDiff ℝ ∞ Ψ → ∀ K, ∃ K', K ≤ K' ∧ ∀ (U : Set Plane) (g : Plane → E), boundedJets U m E K g →
        boundedJets U m F K' (fun y => Ψ (g y)) := by
  have sup {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
      (Ψ : E → F) (hΨ : ContDiff ℝ ∞ Ψ) (K : ℝ) : ∃ K', K ≤ K' ∧ ∀ u : E, ‖u‖ ≤ K → ‖Ψ u‖ ≤ K' := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) K).exists_bound_of_continuousOn hΨ.continuous.continuousOn
    exact ⟨max K M,le_max_left _ _,fun u hu => (hM u (mem_closedBall_zero_iff.mpr hu)).trans (le_max_right _ _)⟩
  induction m with
  | zero =>
    refine ⟨fun K => ⟨K,le_rfl,fun U g h a b => ⟨a.1.prodMk b.1,fun y hy => max_le (a.2 y hy) (b.2 y hy)⟩⟩,fun Ψ hΨ K => ?_⟩
    obtain ⟨K',l,h⟩ := sup Ψ hΨ K
    exact ⟨K',l,fun U g hg => ⟨hΨ.continuous.comp_continuousOn hg.1,fun y hy => h _ (hg.2 y hy)⟩⟩
  | succ m ih =>
    obtain ⟨ip,ic⟩ := ih
    constructor
    · intro E F _ _ _ _ _ _ K
      obtain ⟨K₁,l₁,h₁⟩ := ip (E := Plane →L[ℝ] E) (F := Plane →L[ℝ] F) K
      have s : ContDiff ℝ ∞ fun p : (Plane →L[ℝ] E) × (Plane →L[ℝ] F) => p.1.prod p.2 :=
        (ContinuousLinearMap.prodₗᵢ ℝ : ((Plane →L[ℝ] E) × (Plane →L[ℝ] F)) ≃ₗᵢ[ℝ] (Plane →L[ℝ] E × F)).toContinuousLinearEquiv.contDiff
      obtain ⟨K₂,l₂,h₂⟩ := ic _ s K₁
      refine ⟨K₂,l₁.trans l₂,?_⟩
      rintro U g h ⟨a₁,g',d₁,a₂⟩ ⟨b₁,h',d₂,b₂⟩
      exact ⟨fun y hy => (max_le (a₁ y hy) (b₁ y hy)).trans (l₁.trans l₂),_,fun y hy => (d₁ y hy).prodMk (d₂ y hy),h₂ U _ (h₁ U _ _ a₂ b₂)⟩
    · intro E F _ _ _ _ _ _ Ψ hΨ K
      obtain ⟨K₀,l₀,h₀⟩ := sup Ψ hΨ K
      obtain ⟨K₁,l₁,h₁⟩ := ip (E := E) (F := Plane →L[ℝ] E) K
      have s : ContDiff ℝ ∞ fun p : E × (Plane →L[ℝ] E) => (fderiv ℝ Ψ p.1).comp p.2 :=
        ((hΨ.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_comp contDiff_snd
      obtain ⟨K₂,l₂,h₂⟩ := ic _ s K₁
      refine ⟨max K₀ K₂,l₀.trans (le_max_left _ _),fun U g hg => ?_⟩
      obtain ⟨a,g',d,b⟩ := hg
      exact ⟨fun y hy => (h₀ _ (a y hy)).trans (le_max_left _ _),fun y => (fderiv ℝ Ψ (g y)).comp (g' y),
        fun y hy => (hΨ.differentiable (by simp) _).hasFDerivAt.comp_hasFDerivWithinAt y (d y hy),
        (h₂ U _ (h₁ U g g' (boundedJets.lower U m ⟨a,g',d,b⟩) b)).mono' m (le_max_right _ _)⟩

/-- The functions of class `C^m` on `U` with bounds. -/
def jetClass (m : ℕ) : RegClass where
  P U F _ _ K g := boundedJets U m F K g
  mono h k := k.mono' m h
  prod K := (boundedJets_closed m).1 K
  comp Ψ hΨ K := (boundedJets_closed m).2 Ψ hΨ K

theorem boundedJets.contDiffOn {U : Set Plane} (m : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ} {g : Plane → F},
    UniqueDiffOn ℝ U → boundedJets U m F K g → ContDiffOn ℝ m g U := by
  induction m with
  | zero => intro F _ _ K g _ h; exact contDiffOn_zero.mpr h.1
  | succ m ih =>
    intro F _ _ K g u h
    obtain ⟨-,g',d,b⟩ := h
    have c := ih u b
    rw [show ((m+1:ℕ):WithTop ℕ∞) = (m:WithTop ℕ∞)+1 by push_cast; rfl]
    refine (contDiffOn_succ_iff_fderivWithin u).mpr ⟨fun y hy => (d y hy).differentiableWithinAt,by simp,?_⟩
    exact c.congr fun y hy => (d y hy).fderivWithin (u y hy)

end SteklovLean.Realization.Assembly
