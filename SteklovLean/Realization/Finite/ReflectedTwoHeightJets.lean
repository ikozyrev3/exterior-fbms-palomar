module

public import SteklovLean.Realization.Finite.BoundaryPoleModeJets
public import SteklovLean.Realization.Finite.GreenReflectedSeries
public import SteklovLean.Realization.Finite.SelfForceAllOrdersBound

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Genuine mixed derivatives of a separated product, in its three
actual independent variables. No assigned jet data are used. -/
theorem separatedProduct_mixed_iteratedDeriv (m r l : ℕ) (A : ℝ)
    (f g h : ℝ → ℝ) (t s phi : ℝ) :
    iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
      (fun theta => A * f u * g v * h theta) phi) s) t =
        A * iteratedDeriv m f t * iteratedDeriv r g s * iteratedDeriv l h phi := by
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field]

/-- Sums will use the actual separated derivatives of the original modes. -/
def greenReflectedMixedTerm (m r l : ℕ) (c : ℝ) (n : ℕ) (t s phi : ℝ) : ℝ :=
  (greenModeReflection c n / (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))) *
    iteratedDeriv m (greenDecayingMode c n) t * iteratedDeriv r (greenDecayingMode c n) s *
      iteratedDeriv l (fun theta : ℝ => Real.cos ((n : ℝ) * theta)) phi

/-- These products ARE the genuine mixed derivatives of the ORIGINAL
reflected mode, in evaluation height, source height and relative angle. -/
theorem greenReflectedMode_mixed_iteratedDeriv (m r l : ℕ) (c : ℝ) (n : ℕ) (t s phi : ℝ) :
    iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
      (fun theta => greenReflectedMode c n v (u,theta)) phi) s) t =
        greenReflectedMixedTerm m r l c n t s phi := by
  have he (u v theta : ℝ) : greenReflectedMode c n v (u,theta) =
      (greenModeReflection c n / (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))) *
        greenDecayingMode c n u * greenDecayingMode c n v * Real.cos ((n : ℝ) * theta) := by
    rw [greenReflectedMode, greenReflectedCorrection_eq_product]
    dsimp only
    ring
  simp_rw [he]
  exact separatedProduct_mixed_iteratedDeriv m r l _ _ _ _ t s phi

/-- A uniform bound on the ORIGINAL reflected frequency coefficient. -/
theorem greenReflectedProductCoefficient_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    |greenModeReflection c n / (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1))| ≤ 5 := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hh := selfForceReflectionCoefficient_bound hc hc1 hn
  have he : greenModeReflection c n / (2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1)) =
      (greenModeReflection c n / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) / 2 := by
    have hnne : (n : ℝ) ≠ 0 := by linarith
    have hsqne : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hnne,hsqne]
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb : 5 / (n : ℝ) ^ 2 ≤ 5 := (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mpr (by nlinarith)
  linarith

/-- EVERY genuine mixed mode derivative has a polynomial-exponential
bound uniform in c, both heights and all angles. The loose frequency
power leaves a summable common exponential majorant at every fixed order. -/
theorem greenReflectedMixedTerm_bound (m r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, ∀ c : ℝ, 0 < c → c < 1 → ∀ n : ℕ, 2 ≤ n →
      ∀ t s phi : ℝ, 0 ≤ t → 0 ≤ s →
      |greenReflectedMixedTerm m r l c n t s phi| ≤
        C * (n : ℝ) ^ (m + r + l + 4) * Real.exp (-(n : ℝ) * (t + s - 2 * Real.artanh c)) := by
  obtain ⟨A,hA,hAbound⟩ := greenDecayingMode_iteratedDeriv_bound m
  obtain ⟨B,hB,hBbound⟩ := greenDecayingMode_iteratedDeriv_bound r
  refine ⟨5 * A * B, by positivity, ?_⟩
  intro l c hc hc1 n hn t s phi ht hs
  have hY := mul_le_mul (hAbound c n (by omega) t ht) (hBbound c n (by omega) s hs)
    (abs_nonneg _) (by positivity)
  have hYC := mul_le_mul hY (boundaryModeCosine_iteratedDeriv_bound l n phi)
    (abs_nonneg _) (by positivity)
  have htotal := mul_le_mul (greenReflectedProductCoefficient_bound hc hc1 hn) hYC
    (by positivity : 0 ≤ (|iteratedDeriv m (greenDecayingMode c n) t| *
      |iteratedDeriv r (greenDecayingMode c n) s|) *
      |iteratedDeriv l (fun theta : ℝ => Real.cos ((n : ℝ) * theta)) phi|) (by norm_num : (0 : ℝ) ≤ 5)
  unfold greenReflectedMixedTerm
  rw [abs_mul, abs_mul, abs_mul]
  calc
    _ ≤ 5 * (((A * (n : ℝ) ^ (m + 2) * Real.exp (-(n : ℝ) * (t - Real.artanh c))) *
        (B * (n : ℝ) ^ (r + 2) * Real.exp (-(n : ℝ) * (s - Real.artanh c)))) * (n : ℝ) ^ l) := by
      nlinarith [htotal]
    _ = _ := by
      rw [show -(n : ℝ) * (t + s - 2 * Real.artanh c) =
        -(n : ℝ) * (t - Real.artanh c) + -(n : ℝ) * (s - Real.artanh c) by ring, Real.exp_add]
      simp only [pow_add]
      ring

/-- A summable majorant common to BOTH original far-height tails and
ALL angles, for every fixed triple of genuine derivative orders. -/
theorem greenReflectedMixedTerm_uniform_majorant (m r l : ℕ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ c : ℝ, 0 < c → c < 1 → ∀ k : ℕ, ∀ t s phi : ℝ,
      Real.artanh c + 1 ≤ t → Real.artanh c + 1 ≤ s →
        ‖greenReflectedMixedTerm m r l c (k + 2) t s phi‖ ≤ b k := by
  obtain ⟨C,hC,hbound⟩ := greenReflectedMixedTerm_bound m r
  let N := m + r + l + 4
  let b := fun k : ℕ => C * (((k + 2 : ℕ) : ℝ) ^ N) * Real.exp (-2 * ((k + 2 : ℕ) : ℝ))
  have hq : ‖Real.exp (-2)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one N hq).mul_left C).comp_injective
    (show Function.Injective (fun k : ℕ => k + 2) from fun i j h => Nat.add_right_cancel h)
  have hb : Summable b := by
    convert hs using 1 <;> first | rfl |
      (funext k; dsimp [b, Function.comp_def];
        rw [show -2 * ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * (-2) by ring, Real.exp_nat_mul]; ring)
  refine ⟨b,hb, ?_⟩
  intro c hc hc1 k t s phi ht hs
  have ht0 : 0 ≤ t := by have ha := Real.artanh_nonneg hc.le; linarith
  have hs0 : 0 ≤ s := by have ha := Real.artanh_nonneg hc.le; linarith
  have he : Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s - 2 * Real.artanh c)) ≤
      Real.exp (-2 * ((k + 2 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 2))
      (show 0 ≤ t + s - 2 * Real.artanh c - 2 by linarith)
    nlinarith
  rw [Real.norm_eq_abs]
  exact (hbound l c hc hc1 (k + 2) (by omega) t s phi ht0 hs0).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

/-- Actual absolute summability of all the genuine mixed mode derivatives. -/
theorem greenReflectedMixedTerm_summable_norm (m r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t) (hs : Real.artanh c + 1 ≤ s) (phi : ℝ) :
    Summable (fun k : ℕ => ‖greenReflectedMixedTerm m r l c (k + 2) t s phi‖) := by
  obtain ⟨b,hb,hbound⟩ := greenReflectedMixedTerm_uniform_majorant m r l
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hbound c hc hc1 k t s phi ht hs) hb

/-- Convergent sums of actual differentiated original reflected modes. -/
def greenReflectedMixedJetSeries (m r l : ℕ) (c t s phi : ℝ) : ℝ :=
  ∑' k : ℕ, greenReflectedMixedTerm m r l c (k + 2) t s phi


/-- Actual evaluation-height derivative of each genuine mixed mode. -/
theorem greenReflectedMixedTerm_hasDerivAt_evaluation (m r l : ℕ) (c : ℝ) (n : ℕ) (t s phi : ℝ) :
    HasDerivAt (fun u => greenReflectedMixedTerm m r l c n u s phi)
      (greenReflectedMixedTerm (m + 1) r l c n t s phi) t := by
  have hd : HasDerivAt (iteratedDeriv m (greenDecayingMode c n))
      (iteratedDeriv (m + 1) (greenDecayingMode c n) t) t := by
    rw [iteratedDeriv_succ]
    exact (ContDiff.differentiable_iteratedDeriv' m ((greenDecayingMode_contDiff c n).of_le (by simp)) t).hasDerivAt
  exact ((hd.const_mul _).mul_const _).mul_const _

/-- Actual source-height derivative of each genuine mixed mode. -/
theorem greenReflectedMixedTerm_hasDerivAt_source (m r l : ℕ) (c : ℝ) (n : ℕ) (t s phi : ℝ) :
    HasDerivAt (fun v => greenReflectedMixedTerm m r l c n t v phi)
      (greenReflectedMixedTerm m (r + 1) l c n t s phi) s := by
  have hd : HasDerivAt (iteratedDeriv r (greenDecayingMode c n))
      (iteratedDeriv (r + 1) (greenDecayingMode c n) s) s := by
    rw [iteratedDeriv_succ]
    exact (ContDiff.differentiable_iteratedDeriv' r ((greenDecayingMode_contDiff c n).of_le (by simp)) s).hasDerivAt
  exact (hd.const_mul _).mul_const _

/-- Actual angular derivative of each genuine mixed mode. -/
theorem greenReflectedMixedTerm_hasDerivAt_angular (m r l : ℕ) (c : ℝ) (n : ℕ) (t s phi : ℝ) :
    HasDerivAt (greenReflectedMixedTerm m r l c n t s)
      (greenReflectedMixedTerm m r (l + 1) c n t s phi) phi := by
  have hcos : ContDiff ℝ ∞ (fun theta : ℝ => Real.cos ((n : ℝ) * theta)) := by fun_prop
  have hd : HasDerivAt (iteratedDeriv l (fun theta : ℝ => Real.cos ((n : ℝ) * theta)))
      (iteratedDeriv (l + 1) (fun theta : ℝ => Real.cos ((n : ℝ) * theta)) phi) phi := by
    rw [iteratedDeriv_succ]
    exact (ContDiff.differentiable_iteratedDeriv' l (hcos.of_le (by simp)) phi).hasDerivAt
  exact hd.const_mul _

/-- Actual derivative exchange through the series in evaluation height. -/
theorem greenReflectedMixedJetSeries_hasDerivAt_evaluation (m r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 < t) (hs : Real.artanh c + 1 ≤ s) (phi : ℝ) :
    HasDerivAt (fun u => greenReflectedMixedJetSeries m r l c u s phi)
      (greenReflectedMixedJetSeries (m + 1) r l c t s phi) t := by
  obtain ⟨b,hb,hbound⟩ := greenReflectedMixedTerm_uniform_majorant (m + 1) r l
  unfold greenReflectedMixedJetSeries
  apply hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioi (convex_Ioi (Real.artanh c + 1)).isPreconnected
    (fun k y _ => greenReflectedMixedTerm_hasDerivAt_evaluation m r l c (k + 2) y s phi) _ ht
    (Summable.of_norm (greenReflectedMixedTerm_summable_norm m r l hc hc1 ht.le hs phi)) ht
  intro k y hy
  exact hbound c hc hc1 k y s phi hy.le hs

/-- Actual derivative exchange through the series in source height. -/
theorem greenReflectedMixedJetSeries_hasDerivAt_source (m r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t) (hs : Real.artanh c + 1 < s) (phi : ℝ) :
    HasDerivAt (fun v => greenReflectedMixedJetSeries m r l c t v phi)
      (greenReflectedMixedJetSeries m (r + 1) l c t s phi) s := by
  obtain ⟨b,hb,hbound⟩ := greenReflectedMixedTerm_uniform_majorant m (r + 1) l
  unfold greenReflectedMixedJetSeries
  apply hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioi (convex_Ioi (Real.artanh c + 1)).isPreconnected
    (fun k y _ => greenReflectedMixedTerm_hasDerivAt_source m r l c (k + 2) t y phi) _ hs
    (Summable.of_norm (greenReflectedMixedTerm_summable_norm m r l hc hc1 ht hs.le phi)) hs
  intro k y hy
  exact hbound c hc hc1 k t y phi ht hy.le

/-- Actual derivative exchange through the series on the entire angular lift. -/
theorem greenReflectedMixedJetSeries_hasDerivAt_angular (m r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t) (hs : Real.artanh c + 1 ≤ s) (phi : ℝ) :
    HasDerivAt (greenReflectedMixedJetSeries m r l c t s)
      (greenReflectedMixedJetSeries m r (l + 1) c t s phi) phi := by
  obtain ⟨b,hb,hbound⟩ := greenReflectedMixedTerm_uniform_majorant m r (l + 1)
  unfold greenReflectedMixedJetSeries
  apply hasDerivAt_tsum_of_isPreconnected hb isOpen_univ isPreconnected_univ
    (fun k y _ => greenReflectedMixedTerm_hasDerivAt_angular m r l c (k + 2) t s y) _ (mem_univ phi)
    (Summable.of_norm (greenReflectedMixedTerm_summable_norm m r l hc hc1 ht hs phi)) (mem_univ phi)
  intro k y _
  exact hbound c hc hc1 k t s y ht hs

/-- Order zero is the ORIGINAL reflected series on its literal definition. -/
theorem greenReflectedMixedJetSeries_zero (c t s phi : ℝ) :
    greenReflectedMixedJetSeries 0 0 0 c t s phi = greenReflectedSeries c s (t,phi) := by
  unfold greenReflectedMixedJetSeries greenReflectedSeries
  apply tsum_congr
  intro k
  exact (greenReflectedMode_mixed_iteratedDeriv 0 0 0 c (k + 2) t s phi).symm

/-- Every angular order of the ACTUAL original reflected series. -/
theorem greenReflectedSeries_iteratedDeriv_angular (l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t) (hs : Real.artanh c + 1 ≤ s) (phi : ℝ) :
    iteratedDeriv l (fun theta => greenReflectedSeries c s (t,theta)) phi =
      greenReflectedMixedJetSeries 0 0 l c t s phi := by
  induction l generalizing phi with
  | zero => exact (greenReflectedMixedJetSeries_zero c t s phi).symm
  | succ l ih =>
    have he : iteratedDeriv l (fun theta => greenReflectedSeries c s (t,theta)) =
        greenReflectedMixedJetSeries 0 0 l c t s := funext ih
    rw [iteratedDeriv_succ, he]
    exact (greenReflectedMixedJetSeries_hasDerivAt_angular 0 0 l hc hc1 ht hs phi).deriv

/-- All genuine source-height orders after every angular order. -/
theorem greenReflectedSeries_iteratedDeriv_source_angular (r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 ≤ t) (hs : Real.artanh c + 1 < s) (phi : ℝ) :
    iteratedDeriv r (fun v => iteratedDeriv l (fun theta => greenReflectedSeries c v (t,theta)) phi) s =
      greenReflectedMixedJetSeries 0 r l c t s phi := by
  induction r generalizing s with
  | zero => exact greenReflectedSeries_iteratedDeriv_angular l hc hc1 ht hs.le phi
  | succ r ih =>
    have he : iteratedDeriv r (fun v => iteratedDeriv l (fun theta => greenReflectedSeries c v (t,theta)) phi) =ᶠ[𝓝 s]
        (fun v => greenReflectedMixedJetSeries 0 r l c t v phi) := by
      filter_upwards [Ioi_mem_nhds hs] with v hv
      exact ih hv
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (greenReflectedMixedJetSeries_hasDerivAt_source 0 r l hc hc1 ht hs phi).deriv

/-- EVERY mixed order of the WHOLE ORIGINAL reflected series, with
actual series exchange in all three variables and genuine local germs. -/
theorem greenReflectedSeries_mixed_iteratedDeriv (m r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : Real.artanh c + 1 < t) (hs : Real.artanh c + 1 < s) (phi : ℝ) :
    iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
      (fun theta => greenReflectedSeries c v (u,theta)) phi) s) t =
        greenReflectedMixedJetSeries m r l c t s phi := by
  induction m generalizing t with
  | zero => exact greenReflectedSeries_iteratedDeriv_source_angular r l hc hc1 ht.le hs phi
  | succ m ih =>
    have he : iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
        (fun theta => greenReflectedSeries c v (u,theta)) phi) s) =ᶠ[𝓝 t]
        (fun u => greenReflectedMixedJetSeries m r l c u s phi) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact ih hu
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (greenReflectedMixedJetSeries_hasDerivAt_evaluation m r l hc hc1 ht hs.le phi).deriv


/-- All genuine mixed jet sums have a derived common two-height decay.
Every frequency polynomial is absorbed by a proved summable majorant. -/
theorem greenReflectedMixedJetSeries_far_bound (m r l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 0 < c → c < 1 → ∀ t s phi : ℝ,
      Real.artanh c + 1 ≤ t → Real.artanh c + 1 ≤ s →
      |greenReflectedMixedJetSeries m r l c t s phi| ≤
        C * Real.exp (-2 * (t + s - 2 * Real.artanh c)) := by
  obtain ⟨C,hC,hbound⟩ := greenReflectedMixedTerm_bound m r
  let N := m + r + l + 4
  let b := fun k : ℕ => C * (((k + 2 : ℕ) : ℝ) ^ N) * Real.exp (-2 * (k : ℝ))
  have hq : ‖Real.exp (-2)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one N hq).mul_left C).comp_injective
    (show Function.Injective (fun k : ℕ => k + 2) from fun i j h => Nat.add_right_cancel h)
  have hb : Summable b := by
    have heq : b = (fun k : ℕ => Real.exp 4 * (C *
        ((((k + 2 : ℕ) : ℝ) ^ N) * Real.exp (-2) ^ (k + 2)))) := by
      funext k
      dsimp [b]
      rw [← Real.exp_nat_mul]
      have he : Real.exp (-2 * (k : ℝ)) = Real.exp 4 * Real.exp (((k + 2 : ℕ) : ℝ) * (-2)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [he]
      ring
    rw [heq]
    exact hs.mul_left (Real.exp 4)
  have hb0 : 0 ≤ ∑' k : ℕ, b k := tsum_nonneg (fun k => by dsimp [b]; positivity)
  refine ⟨(∑' k : ℕ, b k) + 1, by linarith, ?_⟩
  intro c hc hc1 t s phi ht hs
  have ht0 : 0 ≤ t := by have ha := Real.artanh_nonneg hc.le; linarith
  have hs0 : 0 ≤ s := by have ha := Real.artanh_nonneg hc.le; linarith
  have hS := greenReflectedMixedTerm_summable_norm m r l hc hc1 ht hs phi
  have hterm (k : ℕ) : ‖greenReflectedMixedTerm m r l c (k + 2) t s phi‖ ≤
      Real.exp (-2 * (t + s - 2 * Real.artanh c)) * b k := by
    have he : Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s - 2 * Real.artanh c)) ≤
        Real.exp (-2 * (t + s - 2 * Real.artanh c)) * Real.exp (-2 * (k : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
        (show 0 ≤ t + s - 2 * Real.artanh c - 2 by linarith)
      push_cast
      nlinarith
    rw [Real.norm_eq_abs]
    calc
      _ ≤ C * (((k + 2 : ℕ) : ℝ) ^ N) *
          Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s - 2 * Real.artanh c)) :=
        hbound l c hc hc1 (k + 2) (by omega) t s phi ht0 hs0
      _ ≤ C * (((k + 2 : ℕ) : ℝ) ^ N) *
          (Real.exp (-2 * (t + s - 2 * Real.artanh c)) * Real.exp (-2 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by dsimp [b]; ring
  unfold greenReflectedMixedJetSeries
  calc
    _ ≤ ∑' k : ℕ, ‖greenReflectedMixedTerm m r l c (k + 2) t s phi‖ := norm_tsum_le_tsum_norm hS
    _ ≤ ∑' k : ℕ, Real.exp (-2 * (t + s - 2 * Real.artanh c)) * b k :=
      hS.tsum_le_tsum hterm (hb.mul_left _)
    _ = Real.exp (-2 * (t + s - 2 * Real.artanh c)) * (∑' k : ℕ, b k) := tsum_mul_left
    _ ≤ _ := by nlinarith [Real.exp_pos (-2 * (t + s - 2 * Real.artanh c))]

/-- Actual transport of THREE genuine derivative variables under a
simultaneous translation of the two height coordinates. -/
theorem twoHeightTranslation_mixed_iteratedDeriv (m r l : ℕ) (f : ℝ → ℝ → ℝ → ℝ)
    (a x xp phi : ℝ) :
    iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
      (fun theta => f (a + u) (a + v) theta) phi) xp) x =
      iteratedDeriv m (fun t => iteratedDeriv r (fun s => iteratedDeriv l
        (f t s) phi) (a + xp)) (a + x) := by
  have hi (u : ℝ) : iteratedDeriv r (fun v => iteratedDeriv l
      (fun theta => f (a + u) (a + v) theta) phi) xp =
        iteratedDeriv r (fun s => iteratedDeriv l (f (a + u) s) phi) (a + xp) :=
    congrFun (iteratedDeriv_comp_const_add r (fun s => iteratedDeriv l (f (a + u) s) phi) a) xp
  simp_rw [hi]
  exact congrFun (iteratedDeriv_comp_const_add m
    (fun t => iteratedDeriv r (fun s => iteratedDeriv l (f t s) phi) (a + xp)) a) x

/-- The ACTUAL whole reflected series has O(d^40) decay at EVERY fixed
mixed evaluation-height, source-height and angular order, in the literal
moving coordinates of the source, uniformly on both bounded offsets. -/
theorem greenReflectedSeries_mixed_critical_eventually_uniform_bound (m r l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x xp phi : ℝ, |x| ≤ M → |xp| ≤ M →
      |iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
        (fun theta => greenReflectedSeries (realizationCriticalParameter d)
          (realizationCriticalHeight d + v) (realizationCriticalHeight d + u,theta)) phi) xp) x| ≤
            (C * Real.exp (4 * M)) * d ^ (40 : ℕ) := by
  obtain ⟨C,hC,hbound⟩ := greenReflectedMixedJetSeries_far_bound m r l
  refine ⟨C,hC, ?_⟩
  intro M hM
  obtain ⟨A,hA,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  filter_upwards [hgeometry M hM, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d hdom hd0 hdhalf
  intro x xp phi hx hxp
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd0,by linarith⟩)
  rw [twoHeightTranslation_mixed_iteratedDeriv m r l
    (fun t s theta => greenReflectedSeries (realizationCriticalParameter d) s (t,theta)),
    greenReflectedSeries_mixed_iteratedDeriv m r l hc.1 hc.2 (hdom x hx).1 (hdom xp hxp).1 phi]
  have hh := hbound _ hc.1 hc.2 _ _ phi (hdom x hx).1.le (hdom xp hxp).1.le
  have hscale : Real.exp (-2 * (realizationCriticalHeight d + x + (realizationCriticalHeight d + xp) -
      2 * Real.artanh (realizationCriticalParameter d))) = d ^ (40 : ℕ) * Real.exp (-2 * (x + xp)) := by
    have he : -2 * (realizationCriticalHeight d + x + (realizationCriticalHeight d + xp) -
        2 * Real.artanh (realizationCriticalParameter d)) =
      -2 * (realizationCriticalHeight d + x - Real.artanh (realizationCriticalParameter d)) +
      -2 * (realizationCriticalHeight d + xp - Real.artanh (realizationCriticalParameter d)) := by ring
    rw [he, Real.exp_add, realizationCriticalHeight_exp_shift hd0 x, realizationCriticalHeight_exp_shift hd0 xp,
      show (40 : ℕ) = 20 + 20 by norm_num, pow_add,
      show -2 * (x + xp) = -2 * x + -2 * xp by ring, Real.exp_add]
    ring
  rw [hscale] at hh
  have hexp : Real.exp (-2 * (x + xp)) ≤ Real.exp (4 * M) :=
    Real.exp_le_exp.mpr (by have h1 := (abs_le.mp hx).1; have h2 := (abs_le.mp hxp).1; linarith)
  calc
    _ ≤ C * (d ^ (40 : ℕ) * Real.exp (-2 * (x + xp))) := hh
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hexp (pow_nonneg (show (0 : ℝ) ≤ d from le_of_lt hd0) 40)]

/-- All mixed orders of the ORIGINAL reflected contribution satisfy the
uniform source rate on arbitrary separate compact offset sets and ALL angles. -/
theorem greenReflectedSeries_mixed_critical_compact_bound (m r l : ℕ) {K L : Set ℝ}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ xp ∈ L, ∀ phi : ℝ,
      |iteratedDeriv m (fun u => iteratedDeriv r (fun v => iteratedDeriv l
        (fun theta => greenReflectedSeries (realizationCriticalParameter d)
          (realizationCriticalHeight d + v) (realizationCriticalHeight d + u,theta)) phi) xp) x| ≤
            C * d ^ (40 : ℕ) := by
  obtain ⟨M,hM⟩ := hK.bddAbove_image continuous_abs.continuousOn
  obtain ⟨N,hN⟩ := hL.bddAbove_image continuous_abs.continuousOn
  let B := max (max M N) 0
  obtain ⟨C,hC,hbound⟩ := greenReflectedSeries_mixed_critical_eventually_uniform_bound m r l
  refine ⟨C * Real.exp (4 * B), by positivity, ?_⟩
  filter_upwards [hbound B (le_max_right _ _)] with d hd
  intro x hx xp hxp phi
  have hxb : |x| ≤ B := (hM (mem_image_of_mem abs hx)).trans ((le_max_left M N).trans (le_max_left (max M N) 0))
  have hxpb : |xp| ≤ B := (hN (mem_image_of_mem abs hxp)).trans ((le_max_right M N).trans (le_max_left (max M N) 0))
  exact hd x xp phi hxb hxpb


end SteklovLean.Realization.Finite


