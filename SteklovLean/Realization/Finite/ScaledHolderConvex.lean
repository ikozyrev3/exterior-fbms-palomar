module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SteklovLean.Realization.Finite.ScaledHolderProducts

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual point-pair Holder control from derivative bounds on a convex
original domain, with its geometric diameter bound explicitly retained. -/
theorem holderQuotient_le_of_derivative_bound (s : Set E) (hs : Convex ℝ s)
    {f : E → F} (hf : DifferentiableOn ℝ f s) {M D a : ℝ}
    (hM : 0 ≤ M) (hD : 0 < D) (ha : a ≤ 1)
    (hb : ∀ x ∈ s, ‖fderivWithin ℝ f s x‖ ≤ M)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x-f y‖ / dist x y ^ a ≤ M * D^(1-a) := by
  by_cases he : x = y
  · subst y
    simpa using mul_nonneg hM (Real.rpow_nonneg hD.le (1-a))
  have hp : 0 < dist x y := dist_pos.mpr he
  have hn : ‖f x-f y‖ ≤ M * dist x y := by
    simpa only [dist_eq_norm] using hs.norm_image_sub_le_of_norm_fderivWithin_le hf hb hy hx
  calc
    _ ≤ (M * dist x y) / dist x y ^ a :=
      div_le_div_of_nonneg_right hn (Real.rpow_pos_of_pos hp a).le
    _ = M * dist x y ^ (1-a) := by rw [Real.rpow_sub hp,Real.rpow_one,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hp.le (hd x hx y hy) (sub_nonneg.mpr ha)) hM

/-- The full original Holder seminorm bound follows from the true mean
value theorem, not a supplied Lipschitz or Holder hypothesis. -/
theorem eHolderSeminormOn_le_of_derivative_bound (s : Set E) (hs : Convex ℝ s)
    {f : E → F} (hf : DifferentiableOn ℝ f s) {M D a : ℝ}
    (hM : 0 ≤ M) (hD : 0 < D) (ha : a ≤ 1)
    (hb : ∀ x ∈ s, ‖fderivWithin ℝ f s x‖ ≤ M)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    eHolderSeminormOn s a f ≤ ENNReal.ofReal (M * D^(1-a)) := by
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  exact ENNReal.ofReal_le_ofReal
    (holderQuotient_le_of_derivative_bound s hs hf hM hD ha hb hd x.property y.property)

/-- Finiteness of EVERY jet supremum comes from the original full scaled
norm; it is not a separate boundedness premise. -/
theorem MemScaledHolder.jet_sup_lt_top {s : Set E} {k : ℕ} {a r : ℝ} {u : E → F}
    (hu : MemScaledHolder s k a r u) {j : ℕ} (hj : j ≤ k) :
    eSupNormOn s (iteratedFDerivWithin ℝ j u s) < ⊤ := by
  have hm : j ∈ Finset.range (k+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have ht : ENNReal.ofReal (r^j) * eSupNormOn s (iteratedFDerivWithin ℝ j u s) < ⊤ := by
    apply lt_of_le_of_lt _ hu.2.2.2.2
    exact (Finset.single_le_sum (fun i _ => (show 0 ≤ ENNReal.ofReal (r^i) * eSupNormOn s (iteratedFDerivWithin ℝ i u s) from zero_le)) hm).trans le_self_add
  apply lt_top_iff_ne_top.mpr
  intro he
  have hc : ENNReal.ofReal (r^j) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hu.2.2.1 _)).ne'
  rw [he,ENNReal.mul_top hc] at ht
  exact (lt_irrefl ⊤) ht

/-- All lower jet Holder seminorms are controlled by their TRUE next-jet
suprema on a convex domain. Both quantities refer to the same original jets. -/
theorem lower_jet_holder_bound (s : Set E) (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    {u : E → F} {k j : ℕ} {a D : ℝ} (hu : ContDiffOn ℝ k u s) (hj : j < k)
    (ha : a ≤ 1) (hD : 0 < D) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (hfinite : eSupNormOn s (iteratedFDerivWithin ℝ (j+1) u s) < ⊤) :
    eHolderSeminormOn s a (iteratedFDerivWithin ℝ j u s) ≤
      ENNReal.ofReal ((eSupNormOn s (iteratedFDerivWithin ℝ (j+1) u s)).toReal * D^(1-a)) := by
  apply eHolderSeminormOn_le_of_derivative_bound s hs
    (hu.differentiableOn_iteratedFDerivWithin (mod_cast hj) huq)
    ENNReal.toReal_nonneg hD ha _ hd
  intro x hx
  rw [norm_fderivWithin_iteratedFDerivWithin]
  have h := ENNReal.toReal_mono hfinite.ne
    (ofReal_norm_le_eSupNormOn s (iteratedFDerivWithin ℝ (j+1) u s) x hx)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h

/-- No extra lower-jet Holder or derivative bound is needed for original
finite C^(k,a) functions on the stated convex geometric domain. -/
theorem MemScaledHolder.lower_jet_holder_lt_top {s : Set E} {k : ℕ} {a r : ℝ} {u : E → F}
    (hu : MemScaledHolder s k a r u) (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    {D : ℝ} (hD : 0 < D) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    {j : ℕ} (hj : j < k) :
    eHolderSeminormOn s a (iteratedFDerivWithin ℝ j u s) < ⊤ := by
  exact lt_of_le_of_lt (lower_jet_holder_bound s hs huq hu.2.2.2.1 hj hu.2.1.le hD hd
    (hu.jet_sup_lt_top (Nat.succ_le_of_lt hj))) (ENNReal.ofReal_lt_top)

/-- The diameter bound used in a chart disk is derived from its actual
radius, with the original metric distance. -/
theorem closedBall_dist_le_twice_radius (p : E) {r : ℝ} {x y : E}
    (hx : x ∈ Metric.closedBall p r) (hy : y ∈ Metric.closedBall p r) :
    dist x y ≤ 2*r := by
  have hx' := Metric.mem_closedBall.mp hx
  have hy' := Metric.mem_closedBall.mp hy
  have ht := dist_triangle x p y
  rw [dist_comm p y] at ht
  linarith

theorem closedBall_uniqueDiffOn (p : E) {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (Metric.closedBall p r) :=
  uniqueDiffOn_convex (convex_closedBall p r)
    ⟨p,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)⟩


local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal closed Euclidean half-disk, retaining its straight edge. -/
def closedHalfDisk (r : ℝ) : Set Plane := Metric.closedBall 0 r ∩ {x | 0 ≤ x 0}

theorem closedHalfDisk_convex (r : ℝ) : Convex ℝ (closedHalfDisk r) :=
  (convex_closedBall 0 r).inter ((convex_Ici (0 : ℝ)).linear_preimage
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).toLinearMap)

/-- Unique differentiability includes the genuine straight boundary edge;
nonempty interior is witnessed inside the ACTUAL half-disk. -/
theorem closedHalfDisk_uniqueDiffOn {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (closedHalfDisk r) := by
  apply uniqueDiffOn_convex (closedHalfDisk_convex r)
  let q : Plane := (r/2) • EuclideanSpace.single 0 1
  have hqnorm : ‖q‖ = r/2 := by
    simp [q,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have hqcoord : q 0 = r/2 := by simp [q]
  have hopen : IsOpen {x : Plane | 0 < x 0} :=
    isOpen_lt continuous_const (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) (0 : Fin 2)).continuous
  have hsubset : Metric.ball (0 : Plane) r ∩ {x : Plane | 0 < x 0} ⊆ closedHalfDisk r := by
    intro x hx
    exact ⟨Metric.ball_subset_closedBall hx.1,le_of_lt (show 0 < x 0 from hx.2)⟩
  have hq : q ∈ Metric.ball (0 : Plane) r ∩ {x : Plane | 0 < x 0} := by
    constructor
    · rw [Metric.mem_ball,dist_zero_right,hqnorm]
      linarith
    · change 0 < q 0
      rw [hqcoord]
      exact half_pos hr
  exact ⟨q,(interior_maximal hsubset (Metric.isOpen_ball.inter hopen)) hq⟩


/-- Each ORIGINAL weighted jet supremum is a term of the full source norm. -/
theorem weighted_jet_sup_le_eScaledHolderNorm (s : Set E) (k j : ℕ) (a r : ℝ)
    (u : E → F) (hj : j ≤ k) :
    ENNReal.ofReal (r^j) * eSupNormOn s (iteratedFDerivWithin ℝ j u s) ≤
      eScaledHolderNorm s k a r u := by
  exact (Finset.single_le_sum (fun i _ => (show 0 ≤ ENNReal.ofReal (r^i) *
    eSupNormOn s (iteratedFDerivWithin ℝ i u s) from zero_le))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans le_self_add

/-- Exact cancellation of the physical scale in the lower-jet estimate. -/
theorem radius_holder_weight_identity {r : ℝ} (hr : 0 < r) (j : ℕ) (a : ℝ) :
    r^((j : ℝ)+a) * (2*r)^(1-a) = (2 : ℝ)^(1-a) * r^(j+1) := by
  rw [Real.rpow_add hr,Real.rpow_natCast,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  calc
    _ = (2 : ℝ)^(1-a) * (r^j * (r^a*r^(1-a))) := by ring
    _ = _ := by rw [← Real.rpow_add hr]; simp only [add_sub_cancel,Real.rpow_one,pow_succ]

/-- Uniform source-scaled lower-jet Holder control: the constant 2^(1-a)
is independent of the physical radius and derivative order. -/
theorem MemScaledHolder.weighted_lower_jet_holder_le {s : Set E} {k : ℕ} {a r : ℝ} {u : E → F}
    (hu : MemScaledHolder s k a r u) (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) {j : ℕ} (hj : j < k) :
    ENNReal.ofReal (r^((j : ℝ)+a)) * eHolderSeminormOn s a (iteratedFDerivWithin ℝ j u s) ≤
      ENNReal.ofReal ((2 : ℝ)^(1-a)) * eScaledHolderNorm s k a r u := by
  let S := eSupNormOn s (iteratedFDerivWithin ℝ (j+1) u s)
  have hfinite : S < ⊤ := hu.jet_sup_lt_top (Nat.succ_le_of_lt hj)
  have h := lower_jet_holder_bound s hs huq hu.2.2.2.1 hj hu.2.1.le
    (by linarith [hu.2.2.1] : 0 < 2*r) hd hfinite
  calc
    _ ≤ ENNReal.ofReal (r^((j : ℝ)+a)) * ENNReal.ofReal (S.toReal*(2*r)^(1-a)) := mul_le_mul' le_rfl h
    _ = ENNReal.ofReal ((2 : ℝ)^(1-a)) * (ENNReal.ofReal (r^(j+1)) * S) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hu.2.2.1 _).le]
      have he : r^((j : ℝ)+a) * (S.toReal*(2*r)^(1-a)) =
          (2 : ℝ)^(1-a) * (r^(j+1)*S.toReal) := by
        calc
          _ = (r^((j : ℝ)+a)*(2*r)^(1-a))*S.toReal := by ring
          _ = _ := by rw [radius_holder_weight_identity hu.2.2.1]; ring
      rw [he,ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
        ENNReal.ofReal_mul (pow_nonneg hu.2.2.1.le _),ENNReal.ofReal_toReal hfinite.ne]
    _ ≤ _ := mul_le_mul' le_rfl (weighted_jet_sup_le_eScaledHolderNorm s k (j+1) a r u (Nat.succ_le_of_lt hj))


end SteklovLean.Realization.Finite.ScaledHolder


