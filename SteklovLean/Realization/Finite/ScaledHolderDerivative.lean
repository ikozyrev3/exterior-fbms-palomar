module

public import SteklovLean.Realization.Finite.ScaledHolderBilinear
public import SteklovLean.Realization.Finite.ScaledHolderConvex

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact supremum equality for the actual derivative jets at EVERY order. -/
theorem eSupNormOn_derivative_jet (s : Set E) (hs : UniqueDiffOn ℝ s) (u : E → F) (j : ℕ) :
    eSupNormOn s (iteratedFDerivWithin ℝ j (_root_.fderivWithin ℝ u s) s) =
      eSupNormOn s (iteratedFDerivWithin ℝ (j+1) u s) := by
  unfold eSupNormOn
  apply iSup_congr
  intro x
  rw [norm_iteratedFDerivWithin_fderivWithin hs x.property]

/-- Full Holder increments of derivative jets equal those of the genuine
next original jet, by the actual isometric currying equivalence. -/
theorem eHolderSeminormOn_derivative_jet (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) (j : ℕ) (a : ℝ) :
    eHolderSeminormOn s a (iteratedFDerivWithin ℝ j (_root_.fderivWithin ℝ u s) s) =
      eHolderSeminormOn s a (iteratedFDerivWithin ℝ (j+1) u s) := by
  unfold eHolderSeminormOn
  apply iSup_congr
  intro x
  apply iSup_congr
  intro y
  rw [← dist_eq_norm,← dist_eq_norm,
    iteratedFDerivWithin_succ_eq_comp_right hs x.property,
    iteratedFDerivWithin_succ_eq_comp_right hs y.property]
  simp only [Function.comp_apply,LinearIsometryEquiv.dist_map]

/-- EXACT all-order source recursion with the physical r weight retained:
full (k+1,a;r) norm = original supremum + r times derivative (k,a;r) norm. -/
theorem eScaledHolderNorm_succ (s : Set E) (hs : UniqueDiffOn ℝ s) (u : E → F)
    (k : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    eScaledHolderNorm s (k+1) a r u =
      eSupNormOn s u + ENNReal.ofReal r * eScaledHolderNorm s k a r (_root_.fderivWithin ℝ u s) := by
  have hw (j : ℕ) :
      ENNReal.ofReal (r^(j+1)) * eSupNormOn s (iteratedFDerivWithin ℝ (j+1) u s) =
        ENNReal.ofReal r * (ENNReal.ofReal (r^j) *
          eSupNormOn s (iteratedFDerivWithin ℝ j (_root_.fderivWithin ℝ u s) s)) := by
    rw [eSupNormOn_derivative_jet s hs u j,pow_succ,ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    ring
  have hsum :
      (∑ j ∈ Finset.range (k+1+1), ENNReal.ofReal (r^j) * eSupNormOn s (iteratedFDerivWithin ℝ j u s)) =
        eSupNormOn s u + ENNReal.ofReal r *
          ∑ j ∈ Finset.range (k+1), ENNReal.ofReal (r^j) *
            eSupNormOn s (iteratedFDerivWithin ℝ j (_root_.fderivWithin ℝ u s) s) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero,ENNReal.ofReal_one,one_mul,eSupNormOn_jet_zero]
    simp_rw [hw]
    rw [← Finset.mul_sum,add_comm]
  have hp : r^(((k+1 : ℕ) : ℝ)+a) = r * r^((k : ℝ)+a) := by
    rw [show (((k+1 : ℕ) : ℝ)+a) = 1+((k : ℝ)+a) by push_cast; ring,
      Real.rpow_add hr,Real.rpow_one]
  have htop : ENNReal.ofReal (r^(((k+1 : ℕ) : ℝ)+a)) *
      eHolderSeminormOn s a (iteratedFDerivWithin ℝ (k+1) u s) =
        ENNReal.ofReal r * (ENNReal.ofReal (r^((k : ℝ)+a)) *
          eHolderSeminormOn s a (iteratedFDerivWithin ℝ k (_root_.fderivWithin ℝ u s) s)) := by
    rw [eHolderSeminormOn_derivative_jet s hs u k a,hp,ENNReal.ofReal_mul hr.le,mul_assoc]
  unfold eScaledHolderNorm
  rw [hsum,htop,mul_add,add_assoc]

/-- Actual differentiation maps the original finite (k+1,a;r) class into
the original finite (k,a;r) class, including straight-boundary derivatives. -/
theorem MemScaledHolder.fderivWithin {s : Set E} (hs : UniqueDiffOn ℝ s)
    {u : E → F} {k : ℕ} {a r : ℝ} (hu : MemScaledHolder s (k+1) a r u) :
    MemScaledHolder s k a r (_root_.fderivWithin ℝ u s) := by
  refine ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1.fderivWithin hs (by norm_num),?_⟩
  have hnorm := hu.2.2.2.2
  rw [eScaledHolderNorm_succ s hs u k a hu.2.2.1] at hnorm
  have ht := (ENNReal.add_lt_top.mp hnorm).2
  apply lt_top_iff_ne_top.mpr
  intro he
  rw [he,ENNReal.mul_top ((ENNReal.ofReal_pos.mpr hu.2.2.1).ne')] at ht
  exact (lt_irrefl ⊤) ht

/-- A two-way characterization of the ENTIRE finite source class using
actual derivative regularity, actual supremum and actual derivative class. -/
theorem memScaledHolder_succ_iff (s : Set E) (hs : UniqueDiffOn ℝ s) (u : E → F)
    (k : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    MemScaledHolder s (k+1) a r u ↔
      DifferentiableOn ℝ u s ∧ eSupNormOn s u < ⊤ ∧
        MemScaledHolder s k a r (_root_.fderivWithin ℝ u s) := by
  constructor
  · intro hu
    refine ⟨hu.2.2.2.1.differentiableOn (by norm_num),?_,hu.fderivWithin hs⟩
    simpa only [eSupNormOn_jet_zero] using hu.jet_sup_lt_top (Nat.zero_le (k+1))
  · rintro ⟨hd,hSup,hDu⟩
    refine ⟨hDu.1,hDu.2.1,hr,?_,?_⟩
    · have hh : ContDiffOn ℝ ((k : ℕ∞ω)+1) u s :=
        (contDiffOn_succ_iff_fderivWithin hs).mpr ⟨hd,by simp,hDu.2.2.2.1⟩
      simpa only [Nat.cast_add,Nat.cast_one] using hh
    · rw [eScaledHolderNorm_succ s hs u k a hr]
      exact ENNReal.add_lt_top.mpr ⟨hSup,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDu.2.2.2.2⟩

/-- The same EXACT source recursion for finite real-valued norms; every
finiteness needed by toReal is derived from the original class. -/
theorem scaledHolderNorm_succ (s : Set E) (hs : UniqueDiffOn ℝ s)
    {u : E → F} {k : ℕ} {a r : ℝ} (hu : MemScaledHolder s (k+1) a r u) :
    scaledHolderNorm s (k+1) a r u = (eSupNormOn s u).toReal +
      r * scaledHolderNorm s k a r (_root_.fderivWithin ℝ u s) := by
  have hSup : eSupNormOn s u < ⊤ := by
    simpa only [eSupNormOn_jet_zero] using hu.jet_sup_lt_top (Nat.zero_le (k+1))
  have hDu := hu.fderivWithin hs
  unfold scaledHolderNorm
  rw [eScaledHolderNorm_succ s hs u k a hu.2.2.1,
    ENNReal.toReal_add hSup.ne (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDu.2.2.2.2).ne,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hu.2.2.1.le]

/-- Physical-radius derivative estimate, uniform in all positive scales. -/
theorem MemScaledHolder.scaled_derivative_le {s : Set E} (hs : UniqueDiffOn ℝ s)
    {u : E → F} {k : ℕ} {a r : ℝ} (hu : MemScaledHolder s (k+1) a r u) :
    r * scaledHolderNorm s k a r (_root_.fderivWithin ℝ u s) ≤ scaledHolderNorm s (k+1) a r u := by
  rw [scaledHolderNorm_succ s hs hu]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- Finiteness of the ORIGINAL full norm is equivalent to finiteness of
its actual jet suprema and highest-jet Holder seminorm, with all source
regularity and alpha/r restrictions retained. -/
theorem memScaledHolder_iff_components (s : Set E) (u : E → F) (k : ℕ) (a r : ℝ) :
    MemScaledHolder s k a r u ↔
      0 < a ∧ a < 1 ∧ 0 < r ∧ ContDiffOn ℝ k u s ∧
      (∀ j ≤ k, eSupNormOn s (iteratedFDerivWithin ℝ j u s) < ⊤) ∧
      eHolderSeminormOn s a (iteratedFDerivWithin ℝ k u s) < ⊤ := by
  constructor
  · intro hu
    exact ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1,fun _ hj => hu.jet_sup_lt_top hj,hu.top_holder_lt_top⟩
  · rintro ⟨ha,ha1,hr,hc,hjets,hholder⟩
    refine ⟨ha,ha1,hr,hc,?_⟩
    unfold eScaledHolderNorm
    apply ENNReal.add_lt_top.mpr
    constructor
    · apply ENNReal.sum_lt_top.mpr
      intro j hj
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hjets j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hholder

/-- Dropping derivative order on an actual convex domain requires no
extra lower-jet Holder hypothesis; it comes from the proved geometry. -/
theorem MemScaledHolder.of_order_le {s : Set E} {u : E → F} {k m : ℕ} {a r D : ℝ}
    (hu : MemScaledHolder s k a r u) (hm : m ≤ k) (hs : Convex ℝ s)
    (huq : UniqueDiffOn ℝ s) (hD : 0 < D) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    MemScaledHolder s m a r u := by
  apply (memScaledHolder_iff_components s u m a r).mpr
  refine ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1.of_le (by exact_mod_cast hm),?_,?_⟩
  · intro j hj
    exact hu.jet_sup_lt_top (hj.trans hm)
  · by_cases he : m = k
    · subst m
      exact hu.top_holder_lt_top
    · have hlt : m < k := by omega
      exact hu.lower_jet_holder_lt_top hs huq hD hd hlt

/-- The whole finite class is closed under addition at EVERY order, using
actual jet addition and original same-domain supremum/Holder estimates. -/
theorem MemScaledHolder.add {s : Set E} {f g : E → F} {k : ℕ} {a r : ℝ}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g)
    (hs : UniqueDiffOn ℝ s) : MemScaledHolder s k a r (fun x => f x+g x) := by
  have he (j : ℕ) (hj : j ≤ k) : EqOn
      (iteratedFDerivWithin ℝ j (fun x => f x+g x) s)
      (fun x => iteratedFDerivWithin ℝ j f s x + iteratedFDerivWithin ℝ j g s x) s := by
    intro x hx
    exact iteratedFDerivWithin_add_apply
      ((hf.2.2.2.1.of_le (by exact_mod_cast hj)) x hx)
      ((hg.2.2.2.1.of_le (by exact_mod_cast hj)) x hx) hs hx
  apply (memScaledHolder_iff_components s _ k a r).mpr
  refine ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1.add hg.2.2.2.1,?_,?_⟩
  · intro j hj
    rw [eSupNormOn_congr s (he j hj)]
    exact lt_of_le_of_lt (eSupNormOn_add_le s _ _)
      (ENNReal.add_lt_top.mpr ⟨hf.jet_sup_lt_top hj,hg.jet_sup_lt_top hj⟩)
  · rw [eHolderSeminormOn_congr s a (he k (le_refl k))]
    exact lt_of_le_of_lt (eHolderSeminormOn_add_le s a _ _)
      (ENNReal.add_lt_top.mpr ⟨hf.top_holder_lt_top,hg.top_holder_lt_top⟩)

end SteklovLean.Realization.Finite.ScaledHolder


