module

public import SteklovLean.Realization.Finite.AngularFourierDerivatives

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Pair of actual positive-frequency cosine and sine terms. -/
def angularFourierPairedTerm (f : ℝ × ℝ → ℝ) (n : ℕ) (t θ : ℝ) : ℝ :=
  angularFourierCoefficient f (some (false, n)) t * Real.cos (((n + 1 : ℕ) : ℝ) * θ) +
    angularFourierCoefficient f (some (true, n)) t * Real.sin (((n + 1 : ℕ) : ℝ) * θ)

/-- The actual constructed partial sum is the mean plus paired modes. -/
theorem angularFourierPartialSum_eq_paired (f : ℝ × ℝ → ℝ) (N : ℕ) (t θ : ℝ) :
    angularFourierPartialSum f N t θ = angularFourierCoefficient f none t +
      ∑ n ∈ Finset.range N, angularFourierPairedTerm f n t θ := by
  have hnone : Disjoint ({none} : Finset (Option (Bool × ℕ)))
      ((Finset.range N).image (fun n => some (false, n)) ∪
        (Finset.range N).image (fun n => some (true, n))) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' : x = none := Finset.mem_singleton.mp hx
    subst x
    simp only [Finset.mem_union, Finset.mem_image, Option.some_ne_none, and_false, exists_false, or_self] at hy
  have hcs : Disjoint ((Finset.range N).image (fun n => some (false, n)))
      ((Finset.range N).image (fun n => some (true, n))) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨n, hn, he⟩
    simp at he
  unfold angularFourierPartialSum finiteCylinderTest angularFourierModes
  rw [Finset.sum_union hnone, Finset.sum_singleton, Finset.sum_union hcs,
    Finset.sum_image (by intro a ha b hb h; simpa using h),
    Finset.sum_image (by intro a ha b hb h; simpa using h)]
  simp only [id_eq, cylinderSeparatedTest, angularFourierPairedTerm, Finset.sum_add_distrib]

/-- Reconstructed series from ACTUAL coefficient integrals. Identification
with the original periodic test is a separate theorem still required. -/
def angularFourierReconstruction (f : ℝ × ℝ → ℝ) (t θ : ℝ) : ℝ :=
  angularFourierCoefficient f none t + ∑' n : ℕ, angularFourierPairedTerm f n t θ

/-- A common summable bound controls paired terms on every radial strip,
UNIFORMLY for all real angular representatives. -/
theorem angularFourierPairedTerm_uniform_bound {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ Summable (fun n : ℕ => 2 * M / (((n + 1 : ℕ) : ℝ) ^ 4)) ∧
      ∀ n : ℕ, ∀ t ∈ Icc a b, ∀ θ : ℝ,
        |angularFourierPairedTerm f n t θ| ≤ 2 * M / (((n + 1 : ℕ) : ℝ) ^ 4) := by
  obtain ⟨M, hM0, hM⟩ := angularFourierCoefficient_uniform_fourth_decay hf hp a b
  have hP : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 4) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)
  have hb0 : Summable (fun n : ℕ => 2 * M / (n : ℝ) ^ 4) := by
    simpa only [mul_one_div] using hP.mul_left (2 * M)
  refine ⟨M, hM0, hb0.comp_injective Nat.succ_injective, ?_⟩
  intro n t ht θ
  have hc := hM t ht false n
  have hs := hM t ht true n
  have hcos : |angularFourierCoefficient f (some (false, n)) t * Real.cos (((n + 1 : ℕ) : ℝ) * θ)| ≤
      |angularFourierCoefficient f (some (false, n)) t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsin : |angularFourierCoefficient f (some (true, n)) t * Real.sin (((n + 1 : ℕ) : ℝ) * θ)| ≤
      |angularFourierCoefficient f (some (true, n)) t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hsum := add_le_add (hcos.trans hc) (hsin.trans hs)
  exact (abs_add_le _ _).trans (hsum.trans_eq (by ring))

/-- The ACTUAL partial sums converge uniformly on a full radial strip to
the ACTUAL absolutely convergent reconstruction. No identification of the
reconstruction with the original function is assumed. -/
theorem angularFourierPartialSum_uniform_reconstruction {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (a b : ℝ) :
    TendstoUniformlyOn (fun N (x : ℝ × ℝ) => angularFourierPartialSum f N x.1 x.2)
      (fun x : ℝ × ℝ => angularFourierReconstruction f x.1 x.2) atTop
      {x : ℝ × ℝ | x.1 ∈ Icc a b} := by
  obtain ⟨M, hM0, hMs, hMb⟩ := angularFourierPairedTerm_uniform_bound hf hp a b
  have hlim : TendstoUniformlyOn (fun N (x : ℝ × ℝ) => ∑ n ∈ Finset.range N, angularFourierPairedTerm f n x.1 x.2)
      (fun x : ℝ × ℝ => ∑' n : ℕ, angularFourierPairedTerm f n x.1 x.2) atTop
      {x : ℝ × ℝ | x.1 ∈ Icc a b} :=
    tendstoUniformlyOn_tsum_nat hMs (fun n x hx => hMb n x.1 hx x.2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) ε hε] with N hN
  intro x hx
  rw [angularFourierPartialSum_eq_paired]
  change dist (angularFourierCoefficient f none x.1 + ∑' n : ℕ, angularFourierPairedTerm f n x.1 x.2)
    (angularFourierCoefficient f none x.1 + ∑ n ∈ Finset.range N, angularFourierPairedTerm f n x.1 x.2) < ε
  rw [dist_add_left]
  exact hN x hx


theorem radialPartial_periodic {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) :
    ∀ t, Function.Periodic (fun θ => radialPartial f (t, θ)) (2 * Real.pi) := by
  intro t θ
  have he : (fun r : ℝ => f (r, θ + 2 * Real.pi)) = fun r : ℝ => f (r, θ) :=
    funext (fun r => hp r θ)
  have hd := congrArg (fun g : ℝ → ℝ => deriv g t) he
  rw [(radialPartial_hasDerivAt hf t (θ + 2 * Real.pi)).deriv,
    (radialPartial_hasDerivAt hf t θ).deriv] at hd
  exact hd

/-- Actual angular differentiation of a mode commutes with the actual
coefficient construction, including the mean. -/
theorem angularFourierSeparated_angular_second {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (kind : Option (Bool × ℕ)) (t θ : ℝ) :
    deriv (deriv (fun φ => cylinderSeparatedTest (angularFourierCoefficient f kind) kind t φ)) θ =
      cylinderSeparatedTest (angularFourierCoefficient (angularPartial (angularPartial f)) kind) kind t θ := by
  cases kind with
  | none =>
    simp only [cylinderSeparatedTest, deriv_const', deriv_const, angularFourierCoefficient_angular_second hf hp,
      angularFourierFrequency, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_mul]
  | some kind =>
    rcases kind with ⟨b, n⟩
    cases b
    · dsimp only [cylinderSeparatedTest]
      rw [deriv_const_mul_field', deriv_const_mul_field, scaled_cosine_second_deriv,
        angularFourierCoefficient_angular_second hf hp]
      dsimp only [angularFourierFrequency]
      ring
    · dsimp only [cylinderSeparatedTest]
      rw [deriv_const_mul_field', deriv_const_mul_field, scaled_sine_second_deriv,
        angularFourierCoefficient_angular_second hf hp]
      dsimp only [angularFourierFrequency]
      ring

theorem angularFourierSeparated_radial_second {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (kind : Option (Bool × ℕ)) (t θ : ℝ) :
    deriv (deriv (fun r => cylinderSeparatedTest (angularFourierCoefficient f kind) kind r θ)) t =
      cylinderSeparatedTest (angularFourierCoefficient (radialPartial (radialPartial f)) kind) kind t θ := by
  cases kind with
  | none => exact congrFun (angularFourierCoefficient_second_deriv hf none) t
  | some kind =>
    rcases kind with ⟨b, n⟩
    cases b <;>
      dsimp only [cylinderSeparatedTest] <;>
      rw [deriv_mul_const_field', deriv_mul_const_field, angularFourierCoefficient_second_deriv hf]

/-- Pure angular second derivatives of the ACTUAL finite sums are exactly
the ACTUAL finite sums of the original test's angular second derivative. -/
theorem angularFourierPartialSum_angular_second {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (N : ℕ) (t θ : ℝ) :
    deriv (deriv (fun φ => angularFourierPartialSum f N t φ)) θ =
      angularFourierPartialSum (angularPartial (angularPartial f)) N t θ := by
  unfold angularFourierPartialSum finiteCylinderTest
  simp only [id_eq]
  rw [second_deriv_finset_sum (angularFourierModes N) _
    (fun kind _ => cylinderSeparatedTest_angular_smooth _ kind t)]
  exact Finset.sum_congr rfl (fun kind _ => angularFourierSeparated_angular_second hf hp kind t θ)

theorem angularFourierPartialSum_radial_second {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (N : ℕ) (t θ : ℝ) :
    deriv (deriv (fun r => angularFourierPartialSum f N r θ)) t =
      angularFourierPartialSum (radialPartial (radialPartial f)) N t θ := by
  unfold angularFourierPartialSum finiteCylinderTest
  simp only [id_eq]
  rw [second_deriv_finset_sum (angularFourierModes N) _
    (fun kind _ => cylinderSeparatedTest_radial_smooth (angularFourierCoefficient_contDiff hf kind) kind θ)]
  exact Finset.sum_congr rfl (fun kind _ => angularFourierSeparated_radial_second hf kind t θ)

/-- Uniform convergence of ACTUAL angular second derivatives to the
reconstruction of the actual angular second derivative. -/
theorem angularFourierPartialSum_angular_second_uniform {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (a b : ℝ) :
    TendstoUniformlyOn (fun N (x : ℝ × ℝ) => deriv (deriv (fun θ => angularFourierPartialSum f N x.1 θ)) x.2)
      (fun x : ℝ × ℝ => angularFourierReconstruction (angularPartial (angularPartial f)) x.1 x.2) atTop
      {x : ℝ × ℝ | x.1 ∈ Icc a b} := by
  have hd := angularPartial_contDiff hf
  have hp1 := angularPartial_periodic hf hp
  have hlim := angularFourierPartialSum_uniform_reconstruction (angularPartial_contDiff hd)
    (angularPartial_periodic hd hp1) a b
  simpa only [angularFourierPartialSum_angular_second hf hp] using hlim

/-- Uniform convergence of ACTUAL radial second derivatives to the
reconstruction of the actual radial second derivative. -/
theorem angularFourierPartialSum_radial_second_uniform {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi)) (a b : ℝ) :
    TendstoUniformlyOn (fun N (x : ℝ × ℝ) => deriv (deriv (fun t => angularFourierPartialSum f N t x.2)) x.1)
      (fun x : ℝ × ℝ => angularFourierReconstruction (radialPartial (radialPartial f)) x.1 x.2) atTop
      {x : ℝ × ℝ | x.1 ∈ Icc a b} := by
  have hd := radialPartial_contDiff hf
  have hp1 := radialPartial_periodic hf hp
  have hlim := angularFourierPartialSum_uniform_reconstruction (radialPartial_contDiff hd)
    (radialPartial_periodic hd hp1) a b
  simpa only [angularFourierPartialSum_radial_second hf] using hlim


end SteklovLean.Realization.Finite


