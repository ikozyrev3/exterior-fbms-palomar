module

public import SteklovLean.Realization.Finite.ScaledHolderChartAlgebra
public import SteklovLean.Realization.Finite.ScaledHolderCompositionBound

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual radius weights of ANY exponent between zero and k+1 obey one
fixed comparison factor; both original radii remain explicit. -/
theorem radius_rpow_le {r R Λ p : ℝ} (hr : 0 < r) (hR : 0 < R) (hΛ : 1 ≤ Λ)
    (hrR : r ≤ Λ*R) (k : ℕ) (hp : 0 ≤ p) (hpk : p ≤ (k+1 : ℕ)) :
    r^p ≤ Λ^(k+1)*R^p := by
  calc
    _ ≤ (Λ*R)^p := Real.rpow_le_rpow hr.le hrR hp
    _ = Λ^p*R^p := Real.mul_rpow (zero_le_one.trans hΛ) hR.le
    _ ≤ Λ^((k+1 : ℕ) : ℝ)*R^p := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hΛ hpk) (Real.rpow_nonneg hR.le _)
    _ = _ := by rw [Real.rpow_natCast]

/-- FULL original extended norm comparison on ANY source domain, with
no geometric, regularity or supplied-jet hypothesis. -/
theorem eScaledHolderNorm_radius_le (s : Set E) (u : E → F) (k : ℕ) {a r R Λ : ℝ}
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hr : 0 < r) (hR : 0 < R) (hΛ : 1 ≤ Λ) (hrR : r ≤ Λ*R) :
    eScaledHolderNorm s k a r u ≤ ENNReal.ofReal (Λ^(k+1))*eScaledHolderNorm s k a R u := by
  have hcoef (j : ℕ) (hj : j ≤ k) : r^j ≤ Λ^(k+1)*R^j := by
    have h := radius_rpow_le hr hR hΛ hrR k (p := (j : ℝ)) (by positivity)
      (by exact_mod_cast (hj.trans (Nat.le_succ k)))
    simpa only [Real.rpow_natCast] using h
  have htop : r^((k : ℝ)+a) ≤ Λ^(k+1)*R^((k : ℝ)+a) :=
    radius_rpow_le hr hR hΛ hrR k (by positivity) (by push_cast; linarith)
  unfold eScaledHolderNorm
  rw [mul_add,Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    have hh := mul_le_mul' (ENNReal.ofReal_le_ofReal
      (hcoef j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
      (le_refl (eSupNormOn s (iteratedFDerivWithin ℝ j u s)))
    simpa only [ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hΛ) _),mul_assoc] using hh
  · have hh := mul_le_mul' (ENNReal.ofReal_le_ofReal htop)
      (le_refl (eHolderSeminormOn s a (iteratedFDerivWithin ℝ k u s)))
    simpa only [ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hΛ) _),mul_assoc] using hh

/-- The original finite class is independent of the positive norm scale;
ALL true jets and regularity still live on the SAME original domain. -/
theorem MemScaledHolder.change_radius {s : Set E} {u : E → F} {k : ℕ} {a r R : ℝ}
    (hu : MemScaledHolder s k a r u) (hR : 0 < R) : MemScaledHolder s k a R u := by
  apply (memScaledHolder_iff_components s u k a R).mpr
  exact ⟨hu.1,hu.2.1,hR,hu.2.2.2.1,fun j hj => hu.jet_sup_lt_top hj,hu.top_holder_lt_top⟩


/-- The full finite REAL norm obeys the SAME quantitative radius bound,
with every toReal finiteness obligation derived from the original class. -/
theorem scaledHolderNorm_radius_le {s : Set E} {u : E → F} {k : ℕ} {a r R Λ : ℝ}
    (hu : MemScaledHolder s k a R u) (hr : 0 < r) (hΛ : 1 ≤ Λ) (hrR : r ≤ Λ*R) :
    scaledHolderNorm s k a r u ≤ Λ^(k+1)*scaledHolderNorm s k a R u := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2.2.2.2).ne
    (eScaledHolderNorm_radius_le s u k hu.1.le hu.2.1.le hr hu.2.2.1 hΛ hrR)
  simpa only [scaledHolderNorm,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (zero_le_one.trans hΛ) _)] using h


local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Genuine all-order bilinear class when the physical NORM scale need
not equal the actual outer geometric radius of the original chart domain. -/
theorem memScaledHolder_bilinear_comparable_chart {s : Set Plane} {r R a : ℝ}
    (hc : IsChartDomain s R) (hR : 0 < R) (k : ℕ) (B : F →L[ℝ] G →L[ℝ] H)
    {f : Plane → F} {g : Plane → G} (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    MemScaledHolder s k a r (fun x => B (f x) (g x)) :=
  (memScaledHolder_bilinear_chart hc k B (hf.change_radius hR) (hg.change_radius hR)).change_radius hf.2.2.1

/-- FULL original bilinear norm bound at a scale merely COMPARABLE to the
geometric radius. The extra factor is uniform and depends only on k,Lambda. -/
theorem scaledHolderNorm_bilinear_comparable_chart_le {s : Set Plane} {r R a Λ : ℝ}
    (hc : IsChartDomain s R) (hR : 0 < R) (hΛ : 1 ≤ Λ)
    (hrR : r ≤ Λ*R) (hRr : R ≤ Λ*r) (k : ℕ) (B : F →L[ℝ] G →L[ℝ] H)
    {f : Plane → F} {g : Plane → G} (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g) :
    scaledHolderNorm s k a r (fun x => B (f x) (g x)) ≤
      (chartProductConstant k : ℝ)*‖B‖*Λ^(3*(k+1))*
        scaledHolderNorm s k a r f*scaledHolderNorm s k a r g := by
  have hfR := hf.change_radius hR
  have hgR := hg.change_radius hR
  have hprod := memScaledHolder_bilinear_chart hc k B hfR hgR
  have hF := scaledHolderNorm_radius_le hf hR hΛ hRr
  have hG := scaledHolderNorm_radius_le hg hR hΛ hRr
  have hNf := scaledHolderNorm_nonneg s k a r f
  have hNg := scaledHolderNorm_nonneg s k a r g
  have hNF := scaledHolderNorm_nonneg s k a R f
  have hNG := scaledHolderNorm_nonneg s k a R g
  have hA : 0 ≤ Λ^(k+1) := pow_nonneg (zero_le_one.trans hΛ) _
  calc
    _ ≤ Λ^(k+1)*scaledHolderNorm s k a R (fun x => B (f x) (g x)) :=
      scaledHolderNorm_radius_le hprod hf.2.2.1 hΛ hrR
    _ ≤ Λ^(k+1)*((chartProductConstant k : ℝ)*‖B‖*
        scaledHolderNorm s k a R f*scaledHolderNorm s k a R g) :=
      mul_le_mul_of_nonneg_left (scaledHolderNorm_bilinear_chart_le hc k B hfR hgR) hA
    _ ≤ Λ^(k+1)*((chartProductConstant k : ℝ)*‖B‖*
        (Λ^(k+1)*scaledHolderNorm s k a r f)*(Λ^(k+1)*scaledHolderNorm s k a r g)) := by gcongr
    _ = _ := by rw [Nat.mul_comm 3 (k+1),pow_mul]; ring


end SteklovLean.Realization.Finite.ScaledHolder


