module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import SteklovLean.Realization.Analytic.ChartJacobi

@[expose] public section

/-! **The first variation of the mean curvature, in terms of jets**, for lem:nonlinear. `mean a` is the trace of the second fundamental form of a chart with the jet `a`, for the normal
`ν = (X_v × X_φ)/|X_v × X_φ|`. If the jet of the chart moves with the velocity `f ν`, then `mean` has the derivative `Δ_g f + |A|² f` (`hasDerivAt_mean`). `IsNormalJet a n` lists the relations
between the jet `n` of the normal and the jet of the chart; they are the derivatives of `ν·ν = 1` and `ν·X_i = 0`. -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
set_option autoImplicit false

/-- The mean curvature `g^{ij} X_ij · ν`. -/
def mean (a : Entry → ℝ) : ℝ := i11 a * sff a 2 + 2 * (i12 a * sff a 3) + i22 a * sff a 4

/-- The scalar product and the triple product `x · (y × z)`. -/
def sp (x y : Fin 3 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2
def tp (x y z : Fin 3 → ℝ) : ℝ := x 0 * (y 1 * z 2 - y 2 * z 1) + x 1 * (y 2 * z 0 - y 0 * z 2) + x 2 * (y 0 * z 1 - y 1 * z 0)
/-- The derivative number `i + 1` of the chart. -/
def vec (a : Entry → ℝ) (i : Fin 5) (k : Fin 3) : ℝ := a (.inl (k, i))
/-- The entry `m` of the jet of the normal. -/
def nvec (n : Fin 3 → Fin 6 → ℝ) (m : Fin 6) (k : Fin 3) : ℝ := n k m

theorem dot_eq (a : Entry → ℝ) (i j : Fin 5) : dot a i j = sp (vec a i) (vec a j) := rfl
theorem trip_eq (a : Entry → ℝ) (i : Fin 5) : trip a i = tp (vec a i) (vec a 0) (vec a 1) := by
  simp only [trip, tp, vec]

/-- `n` is the jet of the unit normal of a chart with the jet `a`. -/
structure IsNormalJet (a : Entry → ℝ) (n : Fin 3 → Fin 6 → ℝ) : Prop where
  value : ∀ x, sp x (nvec n 0) = tp x (vec a 0) (vec a 1) * (Real.sqrt (gdet a))⁻¹
  n1 : sp (nvec n 1) (nvec n 0) = 0
  n2 : sp (nvec n 2) (nvec n 0) = 0
  x11 : sp (nvec n 1) (vec a 0) = -sff a 2
  x12 : sp (nvec n 1) (vec a 1) = -sff a 3
  x21 : sp (nvec n 2) (vec a 0) = -sff a 3
  x22 : sp (nvec n 2) (vec a 1) = -sff a 4
  n11 : sp (nvec n 3) (nvec n 0) = -sp (nvec n 1) (nvec n 1)
  n12 : sp (nvec n 4) (nvec n 0) = -sp (nvec n 1) (nvec n 2)
  n22 : sp (nvec n 5) (nvec n 0) = -sp (nvec n 2) (nvec n 2)

theorem sp_comm (x y : Fin 3 → ℝ) : sp x y = sp y x := by simp only [sp]; ring

/-- The expansion in the frame `y, z, y × z`, paired with a vector. -/
theorem frame_sp (x u y z : Fin 3 → ℝ) : (sp y y * sp z z - sp y z * sp y z) * sp x u =
    (sp x y * sp z z - sp x z * sp y z) * sp y u + (sp x z * sp y y - sp x y * sp y z) * sp z u + tp x y z * tp u y z := by
  simp only [sp, tp]
  ring

/-- The triple product with one tangent vector replaced by `u`. -/
theorem tp_left (x u y z : Fin 3 → ℝ) : (sp y y * sp z z - sp y z * sp y z) * tp x u z =
    (sp u y * sp z z - sp u z * sp y z) * tp x y z + tp u y z * (sp x z * sp y z - sp x y * sp z z) := by
  simp only [sp, tp]
  ring
theorem tp_right (x u y z : Fin 3 → ℝ) : (sp y y * sp z z - sp y z * sp y z) * tp x y u =
    (sp u z * sp y y - sp u y * sp y z) * tp x y z + tp u y z * (sp x y * sp y z - sp x z * sp y y) := by
  simp only [sp, tp]
  ring

theorem hasDerivAt_sp {x y : ℝ → Fin 3 → ℝ} {x' y' : Fin 3 → ℝ} {t : ℝ} (hx : ∀ k, HasDerivAt (fun s => x s k) (x' k) t) (hy : ∀ k, HasDerivAt (fun s => y s k) (y' k) t) :
    HasDerivAt (fun s => sp (x s) (y s)) (sp x' (y t) + sp (x t) y') t := by
  refine ((((hx 0).mul (hy 0)).add ((hx 1).mul (hy 1))).add ((hx 2).mul (hy 2))).congr_deriv ?_
  simp only [sp]
  ring

theorem hasDerivAt_tp {x y z : ℝ → Fin 3 → ℝ} {x' y' z' : Fin 3 → ℝ} {t : ℝ} (hx : ∀ k, HasDerivAt (fun s => x s k) (x' k) t) (hy : ∀ k, HasDerivAt (fun s => y s k) (y' k) t)
    (hz : ∀ k, HasDerivAt (fun s => z s k) (z' k) t) :
    HasDerivAt (fun s => tp (x s) (y s) (z s)) (tp x' (y t) (z t) + tp (x t) y' (z t) + tp (x t) (y t) z') t := by
  refine ((((hx 0).mul (((hy 1).mul (hz 2)).sub ((hy 2).mul (hz 1)))).add ((hx 1).mul (((hy 2).mul (hz 0)).sub ((hy 0).mul (hz 2))))).add
    ((hx 2).mul (((hy 0).mul (hz 1)).sub ((hy 1).mul (hz 0))))).congr_deriv ?_
  simp only [tp, Pi.mul_apply, Pi.sub_apply]
  ring

/-- `|A|² = H² - 2 det h / det g`. -/
theorem normA_eq {a : Entry → ℝ} (hD : 0 < gdet a) : normA a = mean a ^ 2 - 2 * (sff a 2 * sff a 4 - sff a 3 ^ 2) * (gdet a)⁻¹ := by
  have h : gdet a = dot a 0 0 * dot a 1 1 - dot a 0 1 * dot a 0 1 := rfl
  have h0 := hD.ne'
  simp only [normA, mean, i11, i12, i22]
  field_simp
  linear_combination (2 * (sff a 2 * sff a 4 - sff a 3 ^ 2)) * h

/-- **The first variation of the mean curvature.** If the jet of the chart moves with the velocity `w ν`, the mean curvature moves with the velocity `Δ_g w + |A|² w`. -/
theorem hasDerivAt_mean {a : ℝ → Entry → ℝ} {t : ℝ} {w : Fin 6 → ℝ} {n : Fin 3 → Fin 6 → ℝ} (hD : 0 < gdet (a t)) (N : IsNormalJet (a t) n)
    (h : ∀ k i, HasDerivAt (fun s => a s (.inl (k, i))) (prodJet w (n k) i.succ) t) : HasDerivAt (fun s => mean (a s)) (jacobi (a t) w) t := by
  set b := a t with hb
  set r := Real.sqrt (gdet b) with hr
  have r0 : 0 < r := Real.sqrt_pos.mpr hD
  have rr : r * r = gdet b := Real.mul_self_sqrt hD.le
  have hg : gdet b = dot b 0 0 * dot b 1 1 - dot b 0 1 * dot b 0 1 := rfl
  let δ (i : Fin 5) (k : Fin 3) : ℝ := prodJet w (n k) i.succ
  have hv (i : Fin 5) (k : Fin 3) : HasDerivAt (fun s => vec (a s) i k) (δ i k) t := h k i
  have ts (i : Fin 5) : tp (vec b i) (vec b 0) (vec b 1) = sff b i * r := by
    rw [← trip_eq, sff, ← hr, inv_mul_cancel_right₀ r0.ne']
  have nt (i : Fin 5) : sp (vec b i) (nvec n 0) = sff b i := by
    rw [N.value, ts, ← hr, mul_inv_cancel_right₀ r0.ne']
  have t0 : tp (vec b 0) (vec b 0) (vec b 1) = 0 := by simp only [tp]; ring
  have t1 : tp (vec b 1) (vec b 0) (vec b 1) = 0 := by simp only [tp]; ring
  have o0 : sp (nvec n 0) (vec b 0) = 0 := by rw [sp_comm, N.value, t0, zero_mul]
  have o1 : sp (nvec n 0) (vec b 1) = 0 := by rw [sp_comm, N.value, t1, zero_mul]
  have tn (x : Fin 3 → ℝ) : tp x (vec b 0) (vec b 1) = r * sp x (nvec n 0) := by
    rw [N.value, ← hr]
    field_simp
  -- the variations of the first derivatives
  have δ0 (x : Fin 3 → ℝ) : sp (δ 0) x = w 1 * sp (nvec n 0) x + w 0 * sp (nvec n 1) x := by
    simp only [δ, sp, nvec, prodJet, Fin.succ_zero_eq_one, Matrix.cons_val]; ring
  have δ1 (x : Fin 3 → ℝ) : sp (δ 1) x = w 2 * sp (nvec n 0) x + w 0 * sp (nvec n 2) x := by
    simp only [δ, sp, nvec, prodJet, Fin.succ_one_eq_two, Matrix.cons_val]; ring
  have nn : sp (nvec n 0) (nvec n 0) = 1 := by
    have e := frame_sp (nvec n 0) (nvec n 0) (vec b 0) (vec b 1)
    rw [o0, o1, tn, ← dot_eq, ← dot_eq, ← dot_eq, ← hg, ← rr] at e
    have q : r * r * (sp (nvec n 0) (nvec n 0) * (1 - sp (nvec n 0) (nvec n 0))) = 0 := by linear_combination e
    have v : sp (nvec n 0) (nvec n 0) ≠ 0 := by
      intro z
      have z' : ∀ k, nvec n 0 k = 0 := by
        have : nvec n 0 0 * nvec n 0 0 + nvec n 0 1 * nvec n 0 1 + nvec n 0 2 * nvec n 0 2 = 0 := z
        intro k
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          nlinarith [mul_self_nonneg (nvec n 0 0), mul_self_nonneg (nvec n 0 1), mul_self_nonneg (nvec n 0 2)]
      let c : Fin 3 → ℝ := ![vec b 0 1 * vec b 1 2 - vec b 0 2 * vec b 1 1, vec b 0 2 * vec b 1 0 - vec b 0 0 * vec b 1 2, vec b 0 0 * vec b 1 1 - vec b 0 1 * vec b 1 0]
      have c1 : sp c (nvec n 0) = 0 := by simp only [sp, z', mul_zero, add_zero]
      have c2 : tp c (vec b 0) (vec b 1) = gdet b := by
        rw [hg]
        simp only [c, tp, dot_eq, sp, Matrix.cons_val]
        ring
      have c3 := tn c
      rw [c1, mul_zero, c2] at c3
      exact hD.ne' c3
    have q' := (mul_eq_zero.mp q).resolve_left (mul_pos r0 r0).ne'
    linarith [(mul_eq_zero.mp q').resolve_left v]
  have δn0 : sp (δ 0) (nvec n 0) = w 1 := by rw [δ0, nn, N.n1]; ring
  have δn1 : sp (δ 1) (nvec n 0) = w 2 := by rw [δ1, nn, N.n2]; ring
  have a00 : sp (δ 0) (vec b 0) = -(w 0 * sff b 2) := by rw [δ0, o0, N.x11]; ring
  have a01 : sp (δ 0) (vec b 1) = -(w 0 * sff b 3) := by rw [δ0, o1, N.x12]; ring
  have a10 : sp (δ 1) (vec b 0) = -(w 0 * sff b 3) := by rw [δ1, o0, N.x21]; ring
  have a11 : sp (δ 1) (vec b 1) = -(w 0 * sff b 4) := by rw [δ1, o1, N.x22]; ring
  -- the metric
  have dE : HasDerivAt (fun s => dot (a s) 0 0) (-2 * (w 0 * sff b 2)) t := by
    refine (hasDerivAt_sp (hv 0) (hv 0)).congr_deriv ?_
    rw [← hb, sp_comm (vec b 0), a00]; ring
  have dF : HasDerivAt (fun s => dot (a s) 0 1) (-2 * (w 0 * sff b 3)) t := by
    refine (hasDerivAt_sp (hv 0) (hv 1)).congr_deriv ?_
    rw [← hb, sp_comm (vec b 0), a01, a10]; ring
  have dG : HasDerivAt (fun s => dot (a s) 1 1) (-2 * (w 0 * sff b 4)) t := by
    refine (hasDerivAt_sp (hv 1) (hv 1)).congr_deriv ?_
    rw [← hb, sp_comm (vec b 1), a11]; ring
  have dD : HasDerivAt (fun s => gdet (a s)) (-2 * (w 0 * mean b) * gdet b) t := by
    refine ((dE.mul dG).sub (dF.mul dF)).congr_deriv ?_
    have h0 := hD.ne'
    simp only [mean, i11, i12, i22, ← hb]
    field_simp
    ring
  -- the triple products
  have dT (i : Fin 5) (m : Fin 6) (c : ℝ) (hc : sp (δ i) (nvec n 0) = w m + w 0 * c) :
      HasDerivAt (fun s => trip (a s) i) (r * (w m + w 0 * c - chr1 b i * w 1 - chr2 b i * w 2) - w 0 * mean b * (sff b i * r)) t := by
    have e : (fun s => trip (a s) i) = fun s => tp (vec (a s) i) (vec (a s) 0) (vec (a s) 1) := funext fun s => trip_eq _ _
    rw [e]
    refine (hasDerivAt_tp (hv i) (hv 0) (hv 1)).congr_deriv ?_
    rw [← hb, tn (δ i), hc]
    have l1 := tp_left (vec b i) (δ 0) (vec b 0) (vec b 1)
    have l2 := tp_right (vec b i) (δ 1) (vec b 0) (vec b 1)
    rw [tn (δ 0), δn0, a00, a01, ts, ← dot_eq, ← dot_eq, ← dot_eq, ← dot_eq, ← dot_eq, ← hg] at l1
    rw [tn (δ 1), δn1, a10, a11, ts, ← dot_eq, ← dot_eq, ← dot_eq, ← dot_eq, ← dot_eq, ← hg] at l2
    have h0 := hD.ne'
    have e1 := eq_div_of_mul_eq h0 ((mul_comm _ _).trans l1)
    have e2 := eq_div_of_mul_eq h0 ((mul_comm _ _).trans l2)
    rw [e1, e2]
    simp only [mean, chr1, chr2, i11, i12, i22]
    field_simp
    ring
  -- the third fundamental form
  have third (x y : Fin 3 → ℝ) (hx : sp x (nvec n 0) = 0) : sp x y =
      ((sp x (vec b 0) * dot b 1 1 - sp x (vec b 1) * dot b 0 1) * sp (vec b 0) y + (sp x (vec b 1) * dot b 0 0 - sp x (vec b 0) * dot b 0 1) * sp (vec b 1) y) * (gdet b)⁻¹ := by
    have e := frame_sp x y (vec b 0) (vec b 1)
    rw [tn x, hx, ← dot_eq, ← dot_eq, ← dot_eq, ← hg] at e
    rw [eq_mul_inv_iff_mul_eq₀ hD.ne']
    linear_combination e
  have dT2 := dT 2 3 (sp (nvec n 3) (nvec n 0)) (by
    have : sp (δ 2) (nvec n 0) = w 3 * sp (nvec n 0) (nvec n 0) + 2 * (w 1 * sp (nvec n 1) (nvec n 0)) + w 0 * sp (nvec n 3) (nvec n 0) := by
      simp only [δ, sp, nvec, prodJet, show (2 : Fin 5).succ = (3 : Fin 6) from rfl, Matrix.cons_val]; ring
    rw [this, nn, N.n1]; ring)
  have dT3 := dT 3 4 (sp (nvec n 4) (nvec n 0)) (by
    have : sp (δ 3) (nvec n 0) = w 4 * sp (nvec n 0) (nvec n 0) + w 1 * sp (nvec n 2) (nvec n 0) + w 2 * sp (nvec n 1) (nvec n 0) + w 0 * sp (nvec n 4) (nvec n 0) := by
      simp only [δ, sp, nvec, prodJet, show (3 : Fin 5).succ = (4 : Fin 6) from rfl, Matrix.cons_val]; ring
    rw [this, nn, N.n1, N.n2]; ring)
  have dT4 := dT 4 5 (sp (nvec n 5) (nvec n 0)) (by
    have : sp (δ 4) (nvec n 0) = w 5 * sp (nvec n 0) (nvec n 0) + 2 * (w 2 * sp (nvec n 2) (nvec n 0)) + w 0 * sp (nvec n 5) (nvec n 0) := by
      simp only [δ, sp, nvec, prodJet, show (4 : Fin 5).succ = (5 : Fin 6) from rfl, Matrix.cons_val]; ring
    rw [this, nn, N.n2]; ring)
  rw [N.n11, third _ _ N.n1, sp_comm (vec b 0), sp_comm (vec b 1), N.x11, N.x12] at dT2
  rw [N.n12, third _ _ N.n1, sp_comm (vec b 0), sp_comm (vec b 1), N.x11, N.x12, N.x21, N.x22] at dT3
  rw [N.n22, third _ _ N.n2, sp_comm (vec b 0), sp_comm (vec b 1), N.x21, N.x22] at dT4
  -- the quotient
  have em : (fun s => mean (a s)) = fun s => (dot (a s) 1 1 * trip (a s) 2 - 2 * (dot (a s) 0 1 * trip (a s) 3) + dot (a s) 0 0 * trip (a s) 4) * ((gdet (a s))⁻¹ * (Real.sqrt (gdet (a s)))⁻¹) := by
    funext s
    simp only [mean, i11, i12, i22, sff]
    ring
  have tb (i : Fin 5) : trip b i = sff b i * r := (trip_eq b i).trans (ts i)
  have dq := (dD.inv hD.ne').mul ((dD.sqrt hD.ne').inv (Real.sqrt_pos.mpr hD).ne')
  rw [em]
  refine ((((dG.mul dT2).sub ((dF.mul dT3).const_mul 2)).add (dE.mul dT4)).mul dq).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.inv_apply, ← hb, ← hr, tb]
  rw [jacobi, normA_eq hD]
  simp only [mean, i11, i12, i22]
  have r1 := r0.ne'
  have rel : r * r = dot b 0 0 * dot b 1 1 - dot b 0 1 * dot b 0 1 := rr.trans hg
  rw [← rr]
  field_simp
  linear_combination (-2 * w 0 * (sff b 2 * sff b 4 - sff b 3 ^ 2)) * rel


end Steklov.Realization.Nonlinear
