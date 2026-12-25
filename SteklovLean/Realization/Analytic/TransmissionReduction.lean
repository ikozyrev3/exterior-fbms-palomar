module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-! The linear system in the proof of thm:reference. `V` is the space of vectors of means over the incidences, `X` and `Y` are the
spaces of zero-mean values and derivatives. The unknowns are the rescaled radial coefficients `ξ` and the zero-mean neck values `f`;
`A ξ`, `B ξ` are the means of the neck values and derivatives, `M = A - G B` is the radial matrix, `D = |∂_φ|`. The couplings `E` (necks)
and `Nm`, `N0` (sheets) are small; the constants are explicit. -/
noncomputable section
namespace Steklov.Realization.Analytic
open scoped NNReal

variable {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The transmission equations with value jumps `(p, p0)` and derivative jumps `(q, q0)`, split in means and zero-mean parts. -/
structure IsTransmissionSolution (A B : V →L[ℝ] V) (G : V ≃L[ℝ] V) (D : X ≃L[ℝ] Y) (E : X →L[ℝ] Y) (Nm : V × X →L[ℝ] V)
    (N0 : V × X →L[ℝ] Y) (p q : V) (p0 : X) (q0 : Y) (x : V × X) : Prop where
  mean : B x.1 - G.symm (A x.1 - p) + Nm (A x.1 - p, x.2 - p0) = q
  osc : (D x.2 + E x.2) + (D (x.2 - p0) + N0 (A x.1 - p, x.2 - p0)) = q0

/-- The fixed point form: `ξ = M⁻¹ (p - G q + G Nm)`, `f = (2 D)⁻¹ (q0 + D p0 - E f - N0)`. -/
def transmissionMap (A : V →L[ℝ] V) (G M : V ≃L[ℝ] V) (D : X ≃L[ℝ] Y) (E : X →L[ℝ] Y) (Nm : V × X →L[ℝ] V)
    (N0 : V × X →L[ℝ] Y) (p q : V) (p0 : X) (q0 : Y) (x : V × X) : V × X :=
  (M.symm (p - G q + G (Nm (A x.1 - p, x.2 - p0))),
    (1 / 2 : ℝ) • D.symm (q0 + D p0 - E x.2 - N0 (A x.1 - p, x.2 - p0)))

theorem isTransmissionSolution_iff {A B : V →L[ℝ] V} {G M : V ≃L[ℝ] V} (hM : ∀ ξ, M ξ = A ξ - G (B ξ)) {D : X ≃L[ℝ] Y}
    {E : X →L[ℝ] Y} {Nm : V × X →L[ℝ] V} {N0 : V × X →L[ℝ] Y} {p q : V} {p0 : X} {q0 : Y} {x : V × X} :
    IsTransmissionSolution A B G D E Nm N0 p q p0 q0 x ↔ transmissionMap A G M D E Nm N0 p q p0 q0 x = x := by
  set n := Nm (A x.1 - p, x.2 - p0) with hn
  set k := N0 (A x.1 - p, x.2 - p0) with hk
  have h1 : B x.1 - G.symm (A x.1 - p) + n = q ↔ M.symm (p - G q + G n) = x.1 := by
    rw [ContinuousLinearEquiv.symm_apply_eq, hM, ← G.injective.eq_iff]
    simp only [map_add, map_sub, ContinuousLinearEquiv.apply_symm_apply]
    constructor <;> intro h
    · rw [← h]; abel
    · have h' : G q = p + G n - (A x.1 - G (B x.1)) := by rw [← h]; abel
      rw [h']; abel
  have h2 : (D x.2 + E x.2) + (D (x.2 - p0) + k) = q0 ↔ (1 / 2 : ℝ) • D.symm (q0 + D p0 - E x.2 - k) = x.2 := by
    have e : (1 / 2 : ℝ) • D.symm (q0 + D p0 - E x.2 - k) = x.2 ↔ q0 + D p0 - E x.2 - k = (2 : ℝ) • D x.2 := by
      rw [← map_smul D, ← ContinuousLinearEquiv.symm_apply_eq]
      constructor <;> intro h
      · refine Eq.trans ?_ (congrArg (fun v : X => (2 : ℝ) • v) h)
        rw [smul_smul]; norm_num
      · rw [h, smul_smul]; norm_num
    rw [e, two_smul, map_sub]
    constructor <;> intro h
    · rw [← h]; abel
    · have h' : q0 = D x.2 + D x.2 - D p0 + E x.2 + k := by rw [← h]; abel
      rw [h']; abel
  exact ⟨fun h => Prod.ext (h1.mp h.mean) (h2.mp h.osc),
    fun h => ⟨h1.mpr (congrArg Prod.fst h), h2.mpr (congrArg Prod.snd h)⟩⟩

/-- **The transmission system is uniquely solvable** if the couplings are at most `ε` with `2 K³ ε ≤ 1`, where `K` bounds the
radial maps, the sheet matrix, `|∂_φ|` and the inverses; the solution is at most `6 K²` times the jumps. -/
theorem existsUnique_transmission [CompleteSpace V] [CompleteSpace X] {A B : V →L[ℝ] V} {G M : V ≃L[ℝ] V}
    (hM : ∀ ξ, M ξ = A ξ - G (B ξ)) {D : X ≃L[ℝ] Y} {E : X →L[ℝ] Y} {Nm : V × X →L[ℝ] V} {N0 : V × X →L[ℝ] Y} {K ε : ℝ}
    (hK : 1 ≤ K) (hε : 0 ≤ ε) (hA : ∀ ξ, ‖A ξ‖ ≤ K * ‖ξ‖) (hG : ∀ v, ‖G v‖ ≤ K * ‖v‖) (hMi : ∀ v, ‖M.symm v‖ ≤ K * ‖v‖)
    (hD : ∀ f, ‖D f‖ ≤ K * ‖f‖) (hDi : ∀ g, ‖D.symm g‖ ≤ K * ‖g‖) (hE : ∀ f, ‖E f‖ ≤ ε * ‖f‖) (hNm : ∀ w, ‖Nm w‖ ≤ ε * ‖w‖)
    (hN0 : ∀ w, ‖N0 w‖ ≤ ε * ‖w‖) (hs : 2 * K ^ 3 * ε ≤ 1) (p q : V) (p0 : X) (q0 : Y) {J : ℝ} (hp : ‖p‖ ≤ J) (hq : ‖q‖ ≤ J)
    (hp0 : ‖p0‖ ≤ J) (hq0 : ‖q0‖ ≤ J) :
    ∃ x : V × X, IsTransmissionSolution A B G D E Nm N0 p q p0 q0 x ∧ ‖x‖ ≤ 6 * K ^ 2 * J ∧
      ∀ y, IsTransmissionSolution A B G D E Nm N0 p q p0 q0 y → y = x := by
  have hK0 : 0 ≤ K := by linarith
  have hJ : 0 ≤ J := (norm_nonneg p).trans hp
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hK3 : K ^ 2 ≤ K ^ 3 := by nlinarith [sq_nonneg K]
  have hε1 : K ^ 2 * ε ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_right hK3 hε]
  have hε2 : K * ε ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hK2 hε).trans hε1
  have hε3 : ε ≤ 1 / 2 := by nlinarith
  let Φ := transmissionMap A G M D E Nm N0 p q p0 q0
  have hlip : ∀ x y : V × X, ‖Φ x - Φ y‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x y
    have hx1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
    have hx2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
    have hw : ‖((A x.1 - p, x.2 - p0) : V × X) - (A y.1 - p, y.2 - p0)‖ ≤ K * ‖x - y‖ := by
      refine max_le ?_ ?_
      · change ‖A x.1 - p - (A y.1 - p)‖ ≤ _
        rw [sub_sub_sub_cancel_right, ← map_sub]
        exact (hA _).trans (mul_le_mul_of_nonneg_left hx1 hK0)
      · change ‖x.2 - p0 - (y.2 - p0)‖ ≤ _
        rw [sub_sub_sub_cancel_right]
        exact hx2.trans (le_mul_of_one_le_left (norm_nonneg _) hK)
    have hN1 : ‖Nm (A x.1 - p, x.2 - p0) - Nm (A y.1 - p, y.2 - p0)‖ ≤ ε * (K * ‖x - y‖) := by
      rw [← map_sub]; exact (hNm _).trans (mul_le_mul_of_nonneg_left hw hε)
    have hN2 : ‖N0 (A x.1 - p, x.2 - p0) - N0 (A y.1 - p, y.2 - p0)‖ ≤ ε * (K * ‖x - y‖) := by
      rw [← map_sub]; exact (hN0 _).trans (mul_le_mul_of_nonneg_left hw hε)
    have hE1 : ‖E x.2 - E y.2‖ ≤ ε * ‖x - y‖ := by
      rw [← map_sub]; exact (hE _).trans (mul_le_mul_of_nonneg_left hx2 hε)
    refine max_le ?_ ?_
    · change ‖M.symm _ - M.symm _‖ ≤ _
      rw [← map_sub, add_sub_add_left_eq_sub, ← map_sub]
      calc _ ≤ K * (K * (ε * (K * ‖x - y‖))) := (hMi _).trans (mul_le_mul_of_nonneg_left ((hG _).trans
            (mul_le_mul_of_nonneg_left hN1 hK0)) hK0)
        _ = K ^ 3 * ε * ‖x - y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · change ‖(1 / 2 : ℝ) • D.symm _ - (1 / 2 : ℝ) • D.symm _‖ ≤ _
      rw [← smul_sub, ← map_sub, norm_smul]
      have h3 : ‖(q0 + D p0 - E x.2 - N0 (A x.1 - p, x.2 - p0)) - (q0 + D p0 - E y.2 - N0 (A y.1 - p, y.2 - p0))‖ ≤
          ε * ‖x - y‖ + ε * (K * ‖x - y‖) := by
        have e : (q0 + D p0 - E x.2 - N0 (A x.1 - p, x.2 - p0)) - (q0 + D p0 - E y.2 - N0 (A y.1 - p, y.2 - p0)) =
            -((E x.2 - E y.2) + (N0 (A x.1 - p, x.2 - p0) - N0 (A y.1 - p, y.2 - p0))) := by abel
        rw [e, norm_neg]
        exact (norm_add_le _ _).trans (add_le_add hE1 hN2)
      have h4 := (hDi _).trans (mul_le_mul_of_nonneg_left h3 hK0)
      have h5 : K * (ε * ‖x - y‖ + ε * (K * ‖x - y‖)) ≤ 1 * ‖x - y‖ := by
        calc _ = (K * ε + K ^ 2 * ε) * ‖x - y‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      rw [show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
      linarith [h4.trans h5]
  have hc : ContractingWith (1 / 2 : ℝ≥0) Φ := ⟨by
    rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; simpa using hlip x y⟩
  have hfix : Φ (ContractingWith.fixedPoint Φ hc) = ContractingWith.fixedPoint Φ hc := hc.fixedPoint_isFixedPt
  refine ⟨ContractingWith.fixedPoint Φ hc, (isTransmissionSolution_iff hM).mpr hfix, ?_, fun y hy =>
    hc.fixedPoint_unique ((isTransmissionSolution_iff hM).mp hy)⟩
  set x := ContractingWith.fixedPoint Φ hc
  have h0 : ‖Φ 0‖ ≤ 3 * K ^ 2 * J := by
    have hw : ‖((A 0 - p, 0 - p0) : V × X)‖ ≤ J := by
      refine max_le ?_ ?_
      · change ‖A 0 - p‖ ≤ J
        rwa [map_zero, zero_sub, norm_neg]
      · change ‖0 - p0‖ ≤ J
        rwa [zero_sub, norm_neg]
    have hN1 : ‖Nm (A 0 - p, 0 - p0)‖ ≤ 1 * J := (hNm _).trans (mul_le_mul (by linarith) hw (norm_nonneg _) zero_le_one)
    have hN2 : ‖N0 (A 0 - p, 0 - p0)‖ ≤ 1 * J := (hN0 _).trans (mul_le_mul (by linarith) hw (norm_nonneg _) zero_le_one)
    have hKJ : J ≤ K * J := le_mul_of_one_le_left hJ hK
    refine max_le ?_ ?_
    · change ‖M.symm (p - G q + G (Nm (A 0 - p, 0 - p0)))‖ ≤ _
      have h1 : ‖p - G q + G (Nm (A 0 - p, 0 - p0))‖ ≤ 3 * K * J := by
        have a1 := (hG q).trans (mul_le_mul_of_nonneg_left hq hK0)
        have a2 := (hG (Nm (A 0 - p, 0 - p0))).trans (mul_le_mul_of_nonneg_left hN1 hK0)
        have a3 := (norm_add_le (p - G q) (G (Nm (A 0 - p, 0 - p0)))).trans (add_le_add_left (norm_sub_le p (G q)) _)
        linarith
      calc _ ≤ K * (3 * K * J) := (hMi _).trans (mul_le_mul_of_nonneg_left h1 hK0)
        _ = _ := by ring
    · change ‖(1 / 2 : ℝ) • D.symm (q0 + D p0 - E 0 - N0 (A 0 - p, 0 - p0))‖ ≤ _
      have h1 : ‖q0 + D p0 - E 0 - N0 (A 0 - p, 0 - p0)‖ ≤ 3 * K * J := by
        have a1 := (hD p0).trans (mul_le_mul_of_nonneg_left hp0 hK0)
        rw [map_zero, sub_zero]
        have a3 := (norm_sub_le (q0 + D p0) (N0 (A 0 - p, 0 - p0))).trans (add_le_add_left (norm_add_le q0 (D p0)) _)
        linarith
      rw [norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
      have h2 := (hDi _).trans (mul_le_mul_of_nonneg_left h1 hK0)
      have h3 : 0 ≤ K ^ 2 * J := by positivity
      nlinarith
  have h1 := hlip x 0
  rw [hfix, sub_zero] at h1
  have h2 := norm_le_norm_add_norm_sub' x (Φ 0)
  linarith


end Steklov.Realization.Analytic
