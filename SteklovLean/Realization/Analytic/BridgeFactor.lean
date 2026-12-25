module

public import SteklovLean.Realization.Analytic.BridgeJets

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the conjugating factor on the necks.** Along a chart of size `𝔯` the factor `Ω` is constant up to `O(𝔯)` through order two, and a
constant factor does not change the conjugated operator. Together with `bridge_operator` this gives the comparison for the actual bridges and the actual
factor `Ω`. -/
noncomputable section
open Set Metric
open scoped ContDiff ENNReal
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder

/-- A constant factor drops out of the conjugation. -/
theorem conjJacobi_const {a b : Entry → ℝ} {r : ℝ} (hr : r ≠ 0) (hb : ∀ i, b (.inl i) = a (.inl i)) (hw : ∀ j, b (.inr j) = r * a (.inr j))
    (u : Fin 6 → ℝ) : conjJacobi b u = conjJacobi a u := by
  have q (j) : recip b j = r⁻¹ * recip a j := by
    fin_cases j <;> simp only [recip, hw, mul_inv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> field_simp
  have pr (m) : prodJet (recip b) u m = r⁻¹ * prodJet (recip a) u m := by
    fin_cases m <;> simp only [prodJet, q, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> ring
  have d (i j) : dot b i j = dot a i j := by simp only [dot, hb]
  have g : gdet b = gdet a := by simp only [gdet, d]
  have tr (i) : trip b i = trip a i := by simp only [trip, hb]
  have sf (i) : sff b i = sff a i := by simp only [sff, tr, g]
  have nA : normA b = normA a := by simp only [normA, sf, i11, i12, i22, d, g]
  have j : jacobi b (prodJet (recip b) u) = r⁻¹ * jacobi a (prodJet (recip a) u) := by
    simp only [jacobi, pr, nA, chr1, chr2, i11, i12, i22, d, g]; ring
  rw [conjJacobi, conjJacobi, j, hw]
  field_simp

/-- The scalars as a one-dimensional Euclidean space. -/
def scalarEmb : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ⟨⟨⟨fun x => EuclideanSpace.single 0 x, fun x y => by ext i; fin_cases i; simp⟩, fun x y => by ext i; fin_cases i; simp⟩, fun x => by simp⟩

/-- The jet of a scalar function. -/
def scalarJet (f : ℝ × ℝ → ℝ) : Fin 6 → ℝ × ℝ → ℝ := jetOf (fun p => scalarEmb (f p)) 0

section Composition
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem affine_jets (c : G) {e : ℝ} (he : 0 ≤ e) (z : G) : ∀ i, 1 ≤ i → ‖iteratedFDeriv ℝ i (fun z : G => c + e • z) z‖ ≤ e ^ i := by
  have h : fderiv ℝ (fun z : G => c + e • z) = fun _ => e • ContinuousLinearMap.id ℝ G := by
    funext x
    exact (((hasFDerivAt_id x).const_smul e).const_add c).fderiv
  intro i hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← norm_iteratedFDeriv_fderiv, h]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_of_nonneg he, zero_add, pow_one]
    exact mul_le_of_le_one_right he ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]
    positivity

/-- **A smooth function along a small chart.** If the derivatives of `W` through order three are bounded by `K` on the ball `B(c, r)` and those of `f - c`
by `e < r`, `e ≤ 1`, then those of `W ∘ f - W c` are bounded by `72 K e`. -/
theorem comp_small {W : G → ℝ} {c : G} {r K e : ℝ} {f : ℝ × ℝ → G} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (he : 0 < e) (he1 : e ≤ 1) (her : e < r)
    (hW : ContDiffOn ℝ 3 W (ball c r)) (hK : ∀ j ≤ 3, ∀ x ∈ ball c r, ‖iteratedFDeriv ℝ j W x‖ ≤ K) (hf : ContDiffOn ℝ 3 f D)
    (hfe : ∀ j ≤ 3, ∀ p ∈ D, ‖iteratedFDeriv ℝ j (fun q => f q - c) p‖ ≤ e) :
    ∀ j ≤ 3, ∀ p ∈ D, ‖iteratedFDeriv ℝ j (fun q => W (f q) - W c) p‖ ≤ 72 * K * e := by
  have hr : 0 < r := he.trans her
  have hc : c ∈ ball c r := mem_ball_self hr
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num) c hc)
  have cW (x) (hx : x ∈ ball c r) : ContDiffAt ℝ 3 W x := hW.contDiffAt (isOpen_ball.mem_nhds hx)
  let H := fun x => W x - W c
  have cH : ContDiffOn ℝ 3 H (ball c r) := hW.sub contDiffOn_const
  have hH (j) (hj : j ≤ 3) (x) (hx : x ∈ ball c r) : ‖iteratedFDeriv ℝ j H x‖ ≤ 2 * K := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero]
      have h1 := hK 0 (by norm_num) x hx
      have h2 := hK 0 (by norm_num) c hc
      rw [norm_iteratedFDeriv_zero] at h1 h2
      exact (norm_sub_le _ _).trans (by linarith)
    · have h1 : iteratedFDeriv ℝ j H x = iteratedFDeriv ℝ j W x := by
        have := iteratedFDeriv_sub_apply (i := j) ((cW x hx).of_le (by exact_mod_cast hj)) (contDiffAt_const (c := W c))
        rw [iteratedFDeriv_const_of_ne hj0.ne', Pi.zero_apply, sub_zero] at this
        exact this
      rw [h1]
      exact (hK j hj x hx).trans (by linarith)
  let A := fun z : G => c + e • z
  have cA : ContDiff ℝ 3 A := contDiff_const.add (contDiff_id.const_smul e)
  let T := A ⁻¹' ball c r
  have hT : IsOpen T := isOpen_ball.preimage cA.continuous
  have cHA : ContDiffOn ℝ 3 (H ∘ A) T := cH.comp cA.contDiffOn fun _ h => h
  let P := fun p => e⁻¹ • (f p - c)
  have cP : ContDiffOn ℝ 3 P D := (hf.sub contDiffOn_const).const_smul e⁻¹
  have hAP (p) : A (P p) = f p := by simp only [A, P, smul_inv_smul₀ he.ne', add_sub_cancel]
  have hfc (p) (hp : p ∈ D) : ‖f p - c‖ ≤ e := by simpa using hfe 0 (by norm_num) p hp
  have mb (p) (hp : p ∈ D) : f p ∈ ball c r := by rw [mem_ball, dist_eq_norm]; exact (hfc p hp).trans_lt her
  have mT : MapsTo P D T := fun p hp => by
    have h := mb p hp
    rw [← hAP p] at h
    exact h
  have hPj (i) (hi : i ≤ 3) (p) (hp : p ∈ D) : ‖iteratedFDeriv ℝ i P p‖ ≤ 1 := by
    have h1 : ContDiffAt ℝ i (fun q => f q - c) p := ((hf.sub contDiffOn_const).contDiffAt (hD.mem_nhds hp)).of_le (by exact_mod_cast hi)
    have h2 : iteratedFDeriv ℝ i P p = e⁻¹ • iteratedFDeriv ℝ i (fun q => f q - c) p := iteratedFDeriv_const_smul_apply h1
    rw [h2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr he.le), inv_mul_le_iff₀ he, mul_one]
    exact hfe i hi p hp
  have fac (i : ℕ) (hi : i ≤ 3) : (i.factorial : ℝ) ≤ 6 := by exact_mod_cast (Nat.factorial_le hi : i.factorial ≤ Nat.factorial 3)
  intro j hj p hp
  have hC (i) (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i (H ∘ A) T (P p)‖ ≤ 12 * K * e := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDerivWithin_zero, Function.comp_apply, hAP]
      have h1 : ‖W (f p) - W c‖ ≤ K * ‖f p - c‖ := (convex_ball c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun x hx => ((cW x hx).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
        (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact hK 1 (by norm_num) x hx) hc (mb p hp)
      refine h1.trans ((mul_le_mul_of_nonneg_left (hfc p hp) K0).trans ?_)
      nlinarith [mul_nonneg K0 he.le]
    · have h1 := norm_iteratedFDerivWithin_comp_le (n := i) (x := P p) (C := 2 * K) (D := e) cH cA.contDiffOn (by exact_mod_cast hi.trans hj)
        isOpen_ball.uniqueDiffOn hT.uniqueDiffOn (fun _ h => h) (mT hp)
        (fun l hl => by rw [iteratedFDerivWithin_of_isOpen l isOpen_ball (mT hp)]; exact hH l (hl.trans (hi.trans hj)) _ (mT hp))
        fun l hl _ => by rw [iteratedFDerivWithin_of_isOpen l hT (mT hp)]; exact affine_jets c he.le _ l hl
      have h2 : e ^ i ≤ e := pow_le_of_le_one he.le he1 hi0.ne'
      refine h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_right (fac i (hi.trans hj)) (by positivity)) h2 (by positivity) (by positivity)).trans ?_)
      linarith
  have h1 := norm_iteratedFDerivWithin_comp_le (n := j) (x := p) (C := 12 * K * e) (D := 1) cHA cP (by exact_mod_cast hj)
    hT.uniqueDiffOn hD.uniqueDiffOn mT hp hC fun l _ hl => by rw [iteratedFDerivWithin_of_isOpen l hD hp, one_pow]; exact hPj l (hl.trans hj) p hp
  have h2 : (H ∘ A) ∘ P = fun q => W (f q) - W c := funext fun q => by simp only [Function.comp_apply, hAP, H]
  rw [h2, iteratedFDerivWithin_of_isOpen j hD hp, one_pow, mul_one] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right (fac j hj) (by positivity)).trans (le_of_eq (by ring)))

/-- **The jet of the factor along a small chart**, divided by the value `s = W c`, is `O(e)`-close to the jet of `1`. -/
theorem factor_jet {W : G → ℝ} {c : G} {r K e α : ℝ} {f : ℝ × ℝ → G} {D : Set (ℝ × ℝ)} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hc : Convex ℝ D) (hD : IsOpen D)
    (he : 0 < e) (he1 : e ≤ 1) (her : e < r) (hW : ContDiffOn ℝ 3 W (ball c r)) (hK : ∀ j ≤ 3, ∀ x ∈ ball c r, ‖iteratedFDeriv ℝ j W x‖ ≤ K)
    (hK1 : 1 ≤ K) (hs : 1 ≤ K * W c) (hf : ContDiffOn ℝ 3 f D) (hfe : ∀ j ≤ 3, ∀ p ∈ D, ‖iteratedFDeriv ℝ j (fun q => f q - c) p‖ ≤ e) (j : Fin 6) :
    HB D (hd α) (288 * K ^ 2 * e) fun p => oneJet j p - (W c)⁻¹ * scalarJet (fun q => W (f q)) j p := by
  have hh := hd_nonneg (Y := ℝ × ℝ) α
  have K0 : 0 < K := one_pos.trans_le hK1
  have s0 : 0 < W c := pos_of_mul_pos_right (one_pos.trans_le hs) K0.le
  let L := scalarEmb
  have mb : MapsTo f D (ball c r) := fun p hp => by
    rw [mem_ball, dist_eq_norm]
    exact (by simpa using hfe 0 (by norm_num) p hp : ‖f p - c‖ ≤ e).trans_lt her
  have cWf : ContDiffOn ℝ 3 (fun q => W (f q)) D := hW.comp hf mb
  have cL : ContDiff ℝ 3 L := L.toContinuousLinearMap.contDiff
  have cg : ContDiffOn ℝ 3 (fun q => W (f q) - W c) D := cWf.sub contDiffOn_const
  have h1 := HB_jetOf (f := fun q => L (W (f q) - W c)) hα hα1 (by positivity : 0 ≤ 72 * K * e) hc hD (cL.comp_contDiffOn cg) (fun i hi p hp => by
    have h2 := L.norm_iteratedFDeriv_comp_left (cg.contDiffAt (hD.mem_nhds hp)) (i := i) (by exact_mod_cast hi)
    exact h2.trans_le (comp_small hD he he1 her hW hK hf hfe i hi p hp)) 0 j
  have h2 (p) (hp : p ∈ D) : jetOf (fun q => L (W (f q) - W c)) 0 j p = scalarJet (fun q => W (f q)) j p - W c * oneJet j p := by
    have e1 : (fun q => L (W (f q) - W c)) = fun q => L (W (f q)) - L (W c) := funext fun q => map_sub L _ _
    rw [e1, jetOf_sub (f := fun q => L (W (f q))) (g := fun _ => L (W c)) hD ((cL.comp_contDiffOn cWf).of_le (by norm_num)) contDiffOn_const 0 j hp]
    congr 1
    fin_cases j <;> simp [jetOf, oneJet, L, scalarEmb]
  have h3 := (HB.const (D := D) hh (W c)⁻¹).mul hh (abs_nonneg _) (by positivity) h1.neg
  have h4 : (W c)⁻¹ ≤ K := by rw [inv_le_iff_one_le_mul₀ s0]; exact hs
  refine (h3.congr fun p hp => ?_).mono hh ?_
  · rw [h2 p hp]
    field_simp
    ring
  · rw [abs_of_pos (inv_pos.mpr s0)]
    have := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 2 * (2 * (72 * K * e)))
    exact (le_of_eq (by ring)).trans (this.trans (le_of_eq (by ring)))
end Composition

/-- **Uniform bounds for `Ω`** in all rigid frames whose centre lies in the shell `1 ≤ |x| ≤ L`. -/
theorem omega_shell (L : ℝ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (p c : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), 1 ≤ ‖p + Q c‖ → ‖p + Q c‖ ≤ L →
    let W := fun X => articleAuxiliaryRadialOmegaAmbient (p + Q X)
    ContDiffOn ℝ 3 W (ball c (1 / 2)) ∧ (∀ j ≤ 3, ∀ x ∈ ball c (1 / 2), ‖iteratedFDeriv ℝ j W x‖ ≤ K) ∧ 1 ≤ K * W c := by
  let O := articleAuxiliaryRadialOmegaAmbient
  let S : Set ExteriorAmbient := closedBall 0 (L + 1) \ ball 0 (1 / 4)
  have hS : IsCompact S := (isCompact_closedBall _ _).diff isOpen_ball
  have nz (x) (hx : x ∈ S) : x ≠ 0 := by
    rintro rfl
    exact hx.2 (mem_ball_self (by norm_num))
  have cO (x) (hx : x ∈ S) : ContDiffAt ℝ 3 O x := (articleAuxiliaryRadialOmegaAmbient_contDiffAt x (nz x hx)).of_le (by simp)
  have bd (j : Fin 4) : ∃ B, ∀ x ∈ S, ‖iteratedFDeriv ℝ (j : ℕ) O x‖ ≤ B := hS.exists_bound_of_continuousOn fun x hx =>
    ((cO x hx).continuousAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.mp j.2)).continuousWithinAt
  choose B hB using bd
  have pos (x) : 0 < O x := articleAuxiliaryRadialOmegaProfile_pos _
  obtain ⟨B', hB'⟩ := hS.exists_bound_of_continuousOn (f := fun x => (O x)⁻¹) fun x hx => ((cO x hx).continuousAt.inv₀ (pos x).ne').continuousWithinAt
  let K := ∑ j, |B j| + |B'| + 1
  have s0 : 0 ≤ ∑ j, |B j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K, by simp only [K]; linarith [abs_nonneg B'], ?_⟩
  intro p c Q h1 h2 W
  have mem (x) (hx : x ∈ ball c (1 / 2)) : p + Q x ∈ S := by
    have h3 : ‖(p + Q x) - (p + Q c)‖ < 1 / 2 := by
      rw [add_sub_add_left_eq_sub, ← map_sub, Q.norm_map, ← dist_eq_norm]; exact hx
    have h4 := abs_lt.mp ((abs_norm_sub_norm_le _ _).trans_lt h3)
    exact ⟨mem_closedBall_zero_iff.mpr (by linarith), fun h => by linarith [mem_ball_zero_iff.mp h]⟩
  have hc := mem c (mem_ball_self (by norm_num))
  refine ⟨fun x hx => ?_, fun j hj x hx => ?_, ?_⟩
  · exact ((cO _ (mem x hx)).comp x (contDiffAt_const.add Q.contDiff.contDiffAt)).contDiffWithinAt
  · have e1 : ‖iteratedFDeriv ℝ j W x‖ = ‖iteratedFDeriv ℝ j O (p + Q x)‖ := by
      have h3 := Q.norm_iteratedFDeriv_comp_right (fun y => O (p + y)) x j
      rw [iteratedFDeriv_comp_add_left] at h3
      exact h3
    rw [e1]
    refine (hB ⟨j, by omega⟩ _ (mem x hx)).trans ?_
    have h3 := Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨j, by omega⟩ : Fin 4))
    simp only [K]
    exact (le_abs_self _).trans (by linarith [abs_nonneg B'])
  · have h3 := (le_abs_self _).trans (hB' _ hc)
    have h4 : (W c)⁻¹ ≤ K := h3.trans ((le_abs_self _).trans (by simp only [K]; linarith))
    rwa [inv_le_iff_one_le_mul₀ (pos _)] at h4

section Bridges
open BridgeCurvature
variable {α K : ℝ}


/-- `Ω` is identically `1` for `|X| ≥ 3`, so the bounds of `omega_shell` hold at every distance `≥ 1` from the origin. This is needed at the full centres of the
doubling, which move to infinity as `d → 0`. -/
theorem omega_exterior : ∃ K : ℝ, 1 ≤ K ∧ ∀ (p c : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), 1 ≤ ‖p + Q c‖ →
    let W := fun X => articleAuxiliaryRadialOmegaAmbient (p + Q X)
    ContDiffOn ℝ 3 W (ball c (1 / 2)) ∧ (∀ j ≤ 3, ∀ x ∈ ball c (1 / 2), ‖iteratedFDeriv ℝ j W x‖ ≤ K) ∧ 1 ≤ K * W c := by
  obtain ⟨K, hK, h⟩ := omega_shell 4
  refine ⟨K, hK, fun p c Q h1 => ?_⟩
  rcases le_or_gt ‖p + Q c‖ 4 with h4 | h4
  · exact h p c Q h1 h4
  intro W
  have one (x) (hx : x ∈ ball c (1 / 2)) : W x = 1 := by
    have e : (p + Q c) - (p + Q x) = Q (c - x) := by rw [map_sub]; abel
    have h2 : ‖(p + Q c) - (p + Q x)‖ < 1 / 2 := by
      rw [e, Q.norm_map, ← dist_eq_norm, dist_comm]; exact hx
    have h3 : 3 ≤ ‖p + Q x‖ := by linarith [norm_sub_norm_le (p + Q c) (p + Q x)]
    simp only [W, articleAuxiliaryRadialOmegaAmbient, articleAuxiliaryRadialOmegaProfile]
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul, Real.exp_zero]
  refine ⟨contDiffOn_const.congr one, fun j _ x hx => ?_, ?_⟩
  · rw [((Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) one).iteratedFDeriv ℝ j).eq_of_nhds]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [norm_iteratedFDeriv_zero, norm_one]; exact hK
    · rw [iteratedFDeriv_const_of_ne hj.ne', Pi.zero_apply, norm_zero]; linarith
  · rw [one c (mem_ball_self (by norm_num)), mul_one]; exact hK


end Bridges
end Steklov.Realization.Analytic.Jets
