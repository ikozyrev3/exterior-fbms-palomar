module

public import SteklovLean.Realization.Finite.DigammaSeries
public import SteklovLean.Realization.Finite.RegularPolygonForceEquilibrium

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual source vertex is the corresponding power of the genuine
primitive complex n-th root, with the original real phase retained. -/
theorem regularPolygonVertex_eq_primitive_power (n : ℕ) [NeZero n] (j : ZMod n) :
    regularPolygonVertex n j = (Complex.exp (2*Real.pi*Complex.I/(n:ℂ)))^j.val := by
  rw [regularPolygonVertex,← Complex.exp_nat_mul]
  congr 1
  unfold regularPolygonPhase
  push_cast
  ring

/-- Exact Fourier selection on the ORIGINAL polygon: all frequencies not
divisible by n cancel, including frequency zero and the singleton polygon. -/
theorem regularPolygonVertex_power_sum (n : ℕ) [NeZero n] (k : ℕ) :
    (∑ j : ZMod n, (regularPolygonVertex n j)^k) = if n ∣ k then (n:ℂ) else 0 := by
  classical
  let z := Complex.exp (2*Real.pi*Complex.I/(n:ℂ))
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hsum : (∑ j : ZMod n, (regularPolygonVertex n j)^k) =
      ∑ r ∈ Finset.range n, (z^k)^r := by
    calc
      _ = ∑ j : ZMod n, (z^k)^j.val := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [regularPolygonVertex_eq_primitive_power,← pow_mul,← pow_mul,Nat.mul_comm]
      _ = _ := by
        cases n with
        | zero => exact False.elim (NeZero.ne 0 rfl)
        | succ n => exact Fin.sum_univ_eq_sum_range _ _
  rw [hsum]
  split_ifs with h
  · rw [(hz.pow_eq_one_iff_dvd k).mpr h]
    simp
  · have hne : z^k ≠ 1 := (hz.pow_eq_one_iff_dvd k).not.mpr h
    have hpow : (z^k)^n = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    have hh := mul_neg_geom_sum (z^k) n
    rw [hpow,sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

/-- Cosine and sine sums, in the exact source real angular coordinates. -/
theorem regularPolygon_harmonic_sums (n : ℕ) [NeZero n] (k : ℕ) :
    (∑ j : ZMod n, Real.cos ((k:ℝ)*regularPolygonPhase n j)) =
      (if n ∣ k then (n:ℝ) else 0) ∧
    (∑ j : ZMod n, Real.sin ((k:ℝ)*regularPolygonPhase n j)) = 0 := by
  have he (j : ZMod n) : (regularPolygonVertex n j)^k =
      Complex.exp ((((k:ℝ)*regularPolygonPhase n j : ℝ):ℂ)*Complex.I) := by
    rw [regularPolygonVertex,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h := regularPolygonVertex_power_sum n k
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.re_sum,he,Complex.exp_ofReal_mul_I_re,apply_ite,Complex.natCast_re,Complex.zero_re] at hre
  simp only [Complex.im_sum,he,Complex.exp_ofReal_mul_I_im,apply_ite,Complex.natCast_im,Complex.zero_im,ite_self] at him
  refine ⟨?_,him⟩
  by_cases hdiv : n ∣ k <;> simpa only [hdiv,ite_true,ite_false] using hre

/-- Exact shifted cosine selection: the polygon sum keeps precisely the
multiples of n, with the correct factor n and original observation phase. -/
theorem regularPolygon_shifted_cosine_sum (n : ℕ) [NeZero n] (k : ℕ) (theta : ℝ) :
    (∑ j : ZMod n, Real.cos ((k:ℝ)*(theta-regularPolygonPhase n j))) =
      if n ∣ k then (n:ℝ)*Real.cos ((k:ℝ)*theta) else 0 := by
  have he (j : ZMod n) : Real.cos ((k:ℝ)*(theta-regularPolygonPhase n j)) =
      Real.cos ((k:ℝ)*theta)*Real.cos ((k:ℝ)*regularPolygonPhase n j)+
        Real.sin ((k:ℝ)*theta)*Real.sin ((k:ℝ)*regularPolygonPhase n j) := by
    rw [mul_sub,Real.cos_sub]
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    (regularPolygon_harmonic_sums n k).1,(regularPolygon_harmonic_sums n k).2]
  split_ifs <;> ring

/-- Exact polygon selection for one ORIGINAL regular Fourier summand. -/
theorem regularPolygon_diagonalTerm_sum (n : ℕ) [NeZero n] (a theta : ℝ) (k : ℕ) :
    (∑ j : ZMod n, boundaryKernelDiagonalTerm a (theta-regularPolygonPhase n j) k) =
      if n ∣ k+1 then (n:ℝ)*boundaryKernelDiagonalTerm a theta k else 0 := by
  let m : ℝ := ((k+1:ℕ):ℝ)
  calc
    _ = (a/(m*(m+a)))*∑ j : ZMod n, Real.cos (m*(theta-regularPolygonPhase n j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold boundaryKernelDiagonalTerm
      dsimp [m]
      ring
    _ = _ := by
      rw [regularPolygon_shifted_cosine_sum n (k+1) theta]
      split_ifs
      · dsimp [boundaryKernelDiagonalTerm,m]
        ring
      · ring

/-- Only absolutely convergent regular corrections are interchanged with
the finite polygon sum. No conditional Fourier summation order is changed. -/
theorem regularPolygon_regularCorrection_filtered_series (n : ℕ) [NeZero n]
    {a : ℝ} (ha : -1<a) (theta : ℝ) :
    (∑ j : ZMod n, boundaryKernelRegularCorrection a (theta-regularPolygonPhase n j)) =
      ∑' k : ℕ, if n ∣ k+1 then (n:ℝ)*boundaryKernelDiagonalTerm a theta k else 0 := by
  have hh := (Summable.tsum_finsetSum (s := (Finset.univ : Finset (ZMod n)))
    (fun j hj => boundaryKernelDiagonalTerm_summable ha (theta-regularPolygonPhase n j))).symm
  unfold boundaryKernelRegularCorrection
  rw [hh]
  exact tsum_congr (fun k => regularPolygon_diagonalTerm_sum n a theta k)

/-- Exact downsampling of the ORIGINAL regular correction at all phases.
This is the b-vertex Fourier identity used in the source genus-zero proof. -/
theorem regularPolygon_regularCorrection_sum (n : ℕ) [NeZero n]
    {a : ℝ} (ha : -1<a) (theta : ℝ) :
    (∑ j : ZMod n, boundaryKernelRegularCorrection a (theta-regularPolygonPhase n j)) =
      boundaryKernelRegularCorrection (a/(n:ℝ)) ((n:ℝ)*theta) := by
  classical
  rw [regularPolygon_regularCorrection_filtered_series n ha theta]
  let f : ℕ → ℝ := fun k => if n ∣ k+1 then (n:ℝ)*boundaryKernelDiagonalTerm a theta k else 0
  let phi : ℕ → ℕ := fun r => n*(r+1)-1
  have hn : 0<n := NeZero.pos n
  have hfreq (r : ℕ) : phi r+1 = n*(r+1) := by
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne n) (by omega)))
  have hinj : Function.Injective phi := by
    intro r s hrs
    have heq : n*(r+1)=n*(s+1) := by rw [← hfreq r,← hfreq s,hrs]
    have hh := mul_left_cancel₀ (NeZero.ne n) heq
    omega
  have hsupp : Function.support f ⊆ Set.range phi := by
    intro k hk
    have hdiv : n ∣ k+1 := by
      by_contra h
      exact hk (by simp only [f,ite_eq_right h])
    obtain ⟨q,hq⟩ := hdiv
    have hqpos : 0<q := by
      by_contra h
      have hz : q=0 := by omega
      have heq : k+1=0 := by simpa only [hz,mul_zero] using hq
      omega
    refine ⟨q-1,?_⟩
    dsimp [phi]
    rw [Nat.sub_add_cancel (by omega : 1≤q),← hq]
    omega
  have hreindex := hinj.tsum_eq hsupp
  change (∑' k, f k) = _
  rw [← hreindex]
  unfold boundaryKernelRegularCorrection
  apply tsum_congr
  intro r
  have hdiv : n ∣ phi r+1 := by rw [hfreq]; exact dvd_mul_right n (r+1)
  simp only [f,ite_eq_left hdiv,boundaryKernelDiagonalTerm]
  have hreal : ((phi r+1:ℕ):ℝ) = (n:ℝ)*((r+1:ℕ):ℝ) := by exact_mod_cast hfreq r
  rw [hreal]
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hm1 : (1:ℝ)≤((r+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
  have hden : (n:ℝ)*((r+1:ℕ):ℝ)+a ≠ 0 := by nlinarith
  have hscale : -1<a/(n:ℝ) := (lt_div_iff₀ hnr).mpr (by nlinarith)
  have hden' : ((r+1:ℕ):ℝ)+a/(n:ℝ) ≠ 0 := by linarith
  have hangle : ((n:ℝ)*((r+1:ℕ):ℝ))*theta = ((r+1:ℕ):ℝ)*((n:ℝ)*theta) := by ring
  rw [hangle]
  field_simp [hnr.ne',hden,hden']

/-- The original regular correction depends only on the native circle angle. -/
theorem boundaryKernelRegularCorrection_eq_of_coe_eq (a theta psi : ℝ)
    (h : (theta : Real.Angle)=(psi : Real.Angle)) :
    boundaryKernelRegularCorrection a theta = boundaryKernelRegularCorrection a psi := by
  unfold boundaryKernelRegularCorrection
  apply tsum_congr
  intro k
  unfold boundaryKernelDiagonalTerm
  rw [← angle_harmonic_cos_coe,← angle_harmonic_cos_coe,h]

/-- Exact regular correction of the entire polygon at EVERY original centre. -/
theorem regularPolygon_regularCorrection_at_vertex (n : ℕ) [NeZero n]
    {a : ℝ} (ha : -1<a) (i : ZMod n) :
    (∑ j : ZMod n, boundaryKernelRegularCorrection a
      (regularPolygonPhase n i-regularPolygonPhase n j)) =
      boundaryKernelRegularCorrection (a/(n:ℝ)) 0 := by
  rw [regularPolygon_regularCorrection_sum n ha]
  apply boundaryKernelRegularCorrection_eq_of_coe_eq
  rw [Real.Angle.coe_zero]
  rw [Real.Angle.coe_eq_zero_iff]
  refine ⟨(i.val:ℤ),?_⟩
  simp only [zsmul_eq_mul,Int.cast_natCast]
  unfold regularPolygonPhase
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp [hn]

/-- The regular NONLOGARITHMIC correction of the ACTUAL polygon pole sum
is EXACTLY the source E_b(c), including both original Robin shifts. -/
theorem regularPolygon_article_regular_correction_sum (n : ℕ) [NeZero n]
    {c : ℝ} (hc : 0<c) (hc1 : c<1) (i : ZMod n) :
    (∑ j : ZMod n, (1/2:ℝ)*
      (boundaryKernelRegularCorrection (c-Real.sqrt (1-c^2))
          (regularPolygonPhase n i-regularPolygonPhase n j)+
        boundaryKernelRegularCorrection (c+Real.sqrt (1-c^2))
          (regularPolygonPhase n i-regularPolygonPhase n j))) = genusZeroCorrection n c := by
  obtain ⟨hm,hp⟩ := boundaryShiftKernel_indices hc hc1
  rw [← Finset.mul_sum,Finset.sum_add_distrib,
    regularPolygon_regularCorrection_at_vertex n hm i,
    regularPolygon_regularCorrection_at_vertex n hp i]
  exact (genusZeroCorrection_eq_scaled_regular_corrections n hc hc1).symm

end SteklovLean.Realization.Finite


