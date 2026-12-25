module

public import SteklovLean.Realization.Finite.BoundaryHeightTransfer
public import SteklovLean.Realization.Finite.EndReflection
public import SteklovLean.Realization.Finite.LowerStripField

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.UpperStrip
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem radial_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 →
      ∀ x : ℝ, 0 ≤ x →
        |iteratedDeriv n (upsilon (realizationCriticalParameter d))
          (Real.artanh (realizationCriticalParameter d) + x)| ≤ C * (1+x) := by
  classical
  have hWexists (m : ℕ) : ∃ W : ℝ, 0 < W ∧ ∀ t : ℝ, 0 ≤ t →
      |iteratedDeriv m radialW t| ≤ W := by
    cases m with
    | zero =>
        exact ⟨1, by norm_num, fun t _ => radialW_abs_le_one t⟩
    | succ m =>
        obtain ⟨W, hW, hbound⟩ := radialW_iteratedDeriv_succ_exp_bound m
        refine ⟨W, hW, ?_⟩
        intro t ht
        have hexp : Real.exp (-2 * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        exact (hbound t).trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hW.le)
  choose W hWpos hWbound using hWexists
  have hWsum_nonneg : 0 ≤ ∑ m ∈ Finset.range (n + 1), W m :=
    Finset.sum_nonneg (fun m hm => (hWpos m).le)
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * 2 * (∑ m ∈ Finset.range (n + 1), W m), ?_, ?_⟩
  · have hterms : ∀ i ∈ Finset.range (n + 1),
        0 ≤ (n.choose i : ℝ) * 2 * (∑ m ∈ Finset.range (n + 1), W m) := by
      intro i hi
      positivity
    have hs := Finset.sum_nonneg hterms
    linarith
  intro d hd0 hdhalf x hx0
  let c := realizationCriticalParameter d
  let t₀ := Real.artanh c
  have hc := realizationCriticalParameter_mem_Ioo ⟨hd0, by linarith⟩
  have hcpos : 0 < c := hc.1
  have hcupper : c ≤ 1 := hc.2.le
  have hcrit : criticality c = d :=
    realizationCriticalParameter_criticality (by linarith : d ≤ 1)
  have ht₀ : 0 ≤ t₀ := Real.artanh_nonneg hcpos.le
  have ht : 0 ≤ t₀ + x := by dsimp [t₀]; linarith
  let affine : ℝ → ℝ := fun t => 2 * c - d * (t - t₀)
  have hfun : upsilon c = fun t => d + affine t * radialW t := by
    funext t
    rw [upsilon, hcrit]
  have hderivAffine : deriv affine = fun _ : ℝ => -d := by
    funext t
    have h := (((hasDerivAt_id t).sub_const t₀).const_mul (-d)).add_const (2 * c)
    have hEq : (fun s : ℝ => 2 * c - d * (s - t₀)) =
        fun s => (-d) * (s - t₀) + 2 * c := by
      funext s
      ring
    rw [show affine = fun s : ℝ => 2 * c - d * (s - t₀) from rfl, hEq]
    simp
  have hAffine : |affine (t₀ + x)| ≤ 2*(1+x) := by
    have harg : (t₀ + x) - t₀ = x := by ring
    change |2 * c - d * ((t₀ + x) - t₀)| ≤ 2*(1+x)
    rw [harg, abs_le]
    constructor <;> nlinarith [hd0, hx0, hcpos.le, hcupper]
  have hAffineDeriv (i : ℕ) :
      |iteratedDeriv i affine (t₀ + x)| ≤ 2*(1+x) := by
    cases i with
    | zero => simpa only [iteratedDeriv_zero] using hAffine
    | succ i =>
        rw [iteratedDeriv_succ', hderivAffine, iteratedDeriv_const]
        split_ifs <;> norm_num <;> nlinarith [abs_of_pos hd0, hdhalf]
  let Wsum : ℝ := ∑ m ∈ Finset.range (n + 1), W m
  have hWsumpos : 0 < Wsum := by
    have hmem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hle : W 0 ≤ Wsum := Finset.single_le_sum
      (fun m hm => (hWpos m).le) hmem
    exact (hWpos 0).trans_le (by simpa [Wsum] using hle)
  have hWle (i : ℕ) (hi : i ∈ Finset.range (n + 1)) : W (n - i) ≤ Wsum := by
    have hin : i ≤ n := by simp only [Finset.mem_range] at hi; omega
    have hmem : n - i ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n i))
    exact Finset.single_le_sum (fun m hm => (hWpos m).le) hmem
  have hprod :
      |iteratedDeriv n (affine * radialW) (t₀ + x)| ≤
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (2*(1+x)) * Wsum := by
    have hAcont : ContDiffAt ℝ n affine (t₀ + x) := by
      have hA : ContDiff ℝ ∞ affine := by dsimp [affine]; fun_prop
      exact hA.contDiffAt.of_le (by simp)
    have hWcont : ContDiffAt ℝ n radialW (t₀ + x) := by
      have hWsmooth : ContDiff ℝ ∞ radialW := by fun_prop
      exact hWsmooth.contDiffAt.of_le (by simp)
    rw [iteratedDeriv_mul hAcont hWcont]
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) * iteratedDeriv i affine (t₀ + x) *
            iteratedDeriv (n - i) radialW (t₀ + x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (2*(1+x)) * Wsum := by
        apply Finset.sum_le_sum
        intro i hi
        have hchoose : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
        have hWi := (hWbound (n - i) (t₀ + x) ht).trans (hWle i hi)
        rw [abs_mul, abs_mul, abs_of_nonneg hchoose]
        calc
          ((n.choose i : ℝ) * |iteratedDeriv i affine (t₀ + x)|) *
              |iteratedDeriv (n - i) radialW (t₀ + x)|
              ≤ ((n.choose i : ℝ) * (2*(1+x))) * Wsum := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (hAffineDeriv i) hchoose
            · exact hWi
            · exact abs_nonneg _
            · positivity
          _ = (n.choose i : ℝ) * (2*(1+x)) * Wsum := by ring
  have hconst : ContDiffAt ℝ n (fun _ : ℝ => d) (t₀ + x) := contDiffAt_const
  have hproduct : ContDiffAt ℝ n (affine * radialW) (t₀ + x) := by
    have ha : ContDiffAt ℝ n affine (t₀ + x) := by
      have hA : ContDiff ℝ ∞ affine := by dsimp [affine]; fun_prop
      exact hA.contDiffAt.of_le (by simp)
    have hw : ContDiffAt ℝ n radialW (t₀ + x) := by
      have hWsmooth : ContDiff ℝ ∞ radialW := by fun_prop
      exact hWsmooth.contDiffAt.of_le (by simp)
    exact ha.mul hw
  have hadd : (fun t : ℝ => d + affine t * radialW t) =
      (fun _ : ℝ => d) + affine * radialW := by funext t; rfl
  rw [hfun, hadd, iteratedDeriv_add hconst hproduct]
  calc
    |iteratedDeriv n (fun _ : ℝ => d) (t₀ + x) +
        iteratedDeriv n (affine * radialW) (t₀ + x)| ≤
        |iteratedDeriv n (fun _ : ℝ => d) (t₀ + x)| +
          |iteratedDeriv n (affine * radialW) (t₀ + x)| := abs_add_le _ _
    _ ≤ 1 + ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (2*(1+x)) * Wsum := by
      have hconstbound : |iteratedDeriv n (fun _ : ℝ => d) (t₀ + x)| ≤ 1 := by
        cases n with
        | zero =>
            simp only [iteratedDeriv_zero]
            rw [abs_of_nonneg hd0.le]
            linarith
        | succ n => simp [iteratedDeriv_const]
      exact add_le_add hconstbound hprod
    _ ≤ (1 + ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * 2 * Wsum) * (1+x) := by
      rw [add_mul, Finset.sum_mul]
      apply add_le_add (by linarith)
      exact Finset.sum_le_sum fun i _ => le_of_eq (by ring)

theorem background (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 →
      ∀ a t θ : ℝ, Real.artanh (realizationCriticalParameter d) ≤ t →
      ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ => a/d * upsilon (realizationCriticalParameter d) z.1)
        (t,θ)‖ ≤ |a|/d*C*(1+t) := by
  obtain ⟨C,hC,h⟩ := radial_bound n
  refine ⟨C,hC,?_⟩
  intro d hd hd1 a t θ ht
  let c := realizationCriticalParameter d
  have hh := h d hd hd1 (t-Real.artanh c) (sub_nonneg.mpr ht)
  change |iteratedDeriv n (upsilon c) (Real.artanh c + (t-Real.artanh c))| ≤ C*(1+(t-Real.artanh c)) at hh
  rw [add_sub_cancel] at hh
  let f := fun u : ℝ => a/d * upsilon c u
  let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hf : ContDiffAt ℝ ∞ f (L (t,θ)) := by unfold f; fun_prop
  apply (linearPullback_iteratedFDeriv_norm_bound_at L n (t,θ) hf).trans
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_fst_le ..)))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  unfold f
  rw [iteratedDeriv_const_mul_field,abs_mul,abs_div,abs_of_pos hd]
  have hc : 0 < c := (realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩).1
  rw [mul_assoc (|a|/d)]
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (by linarith [Real.artanh_nonneg hc.le]) hC.le)) (by positivity)

open LowerStrip (field angle weighted interior_eq)
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Full normalized field estimate on the infinite end, retaining the separate weights. -/
theorem bound (n : ℕ) :
    ∃ U B C D : ℝ, 0 < U ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c I J,
      (∀ i, realizationCriticalHeight d - 1 ≤ ((A.fullPole i).1.1 : ℝ)) →
      (∀ i, ((A.fullPole i).1.1 : ℝ) ≤ realizationCriticalHeight d + 1) →
      ∀ (t θ : ℝ) (ht : Real.artanh c ≤ t), realizationCriticalHeight d + 2 ≤ t →
      field d A (t,θ) = normalizedFiniteDoublingField d A (⟨t,ht⟩,(θ : AddCircle (2*Real.pi))) ∧
      ContDiffAt ℝ ∞ (field d A) (t,θ) ∧
      ‖iteratedFDeriv ℝ n (field d A) (t,θ)‖ ≤
        |A.background|/d*U*(1+t) + (∑ j, |A.boundaryWeight j|)*(B/(2*d)+C) +
          (∑ i, |A.fullWeight i|)*(D*(1+t)) := by
  obtain ⟨U,hU,hu⟩ := background n
  obtain ⟨B,C,hB,hC,hb⟩ := BoundaryCollar.critical_bound n
  obtain ⟨D,hD,hi⟩ := EndInterior.critical_bound n
  refine ⟨U,B,C,D,hU,hB,hC,hD,?_⟩
  filter_upwards [hi,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hI hd hd1
  intro c A hA hA' t θ ht ht'
  change 0 < d at hd
  let β := fun j => -Real.Angle.toReal (A.boundaryAngle j)
  let α := fun i => -Real.Angle.toReal (A.fullPole i).1.2
  let G := fun z : ℝ × ℝ => BoundaryCollar.field c z.1 z.2
  let H := fun i => BulkInterior.extensionField c (A.fullPole i).1.1
  have hx : 1 ≤ t - Real.artanh c := by
    unfold realizationCriticalHeight at ht'
    unfold c
    linarith [Real.log_nonneg (show 1 ≤ 1/d from (le_div_iff₀ hd).mpr (by linarith))]
  have hb' (j : J) := hb d hd hd1.le t (β j+θ) 1 ht one_pos le_rfl
    (hx.trans (le_add_of_nonneg_right (norm_nonneg _)))
  simp only [one_pow,div_one] at hb'
  have hi' (i : I) := hI _ (hA i) (hA' i) t (α i+θ) ht'
  have hG := weighted n A.boundaryWeight β (fun _ => G) t θ (B/(2*d)+C)
    (fun j => (hb' j).2)
  have hH := weighted n A.fullWeight α H t θ (D*(1+t)) (fun i => (hi' i).2)
  have hF : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => A.background/d * upsilon c z.1) (t,θ) := by fun_prop
  refine ⟨?_,(hF.add hG.1).add hH.1,?_⟩
  · unfold field normalizedFiniteDoublingField
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro j _
      have he := (hb' j).1 (A.boundaryAngle j)
      rw [boundaryCylinderPolePullback,dite_eq_left ht] at he
      unfold β at he
      rw [angle] at he
      exact congrArg (A.boundaryWeight j * ·) he
    · apply Finset.sum_congr rfl
      intro i _
      have he := (hi' i).1 (A.fullPole i).1.2
      exact congrArg (A.fullWeight i * ·) (he.trans (interior_eq (A.fullPole i) t θ ht))
  · unfold field
    rw [fun_iteratedFDeriv_add_apply ((hF.add hG.1).of_le (by simp)) (hH.1.of_le (by simp)),
      fun_iteratedFDeriv_add_apply (hF.of_le (by simp)) (hG.1.of_le (by simp))]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hu d hd hd1.le _ _ _ ht) hG.2)) hH.2)


