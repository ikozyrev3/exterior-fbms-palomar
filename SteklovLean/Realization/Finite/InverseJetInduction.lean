module

public import SteklovLean.Realization.Finite.NativeInverseDerivative

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Finitely many orderwise eventual uniform bounds admit one common
constant and one common parameter threshold. -/
theorem eventual_uniform_finite_orders {P Q : Type*} (l : Filter P)
    (U : Set Q) (H : P → Q → ℕ → ℝ)
    (h : ∀ n, ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in l, ∀ q ∈ U, H p q n ≤ C) :
    ∀ n, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in l, ∀ q ∈ U, ∀ i ≤ n, H p q i ≤ C := by
  intro n
  induction n with
  | zero =>
    obtain ⟨C,hC,hb⟩ := h 0
    refine ⟨max C 1,le_max_right _ _,?_⟩
    filter_upwards [hb] with p hp
    intro q hq i hi
    have : i = 0 := by omega
    subst i
    exact (hp q hq).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨C,hC,hb⟩ := ih
    obtain ⟨D,hD,hd⟩ := h (n+1)
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    filter_upwards [hb,hd] with p hp hpd
    intro q hq i hi
    by_cases hin : i ≤ n
    · exact (hp q hq i hin).trans (le_max_left _ _)
    · have : i = n+1 := by omega
      subst i
      exact (hpd q hq).trans (le_max_right _ _)

/-- Quantitative composition induction for smooth families satisfying the
ACTUAL differentiated inverse identity. Forward jets and inversion jets are
inputs, but no higher inverse-family derivative bound is assumed. -/
theorem inverse_family_uniform_jets_of_derivative_identity
    {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : Filter P) (U : Set F) (hU : IsOpen U)
    (f : P → E → F) (g : P → F → E)
    (hs : ∀ᶠ p in l, ∀ q ∈ U,
      ContDiffAt ℝ ∞ (g p) q ∧ ContDiffAt ℝ ∞ (f p) (g p q) ∧
      ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E))
        (fderiv ℝ (f p) (g p q)) ∧
      fderiv ℝ (g p) q = ContinuousLinearMap.inverse (fderiv ℝ (f p) (g p q)))
    (hz : ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in l, ∀ q ∈ U, ‖g p q‖ ≤ C)
    (hf : ∀ n, ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in l, ∀ q ∈ U,
      ‖iteratedFDeriv ℝ n (f p) (g p q)‖ ≤ C)
    (hi : ∀ n, ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in l, ∀ q ∈ U,
      ‖iteratedFDeriv ℝ n
        (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E))
        (fderiv ℝ (f p) (g p q))‖ ≤ C) :
    ∀ n, ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in l, ∀ q ∈ U,
      ‖iteratedFDeriv ℝ n (g p) q‖ ≤ C := by
  have hfall := eventual_uniform_finite_orders l U
    (fun p q n => ‖iteratedFDeriv ℝ n (f p) (g p q)‖) hf
  have hiall := eventual_uniform_finite_orders l U
    (fun p q n => ‖iteratedFDeriv ℝ n
      (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E))
      (fderiv ℝ (f p) (g p q))‖) hi
  suffices hall : ∀ n, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in l, ∀ q ∈ U,
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i (g p) q‖ ≤ C by
    intro n
    obtain ⟨C,hC,hb⟩ := hall n
    exact ⟨C,by linarith,hb.mono (fun p hp q hq => hp q hq n le_rfl)⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨C,hC,hb⟩ := hz
    refine ⟨max C 1,le_max_right _ _,?_⟩
    filter_upwards [hb] with p hp
    intro q hq i hi
    have : i = 0 := by omega
    subst i
    rw [norm_iteratedFDeriv_zero]
    exact (hp q hq).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨D,hD,hg⟩ := ih
    obtain ⟨A,hA,ha⟩ := hfall (n+1)
    obtain ⟨B,hB,hb⟩ := hiall n
    let V : ℝ := (n.factorial : ℝ) * A * D^n
    have hV : 1 ≤ V := by
      have hn : (1:ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
      have hd : (1:ℝ) ≤ D^n := one_le_pow₀ hD
      have hprod : (1:ℝ) ≤ (n.factorial : ℝ)*A := by nlinarith
      dsimp [V]
      nlinarith [mul_nonneg (sub_nonneg.mpr hprod) (sub_nonneg.mpr hd)]
    let K : ℝ := (n.factorial : ℝ) * B * V^n
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨max D K,hD.trans (le_max_left _ _),?_⟩
    filter_upwards [hs,hg,ha,hb] with p hp hgp hap hbp
    intro q hq i hin
    by_cases hin' : i ≤ n
    · exact (hgp q hq i hin').trans (le_max_left _ _)
    have hieq : i = n+1 := by omega
    subst i
    obtain ⟨hgs,hfs,his,heq⟩ := hp q hq
    let a := fderiv ℝ (f p)
    let H := a ∘ g p
    have has : ContDiffAt ℝ ∞ a (g p q) := hfs.fderiv_right (by simp)
    have hHs : ContDiffAt ℝ ∞ H q := has.comp q hgs
    have hHbound : ∀ j ≤ n, ‖iteratedFDeriv ℝ j H q‖ ≤ V := by
      intro j hj
      have hjb := norm_iteratedFDeriv_comp_le_of_contDiffAt j hgs has A D
        (fun k hk => by
          dsimp [a]
          rw [norm_iteratedFDeriv_fderiv]
          exact hap q hq (k+1) (by omega))
        (fun k hk hkj => (hgp q hq k (hkj.trans hj)).trans (le_self_pow₀ hD (by omega)))
      apply hjb.trans
      dsimp [V]
      gcongr
    have hcomp := norm_iteratedFDeriv_comp_le_of_contDiffAt n hHs his B V
      (fun j hj => hbp q hq j hj)
      (fun j hj hjn => (hHbound j hjn).trans (le_self_pow₀ hV (by omega)))
    have hevent : fderiv ℝ (g p) =ᶠ[𝓝 q]
        (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E)) ∘ H := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact (hp y hy).2.2.2
    have hjet := hevent.iteratedFDeriv (𝕜 := ℝ) n
    have hjetq := hjet.self_of_nhds
    rw [← norm_iteratedFDeriv_fderiv, hjetq]
    exact hcomp.trans (le_max_right D K)

/-- ALL derivatives of the SAME genuine native inverse are uniformly bounded
on ONE fixed target ball, chosen before the order. The conclusion is about
the inverse family itself, not merely operator inversion. -/
theorem polygonDoublingNativeInverse_uniform_all_jets
    (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r delta B C : ℝ, 0 < r ∧ 0 < delta ∧ 0 < B ∧ 0 < C ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q : IndependentDoublingResiduals gamma b, ‖q‖ < delta →
        ContDiffAt ℝ ∞ (polygonDoublingNativeInverse gamma b r d) q ∧
        ‖polygonDoublingNativeInverse gamma b r d q‖ ≤ B*‖q‖+C*(d*Real.log (1/d)) ∧
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b (polygonDoublingNativeInverse gamma b r d q) ∧
          criticalDoublingResidualMap d z = q) ∧
      ∀ n : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ q : IndependentDoublingResiduals gamma b, ‖q‖ < delta →
          ‖iteratedFDeriv ℝ n (polygonDoublingNativeInverse gamma b r d) q‖ ≤ K := by
  obtain ⟨r,delta,B,C,hr,hdelta,hB,hC,hbase,hjets⟩ :=
    polygonDoublingNativeInverse_operator_inverse_uniform_jets gamma b
  have hstruct : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ q ∈ Metric.ball
      (0 : IndependentDoublingResiduals gamma b) delta,
      ContDiffAt ℝ ∞ (polygonDoublingNativeInverse gamma b r d) q ∧
      ContDiffAt ℝ ∞ (polygonDoublingNativeResidualChart gamma b d)
        (polygonDoublingNativeInverse gamma b r d q) ∧
      ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse :
        (DoublingInputVariations gamma b →L[ℝ] IndependentDoublingResiduals gamma b) →
        (IndependentDoublingResiduals gamma b →L[ℝ] DoublingInputVariations gamma b))
        (fderiv ℝ (polygonDoublingNativeResidualChart gamma b d)
          (polygonDoublingNativeInverse gamma b r d q)) ∧
      fderiv ℝ (polygonDoublingNativeInverse gamma b r d) q =
        ContinuousLinearMap.inverse (fderiv ℝ (polygonDoublingNativeResidualChart gamma b d)
          (polygonDoublingNativeInverse gamma b r d q)) := by
    filter_upwards [hbase] with d hd
    intro q hq
    have hq' : ‖q‖ < delta := by simpa only [Metric.mem_ball,dist_zero_right] using hq
    have hh := hd q hq'
    obtain ⟨z,hz,hm,hfs⟩ := hh.2.2.2.2.2
    exact ⟨hh.1,hfs,operator_inverse_contDiffAt_of_lower_bound
      (doublingInputOutput_finrank_eq gamma b) _ B hh.2.2.2.2.1,hh.2.2.2.1⟩
  have hzero : ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ q ∈ Metric.ball (0 : IndependentDoublingResiduals gamma b) delta,
        ‖polygonDoublingNativeInverse gamma b r d q‖ ≤ K := by
    refine ⟨B*delta+1,by positivity,?_⟩
    have ht : Tendsto (fun d : ℝ => C*(d*Real.log (1/d))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using realizationCriticalErrorScale_tendsto_zero.const_mul C
    filter_upwards [hbase,ht.eventually_lt_const (by norm_num : (0:ℝ)<1)] with d hd he
    intro q hq
    have hq' : ‖q‖ < delta := by simpa only [Metric.mem_ball,dist_zero_right] using hq
    have hh := (hd q hq').2.2.1
    nlinarith
  have hforward : ∀ n, ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ q ∈ Metric.ball (0 : IndependentDoublingResiduals gamma b) delta,
        ‖iteratedFDeriv ℝ n (polygonDoublingNativeResidualChart gamma b d)
          (polygonDoublingNativeInverse gamma b r d q)‖ ≤ K := by
    intro n
    obtain ⟨K,hK,hb⟩ := hjets n
    refine ⟨K,hK,hb.mono ?_⟩
    intro d hd q hq
    exact (hd q (by simpa only [Metric.mem_ball,dist_zero_right] using hq)).2
  have hinversion : ∀ n, ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ q ∈ Metric.ball (0 : IndependentDoublingResiduals gamma b) delta,
        ‖iteratedFDeriv ℝ n (ContinuousLinearMap.inverse :
          (DoublingInputVariations gamma b →L[ℝ] IndependentDoublingResiduals gamma b) →
          (IndependentDoublingResiduals gamma b →L[ℝ] DoublingInputVariations gamma b))
          (fderiv ℝ (polygonDoublingNativeResidualChart gamma b d)
            (polygonDoublingNativeInverse gamma b r d q))‖ ≤ K := by
    intro n
    obtain ⟨K,hK,hb⟩ := hjets n
    refine ⟨K,hK,hb.mono ?_⟩
    intro d hd q hq
    exact (hd q (by simpa only [Metric.mem_ball,dist_zero_right] using hq)).1
  have hall := inverse_family_uniform_jets_of_derivative_identity (𝓝[>] (0:ℝ))
    (Metric.ball 0 delta) Metric.isOpen_ball
    (polygonDoublingNativeResidualChart gamma b)
    (polygonDoublingNativeInverse gamma b r) hstruct hzero hforward hinversion
  refine ⟨r,delta,B,C,hr,hdelta,hB,hC,?_,?_⟩
  · filter_upwards [hbase] with d hd
    intro q hq
    obtain ⟨z,hz,hm,hfs⟩ := (hd q hq).2.2.2.2.2
    exact ⟨(hd q hq).1,(hd q hq).2.2.1,z,hz,hm⟩
  · intro n
    obtain ⟨K,hK,hb⟩ := hall n
    refine ⟨K,hK,hb.mono ?_⟩
    intro d hd q hq
    exact hd q (by simpa only [Metric.mem_ball,dist_zero_right] using hq)

/-- ALL prescribed-force derivatives of the SAME actual force variation
are uniformly bounded on one fixed open force ball. -/
theorem polygonDoublingForceVariation_uniform_all_jets
    (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r delta B C : ℝ, 0 < r ∧ 0 < delta ∧ 0 < B ∧ 0 < C ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces gamma b, ‖F‖ < delta →
        ContDiffAt ℝ ∞ (polygonDoublingForceVariation gamma b r d) F ∧
        ‖polygonDoublingForceVariation gamma b r d F‖ ≤ B*‖F‖+C*(d*Real.log (1/d)) ∧
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b (polygonDoublingForceVariation gamma b r d F) ∧
          criticalDoublingResidualMap d z = (0,0,F)) ∧
      ∀ n : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ F : IndependentDoublingForces gamma b, ‖F‖ < delta →
          ‖iteratedFDeriv ℝ n (polygonDoublingForceVariation gamma b r d) F‖ ≤ K := by
  obtain ⟨r,delta,B,C,hr,hdelta,hB,hC,hbase,hjets⟩ := polygonDoublingNativeInverse_uniform_all_jets gamma b
  let L : IndependentDoublingForces gamma b →L[ℝ] IndependentDoublingResiduals gamma b :=
    (0 : IndependentDoublingForces gamma b →L[ℝ] _).prod
      ((0 : IndependentDoublingForces gamma b →L[ℝ] _).prod
        (ContinuousLinearMap.id ℝ (IndependentDoublingForces gamma b)))
  have hLeq : (L : IndependentDoublingForces gamma b → IndependentDoublingResiduals gamma b) =
      polygonDoublingForceTarget gamma b := rfl
  have hnorm (F : IndependentDoublingForces gamma b) : ‖L F‖ = ‖F‖ := by
    change ‖polygonDoublingForceTarget gamma b F‖ = ‖F‖
    simpa only [polygonDoublingForceTarget,sub_zero,Prod.mk_sub_mk,zero_sub,neg_zero] using
      polygonDoublingForceTarget_norm_sub gamma b F 0
  have hLnorm : ‖L‖ ≤ 1 := L.opNorm_le_bound (by norm_num) (fun F => by rw [hnorm,one_mul])
  have hLjet (F : IndependentDoublingForces gamma b) (k : ℕ) (hk : 1 ≤ k) :
      ‖iteratedFDeriv ℝ k L F‖ ≤ (1:ℝ)^k := by
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        have hj := norm_iteratedFDeriv_one (𝕜 := ℝ) (x := F)
          (L : IndependentDoublingForces gamma b → IndependentDoublingResiduals gamma b)
        rw [hj]
        simpa only [L.fderiv,one_pow] using hLnorm
      | succ k =>
        rw [← norm_iteratedFDeriv_fderiv]
        have hd : fderiv ℝ L = fun _ => L := funext (fun x => L.fderiv)
        rw [hd,iteratedFDeriv_succ_const]
        simp
  have hall := eventual_uniform_finite_orders (𝓝[>] (0:ℝ))
    (Metric.ball (0 : IndependentDoublingResiduals gamma b) delta)
    (fun d q n => ‖iteratedFDeriv ℝ n (polygonDoublingNativeInverse gamma b r d) q‖)
    (fun n => by
      obtain ⟨K,hK,hb⟩ := hjets n
      exact ⟨K,hK,hb.mono (fun d hd q hq => hd q
        (by simpa only [Metric.mem_ball,dist_zero_right] using hq))⟩)
  refine ⟨r,delta,B,C,hr,hdelta,hB,hC,?_,?_⟩
  · filter_upwards [hbase] with d hd
    intro F hF
    have hq : ‖L F‖ < delta := by rwa [hnorm]
    have hh := hd (L F) hq
    have hs := hh.1.comp F L.contDiff.contDiffAt
    have hsize := hh.2.1
    change ‖polygonDoublingForceVariation gamma b r d F‖ ≤ B*‖L F‖+C*(d*Real.log (1/d)) at hsize
    rw [hnorm] at hsize
    exact ⟨hs,hsize,hh.2.2⟩
  · intro n
    obtain ⟨A,hA,ha⟩ := hall n
    refine ⟨(n.factorial:ℝ)*A,by positivity,?_⟩
    filter_upwards [hbase,ha] with d hd had
    intro F hF
    have hq : ‖L F‖ < delta := by rwa [hnorm]
    have hh := norm_iteratedFDeriv_comp_le_of_contDiffAt n L.contDiff.contDiffAt
      (hd (L F) hq).1 A 1
      (fun k hk => had (L F)
        (by simpa only [Metric.mem_ball,dist_zero_right] using hq) k hk)
      (fun k hk hkn => hLjet F k hk)
    have heqfun : polygonDoublingNativeInverse gamma b r d ∘ L =
        polygonDoublingForceVariation gamma b r d := by
      rw [hLeq]
      rfl
    rw [heqfun] at hh
    simpa only [one_pow,mul_one] using hh

end SteklovLean.Realization.Finite


