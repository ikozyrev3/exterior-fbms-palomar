module

public import SteklovLean.Realization.Analytic.NeckFamily

@[expose] public section

/-! The necks of a finite family with sources and gauges: `ℒ_cat U = p_F (z₁ cos φ + z₂ sin φ) + q` on full necks and
`ℒ_cat U = z p_H sin φ + q` on half necks. Two solutions differ by a homogeneous family, and lem:neckpart gives one solution with traces in the
spaces of the article. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface MeasureTheory
local instance localInstance_7e810090_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

structure IsFullNeckSolution (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : AngularSource S α) (g : ℝ × ℝ)
    (U : NeckC2HolderJet hS.le α) (z : ℝ × ℝ) : Prop where
  equation : ∀ t : Icc (-S) S, t.val ∈ Ioo (-S) S → ∀ θ, neckCompatibleJacobiSlice U t θ =
    fullCoreSource χ t.val * (z.1 * circleCosine (2 * Real.pi) 1 θ + z.2 * circleSine (2 * Real.pi) 1 θ) + values q (t, θ)
  gauge : ∀ sine : Bool, fullNeckGauge hS U sine = if sine then g.2 else g.1

structure IsHalfNeckSolution (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (q : HalfAngularSource S α) (g : ℝ)
    (U : neckAngularInvariantJetSubmodule hS.le α) (z : ℝ) : Prop where
  equation : ∀ t : Icc (-S) S, t.val ∈ Ioo (-S) S → ∀ x : NeckHalfAngle, neckCompatibleJacobiSlice U.val t (x.val : AddCircle (2 * Real.pi)) =
    halfCoreSource χ t.val * (z * Real.sin x.val) + values q (t, x)
  gauge : halfNeckGauge hS U.val = g

section one
variable {χ : ForceProfileCutoff} {S : ℝ} {hS : 0 < S} {α : ℝ≥0}

theorem fullNeckGauge_add (U V : NeckC2HolderJet hS.le α) (sine : Bool) :
    fullNeckGauge hS (U + V) sine = fullNeckGauge hS U sine + fullNeckGauge hS V sine := by
  unfold fullNeckGauge
  change 2 * continuousAngularMomentCLM sine 1 (neckSourceAngularSliceCLM α _ (U.val.1 + V.val.1)) = _
  rw [map_add, map_add, mul_add]
theorem halfNeckGauge_add (U V : neckAngularInvariantJetSubmodule hS.le α) :
    halfNeckGauge hS (U + V).val = halfNeckGauge hS U.val + halfNeckGauge hS V.val :=
  half_sine_integral_add (neckSourceAngularSliceCLM α ⟨0, by linarith, hS.le⟩ U.val.val.1)
    (neckSourceAngularSliceCLM α ⟨0, by linarith, hS.le⟩ V.val.val.1)

theorem IsFullNeckSolution.add {q : AngularSource S α} {g : ℝ × ℝ} {U V : NeckC2HolderJet hS.le α} {z w : ℝ × ℝ}
    (hU : IsFullNeckSolution χ hS q g U z) (hV : IsFullNeckHomogeneous χ hS V w) : IsFullNeckSolution χ hS q g (U + V) (z + w) := by
  refine ⟨fun t ht θ => ?_, fun sine => ?_⟩
  · rw [neckCompatibleJacobiSlice_add, hU.equation t ht, hV.equation t ht, Prod.fst_add, Prod.snd_add]
    ring
  · rw [fullNeckGauge_add, hU.gauge, hV.gauge, add_zero]
theorem IsHalfNeckSolution.add {q : HalfAngularSource S α} {g : ℝ} {U V : neckAngularInvariantJetSubmodule hS.le α} {z w : ℝ}
    (hU : IsHalfNeckSolution χ hS q g U z) (hV : IsHalfNeckHomogeneous χ hS V w) : IsHalfNeckSolution χ hS q g (U + V) (z + w) := by
  refine ⟨fun t ht x => ?_, ?_⟩
  · refine (neckCompatibleJacobiSlice_add U.val V.val t _).trans ?_
    rw [hU.equation t ht, hV.equation t ht]
    ring
  · exact (halfNeckGauge_add U V).trans (by rw [hU.gauge, hV.gauge, add_zero])

theorem IsFullNeckSolution.sub {q : AngularSource S α} {g : ℝ × ℝ} {U V : NeckC2HolderJet hS.le α} {z w : ℝ × ℝ}
    (hU : IsFullNeckSolution χ hS q g U z) (hV : IsFullNeckSolution χ hS q g V w) : IsFullNeckHomogeneous χ hS (U - V) (z - w) := by
  refine ⟨fun t ht θ => ?_, fun sine => ?_⟩
  · rw [neckCompatibleJacobiSlice_sub, ContinuousMap.sub_apply, hU.equation t ht, hV.equation t ht, Prod.fst_sub, Prod.snd_sub]
    ring
  · have h := fullNeckGauge_add (hS := hS) (U - V) V sine
    rw [sub_add_cancel, hU.gauge, hV.gauge] at h
    linarith
theorem IsHalfNeckSolution.sub {q : HalfAngularSource S α} {g : ℝ} {U V : neckAngularInvariantJetSubmodule hS.le α} {z w : ℝ}
    (hU : IsHalfNeckSolution χ hS q g U z) (hV : IsHalfNeckSolution χ hS q g V w) : IsHalfNeckHomogeneous χ hS (U - V) (z - w) := by
  refine ⟨fun t ht x => ?_, ?_⟩
  · have h := congrFun (congrArg DFunLike.coe (neckCompatibleJacobiSlice_sub U.val V.val t)) (x.val : AddCircle (2 * Real.pi))
    refine h.trans ?_
    rw [ContinuousMap.sub_apply, hU.equation t ht, hV.equation t ht]
    ring
  · have h := (congrArg (fun W : neckAngularInvariantJetSubmodule hS.le α => halfNeckGauge hS W.val) (sub_add_cancel U V)).symm.trans
      (halfNeckGauge_add (hS := hS) (U - V) V)
    have h1 : g = halfNeckGauge hS (U - V).val + g := hU.gauge.symm.trans (h.trans (congrArg (_ + ·) hV.gauge))
    linarith
end one

section generic
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem smul_map_add (T : X →L[ℝ] Y) (c : ℝ) {x x' : X} {y y' : Y} (h : c • T x = y) (h' : c • T x' = y') : c • T (x + x') = y + y' := by
  rw [map_add, smul_add, h, h']
theorem smul_map_sub (T : X →L[ℝ] Y) (c : ℝ) {x x' : X} {y y' : Y} (h : c • T x = y) (h' : c • T x' = y') : c • T (x - x') = y - y' := by
  rw [map_sub, smul_sub, h, h']
end generic

section family
variable {EF EH : Type} {α : ℝ≥0}

/-- The converted value and outgoing derivative traces of all necks. -/
structure HasNeckTraces {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
    (UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α) (UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α)
    (v : ∀ j, MixV (EF × Bool) (EH × Bool) α j) (t : ∀ j, MixT (EF × Bool) (EH × Bool) α j) : Prop where
  fullValue : ∀ e r θ, endSign r * values (UF e).val.1 (cylinderEndpoint (neckDN_pos (hF e)) r, θ) = mixV α (.inl (e, r)) (v (.inl (e, r))) θ
  halfValue : ∀ e r (x : NeckHalfAngle), endSign r * values (UH e).val.val.1 (cylinderEndpoint (neckDN_pos (hH e)) r,
    (x.val : AddCircle (2 * Real.pi))) = mixV α (.inr (e, r)) (v (.inr (e, r))) x
  fullNormal : ∀ e r, endSign r • neckC2NormalTraceCLM (neckDN_pos (hF e)) α r (UF e) = (t (.inl (e, r)) : CircleC1Jet α)
  halfNormal : ∀ e r, endSign r • neckHalfC1NormalTraceCLM (neckDN_pos (hH e)) α r (UH e) = (t (.inr (e, r)) : HalfNeumannC1Jet α)

/-- **The necks with sources `q`, gauges `g`** and converted traces `v`, `t`. -/
structure IsNeckFamilyInhomogeneous (χ : ForceProfileCutoff) {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e)
    (hH : ∀ e, neckDNThreshold ≤ SH e) (qF : ∀ e, AngularSource (SF e) α) (gF : EF → ℝ × ℝ) (qH : ∀ e, HalfAngularSource (SH e) α)
    (gH : EH → ℝ) (UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α) (zF : EF → ℝ × ℝ)
    (UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α) (zH : EH → ℝ)
    (v : ∀ j, MixV (EF × Bool) (EH × Bool) α j) (t : ∀ j, MixT (EF × Bool) (EH × Bool) α j) : Prop where
  full : ∀ e, IsFullNeckSolution χ (neckDN_pos (hF e)) (qF e) (gF e) (UF e) (zF e)
  half : ∀ e, IsHalfNeckSolution χ (neckDN_pos (hH e)) (qH e) (gH e) (UH e) (zH e)
  traces : HasNeckTraces hF hH UF UH v t

variable {χ : ForceProfileCutoff} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {UF UF' : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α} {zF zF' : EF → ℝ × ℝ}
  {UH UH' : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α} {zH zH' : EH → ℝ}
  {v v' : ∀ j, MixV (EF × Bool) (EH × Bool) α j} {t t' : ∀ j, MixT (EF × Bool) (EH × Bool) α j}

theorem IsNeckFamilySolution.hasTraces (h : IsNeckFamilySolution χ hF hH UF zF UH zH v t) : HasNeckTraces hF hH UF UH v t :=
  ⟨h.fullValue, h.halfValue, h.fullNormal, h.halfNormal⟩

set_option maxHeartbeats 1600000 in
theorem HasNeckTraces.add (h : HasNeckTraces hF hH UF UH v t) (h' : HasNeckTraces hF hH UF' UH' v' t') :
    HasNeckTraces hF hH (UF + UF') (UH + UH') (v + v') (t + t') := by
  refine ⟨fun e r θ => ?_, fun e r x => ?_, fun e r => ?_, fun e r => ?_⟩
  · refine (mul_add (endSign r) (values (UF e).val.1 _) (values (UF' e).val.1 _)).trans ?_
    exact (congrArg₂ (· + ·) (h.fullValue e r θ) (h'.fullValue e r θ)).trans (congrFun (map_add (mixV α (.inl (e, r))) _ _) θ).symm
  · refine (mul_add (endSign r) (values (UH e).val.val.1 _) (values (UH' e).val.val.1 _)).trans ?_
    exact (congrArg₂ (· + ·) (h.halfValue e r x) (h'.halfValue e r x)).trans (congrFun (map_add (mixV α (.inr (e, r))) _ _) x).symm
  · exact smul_map_add (neckC2NormalTraceCLM (neckDN_pos (hF e)) α r) (endSign r) (h.fullNormal e r) (h'.fullNormal e r)
  · exact smul_map_add (neckHalfC1NormalTraceCLM (neckDN_pos (hH e)) α r) (endSign r) (h.halfNormal e r) (h'.halfNormal e r)

set_option maxHeartbeats 1600000 in
theorem HasNeckTraces.sub (h : HasNeckTraces hF hH UF UH v t) (h' : HasNeckTraces hF hH UF' UH' v' t') :
    HasNeckTraces hF hH (UF - UF') (UH - UH') (v - v') (t - t') := by
  refine ⟨fun e r θ => ?_, fun e r x => ?_, fun e r => ?_, fun e r => ?_⟩
  · refine (mul_sub (endSign r) (values (UF e).val.1 _) (values (UF' e).val.1 _)).trans ?_
    exact (congrArg₂ (· - ·) (h.fullValue e r θ) (h'.fullValue e r θ)).trans (congrFun (map_sub (mixV α (.inl (e, r))) _ _) θ).symm
  · refine (mul_sub (endSign r) (values (UH e).val.val.1 _) (values (UH' e).val.val.1 _)).trans ?_
    exact (congrArg₂ (· - ·) (h.halfValue e r x) (h'.halfValue e r x)).trans (congrFun (map_sub (mixV α (.inr (e, r))) _ _) x).symm
  · exact smul_map_sub (neckC2NormalTraceCLM (neckDN_pos (hF e)) α r) (endSign r) (h.fullNormal e r) (h'.fullNormal e r)
  · exact smul_map_sub (neckHalfC1NormalTraceCLM (neckDN_pos (hH e)) α r) (endSign r) (h.halfNormal e r) (h'.halfNormal e r)

variable {qF : ∀ e, AngularSource (SF e) α} {gF : EF → ℝ × ℝ} {qH : ∀ e, HalfAngularSource (SH e) α} {gH : EH → ℝ}

theorem IsNeckFamilyInhomogeneous.add (h : IsNeckFamilyInhomogeneous χ hF hH qF gF qH gH UF zF UH zH v t)
    (h' : IsNeckFamilySolution χ hF hH UF' zF' UH' zH' v' t') :
    IsNeckFamilyInhomogeneous χ hF hH qF gF qH gH (UF + UF') (zF + zF') (UH + UH') (zH + zH') (v + v') (t + t') :=
  ⟨fun e => (h.full e).add (h'.full e), fun e => (h.half e).add (h'.half e), h.traces.add h'.hasTraces⟩

theorem IsNeckFamilyInhomogeneous.sub (h : IsNeckFamilyInhomogeneous χ hF hH qF gF qH gH UF zF UH zH v t)
    (h' : IsNeckFamilyInhomogeneous χ hF hH qF gF qH gH UF' zF' UH' zH' v' t') :
    IsNeckFamilySolution χ hF hH (UF - UF') (zF - zF') (UH - UH') (zH - zH') (v - v') (t - t') :=
  have ht := h.traces.sub h'.traces
  ⟨fun e => (h.full e).sub (h'.full e), fun e => (h.half e).sub (h'.half e), ht.fullValue, ht.halfValue, ht.fullNormal, ht.halfNormal⟩

variable [Fintype EF] [Fintype EH]

theorem norm_endSign_smul_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (r : Bool) {x : X} {B : ℝ} (h : ‖x‖ ≤ B) :
    ‖endSign r • x‖ ≤ B := by rwa [norm_smul, Real.norm_eq_abs, abs_endSign, one_mul]

set_option maxHeartbeats 800000 in
/-- **One solution with sources and gauges** (lem:neckpart on all necks), of norm at most `2 C Λ² Q` if `1 + S_e ≤ Λ` and all sources and gauges
have norm at most `Q`. -/
theorem exists_neck_particular (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (χ : ForceProfileCutoff) (hF : ∀ e, neckDNThreshold ≤ SF e)
    (hH : ∀ e, neckDNThreshold ≤ SH e) (qF : ∀ e, AngularSource (SF e) α) (gF : EF → ℝ × ℝ) (qH : ∀ e, HalfAngularSource (SH e) α) (gH : EH → ℝ)
    {Λ Q : ℝ} (hΛ : ∀ j, 1 + incHeight SF SH j ≤ Λ) (hQ : 0 ≤ Q) (h1 : ∀ e, ‖qF e‖ ≤ Q) (h2 : ∀ e, ‖gF e‖ ≤ Q) (h3 : ∀ e, ‖qH e‖ ≤ Q)
    (h4 : ∀ e, |gH e| ≤ Q) :
    ∃ UF zF UH zH v t, IsNeckFamilyInhomogeneous χ hF hH qF gF qH gH UF zF UH zH v t ∧
      (∀ e, ‖UF e‖ ≤ neckParticularConstant χ α * Λ ^ 2 * (2 * Q)) ∧ (∀ e, ‖zF e‖ ≤ neckParticularConstant χ α * Λ ^ 2 * (2 * Q)) ∧
      (∀ e, ‖UH e‖ ≤ neckParticularConstant χ α * Λ ^ 2 * (2 * Q)) ∧ (∀ e, |zH e| ≤ neckParticularConstant χ α * Λ ^ 2 * (2 * Q)) ∧
      ‖v‖ ≤ neckParticularConstant χ α * Λ ^ 2 * (2 * Q) ∧ ‖t‖ ≤ neckParticularConstant χ α * Λ ^ 2 * (2 * Q) := by
  have hC := neckParticularConstant_nonneg χ α
  have hb {S x y : ℝ} (hS : 0 < S) (hSΛ : 1 + S ≤ Λ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxQ : x ≤ Q) (hyQ : y ≤ Q) :
      neckParticularConstant χ α * (1 + S) ^ 2 * (x + y) ≤ neckParticularConstant χ α * Λ ^ 2 * (2 * Q) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hSΛ 2) hC) (by linarith) (by linarith) (by positivity)
  choose UF zF a1 a2 a3 a4 a5 using fun e => neckpart_full χ hα hα1 (neckDN_one_lt (hF e)).le (qF e) (gF e)
  choose UH zH b1 b2 b3 b4 b5 using fun e => neckpart_half χ hα hα1 (neckDN_one_lt (hH e)).le (qH e) (gH e)
  have cF (e) := hb (neckDN_pos (hF e)) (hΛ (.inl (e, false))) (norm_nonneg (qF e)) (norm_nonneg (gF e)) (h1 e) (h2 e)
  have cH (e) := hb (neckDN_pos (hH e)) (hΛ (.inr (e, false))) (norm_nonneg (qH e)) (abs_nonneg (gH e)) (h3 e) (h4 e)
  refine ⟨UF, zF, UH, zH, fun
    | .inl p => (endSign p.2 • neckC2HeightTraceCLM (neckDN_pos (hF p.1)).le α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) (UF p.1) : CircleC2Jet α)
    | .inr p => (endSign p.2 • neckHalfC2HeightTraceCLM (neckDN_pos (hH p.1)).le α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) (UH p.1) :
        HalfNeumannC2Jet α), fun
    | .inl p => (endSign p.2 • neckC2NormalTraceCLM (neckDN_pos (hF p.1)) α p.2 (UF p.1) : CircleC1Jet α)
    | .inr p => (endSign p.2 • neckHalfC1NormalTraceCLM (neckDN_pos (hH p.1)) α p.2 (UH p.1) : HalfNeumannC1Jet α),
    ⟨fun e => ⟨fun s _ θ => sub_eq_iff_eq_add'.mp (a1 e s θ), fun sine => ?_⟩, fun e => ⟨fun s _ x => sub_eq_iff_eq_add'.mp (b1 e (s, x)), b3 e⟩,
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩,
    fun e => (a5 e).height.trans (cF e), fun e => (a4 e).trans (cF e), fun e => (b5 e).height.trans (cH e), fun e => (b4 e).trans (cH e), ?_, ?_⟩
  · cases sine
    · exact a2 e
    · exact a3 e
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun
      | .inl p => ?_
      | .inr p => ?_
    · exact norm_endSign_smul_le (X := CircleC2Jet α) p.2 (((a5 p.1).value p.2).trans (cF p.1))
    · exact norm_endSign_smul_le (X := HalfNeumannC2Jet α) p.2 (((b5 p.1).value p.2).trans (cH p.1))
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun
      | .inl p => ?_
      | .inr p => ?_
    · exact norm_endSign_smul_le (X := CircleC1Jet α) p.2 (((a5 p.1).normal p.2).trans (cF p.1))
    · exact norm_endSign_smul_le (X := HalfNeumannC1Jet α) p.2 (((b5 p.1).normal p.2).trans (cH p.1))


end family
end Steklov.Realization.Analytic
