module

public import SteklovLean.Realization.Analytic.BrokenRelationLinear
public import SteklovLean.Realization.Analytic.ReferenceTheorem

@[expose] public section

/-! The unique solution of thm:reference, for the data of def:broken, as an element of the broken height space. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_b0acb8ef_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem norm_five_le {A B C D E : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup C] [NormedAddCommGroup D]
    [NormedAddCommGroup E] {a : A} {b : B} {c : C} {d : D} {e : E} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r) (hd : ‖d‖ ≤ r) (he : ‖e‖ ≤ r) :
    ‖((a, b, c, d), e)‖ ≤ r := max_le (max_le ha (max_le hb (max_le hc hd))) he

section broken
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e)
  (hH : ∀ e, neckDNThreshold ≤ SH e) (T : I → ReferenceSheet) {R : ℝ} (hR : 0 < R) (α : ℝ≥0) (δ c0 : ℝ)
  (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
  (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p)


variable {α} {hF hH T hR δ c0 𝔯 h𝔯} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {eF : EF × Bool ≃ Σ i, Fin (T i).γ}
  {eH : EH × Bool ≃ Σ i, Fin (T i).β} {C Λ0 : ℝ} {K r1 Kκ : I → ℝ}

variable (χ hF hH T R α δ C Λ0 c0 eF eH) in
/-- The reference problem of thm:reference has exactly one solution, bounded by `b J` for data bounded by `J`. -/
def ReferenceSolvable (Kmax b : ℝ) : Prop :=
  ∀ (qF : ∀ e, AngularSource (SF e) α) (gF : EF → ℝ × ℝ) (qH : ∀ e, HalfAngularSource (SH e) α) (gH : EH → ℝ)
      (𝔯 q : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ) (j0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j)
      (j1 : ∀ j, MixT (EF × Bool) (EH × Bool) α j) {J : ℝ}, 0 ≤ J → (∀ e, ‖qF e‖ ≤ J) → (∀ e, ‖gF e‖ ≤ J) → (∀ e, ‖qH e‖ ≤ J) →
      (∀ e, |gH e| ≤ J) → (∀ i, (T i).IsSource R α δ C Λ0 c0 Kmax J (𝔯 i) (q i)) → ‖j0‖ ≤ J → ‖j1‖ ≤ J →
      ∃ UF zF UH zH u v t,
        IsReferenceSolution χ hF hH T R eF eH qF gF qH gH (fun i => (T i).sourceQuotient (𝔯 i) (q i)) j0 j1 UF zF UH zH u v t ∧
        ReferenceBound α hF hH δ R T UF zF UH zH u (b * J) ∧
        ∀ UF' zF' UH' zH' u' v' t', IsReferenceSolution χ hF hH T R eF eH qF gF qH gH (fun i => (T i).sourceQuotient (𝔯 i) (q i)) j0 j1
          UF' zF' UH' zH' u' v' t' → UF' = UF ∧ zF' = zF ∧ UH' = UH ∧ zH' = zH ∧ ∀ i p, (T i).outside R p → u' i p = u i p

theorem ReferenceSolvable.apply (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) {Kmax b : ℝ}
    (hKmax : ∀ i, K i ≤ Kmax) (hinv : ReferenceSolvable hF hH T R α δ c0 χ eF eH C Λ0 Kmax b) (y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) :
    ∃ UF zF UH zH u v t,
      IsReferenceSolution χ hF hH T R eF eH y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2
        (fun i => (T i).sourceQuotient (𝔯 i) ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i))) y.2.2.1 y.2.2.2 UF zF UH zH u v t ∧
      ReferenceBound α hF hH δ R T UF zF UH zH u (b * ‖y‖) ∧
      ∀ UF' zF' UH' zH' u' v' t', IsReferenceSolution χ hF hH T R eF eH y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2
        (fun i => (T i).sourceQuotient (𝔯 i) ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i))) y.2.2.1 y.2.2.2 UF' zF' UH' zH' u' v' t' →
        UF' = UF ∧ zF' = zF ∧ UH' = UH ∧ zH' = zH ∧ ∀ i p, (T i).outside R p → u' i p = u i p := by
  refine hinv y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 𝔯 (fun i => (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i)) y.2.2.1 y.2.2.2
    (norm_nonneg y) (fun e => (norm_le_pi_norm y.1.1 e).trans ((norm_fst_le y.1).trans (norm_fst_le y)))
    (fun e => (norm_le_pi_norm y.1.2.1 e).trans ((norm_fst_le y.1.2).trans ((norm_snd_le y.1).trans (norm_fst_le y))))
    (fun e => (norm_le_pi_norm y.1.2.2.1 e).trans ((norm_fst_le y.1.2.2).trans ((norm_snd_le y.1.2).trans ((norm_snd_le y.1).trans (norm_fst_le y)))))
    (fun e => (norm_le_pi_norm y.1.2.2.2 e).trans ((norm_snd_le y.1.2.2).trans ((norm_snd_le y.1.2).trans ((norm_snd_le y.1).trans (norm_fst_le y)))))
    (fun i => ?_) ((norm_fst_le y.2.2).trans ((norm_snd_le y.2).trans (norm_snd_le y))) ((norm_snd_le y.2.2).trans ((norm_snd_le y.2).trans (norm_snd_le y)))
  exact ⟨r1 i, K i, (h i).r1_le, (h i).one_le_K, hKmax i, (h i).scale, IsMixNormalizedSource.mono
    ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.bound_norm (y.2.1 i)) (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.ρ_nonneg
    ((norm_le_pi_norm y.2.1 i).trans ((norm_fst_le y.2).trans (norm_snd_le y)))⟩

/-- Every data come from a height, bounded by `b`. -/
theorem ReferenceSolvable.exists_height (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) {Kmax b : ℝ}
    (hKmax : ∀ i, K i ≤ Kmax) (hb : 0 ≤ b) (hinv : ReferenceSolvable hF hH T R α δ c0 χ eF eH C Λ0 Kmax b)
    (y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) :
    ∃ x : BrokenHeights hF hH T hR α δ, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y ∧ ‖x‖ ≤ b * ‖y‖ := by
  have hbJ : 0 ≤ b * ‖y‖ := mul_nonneg hb (norm_nonneg y)
  refine (hinv.apply h hKmax y).elim fun UF k => k.elim fun zF k => k.elim fun UH k => k.elim fun zH k => k.elim fun u k => k.elim fun v k => k.elim fun t k => ?_
  have hw := exists_isBrokenImage (x := (UF, zF, UH, zH)) (hα1 := hα1) h k.1 hbJ k.2.1.sheet
  have n1 : ‖UF‖ ≤ b * ‖y‖ := (pi_norm_le_iff_of_nonneg hbJ).mpr k.2.1.full
  have n2 : ‖zF‖ ≤ b * ‖y‖ := (pi_norm_le_iff_of_nonneg hbJ).mpr k.2.1.fullCoefficient
  have n3 : ‖UH‖ ≤ b * ‖y‖ := (pi_norm_le_iff_of_nonneg hbJ).mpr k.2.1.half
  have n4 : ‖zH‖ ≤ b * ‖y‖ := (pi_norm_le_iff_of_nonneg hbJ).mpr k.2.1.halfCoefficient
  refine hw.elim fun w hw => ⟨((UF, zF, UH, zH), w), hw.1, ?_⟩
  have n5 : ‖w‖ ≤ b * ‖y‖ := (pi_norm_le_iff_of_nonneg hbJ).mpr hw.2
  exact norm_five_le n1 n2 n3 n4 n5

/-- A height with zero data is zero. -/
theorem ReferenceSolvable.height_eq_zero (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) {Kmax b : ℝ}
    (hKmax : ∀ i, K i ≤ Kmax) (hinv : ReferenceSolvable hF hH T R α δ c0 χ eF eH C Λ0 Kmax b)
    {x : BrokenHeights hF hH T hR α δ} (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x 0) : x = 0 := by
  have hz := relation_zero (P := IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH) (fun c _ _ _ _ k k' => k.combination h c k') hx
  refine (hinv.apply h hKmax (0 : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH)).elim fun UF k => k.elim fun zF k => k.elim fun UH k => k.elim fun zH k => k.elim fun u k => k.elim fun v k => k.elim fun t k => ?_
  have k1 := k.2.2 _ _ _ _ _ _ _ (IsBrokenImage.isReferenceSolution h hx)
  have k2 := k.2.2 _ _ _ _ _ _ _ (IsBrokenImage.isReferenceSolution h hz)
  refine Prod.ext (Prod.ext (k1.1.trans k2.1.symm) (Prod.ext (k1.2.1.trans k2.2.1.symm) (Prod.ext (k1.2.2.1.trans k2.2.2.1.symm)
    (k1.2.2.2.1.trans k2.2.2.2.1.symm)))) (funext fun i => SheetOperatorData.height_eq_zero (h i) fun p hp => ?_)
  refine (k1.2.2.2.2 i p hp).trans ((k2.2.2.2.2 i p hp).symm.trans ?_)
  exact congrFun (map_zero (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).toFun) p

end broken


end Steklov.Realization.Analytic
