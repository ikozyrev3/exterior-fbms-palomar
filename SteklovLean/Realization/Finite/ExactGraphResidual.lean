module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.ODE.ExistUnique
public import SteklovLean.Realization.Finite.ArticleGraphChangeCore
public import SteklovLean.Realization.Finite.GraphResidualAllNorm
public import SteklovLean.Realization.Finite.ScaledHolderLinearPost
public import SteklovLean.Realization.Finite.TaylorAllNorm

@[expose] public section

/-! Graph comparison with the actual coordinate error of the normal flow. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set
open scoped RealInnerProductSpace
namespace SteklovLean.Realization.Finite
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The coordinate error of the exact normal tube enters the vertical
comparison through its vertical component and the base slope. -/
theorem exactGraphResidual_identity
    (b u : Plane → ℝ) (g : Plane → Plane) (e : Plane → Plane × ℝ) (x : Plane)
    (hg : fderiv ℝ b x = innerSL ℝ (g x)) :
    let d := articleGraphChangeHorizontalShift (g x) (u x) + (e x).1
    b x + (articleGraphChangeFirstVariation (g x) (u x)).2 + (e x).2 -
        b (x+d) - u (x+d) =
      -graphTaylorRemainder b x d - (u (x+d)-u x) +
        ((e x).2 - inner ℝ (g x) (e x).1) := by
  dsimp only
  have hc := articleGraphChange_firstOrder_vertical_cancellation (g x) (u x)
  change (articleGraphChangeFirstVariation (g x) (u x)).2 -
    inner ℝ (g x) (articleGraphChangeHorizontalShift (g x) (u x)) - u x = 0 at hc
  simp only [graphTaylorRemainder, hg, innerSL_apply_apply, inner_add_right]
  linarith

/-- The projected flow error remains quadratic in the scaled norm when
paired with the actual graph slope. -/
theorem exactGraphResidual_error_bound
    {S : Set Plane} {k : ℕ} {a r E K : ℝ}
    (hs : Convex ℝ S) (ho : IsOpen S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r)
    (g : Plane → Plane) (e : Plane → Plane × ℝ)
    (hg : ScaledHolder.MemScaledHolder S k a r g)
    (hgN : ScaledHolder.scaledHolderNorm S k a r g ≤ K)
    (he : ScaledHolder.MemScaledHolder S k a r e)
    (heN : ScaledHolder.scaledHolderNorm S k a r e ≤ E) :
    ScaledHolder.MemScaledHolder S k a r (fun x => (e x).2 - inner ℝ (g x) (e x).1) ∧
      ScaledHolder.scaledHolderNorm S k a r (fun x => (e x).2 - inner ℝ (g x) (e x).1) ≤
        E + (ScaledHolder.productConstant k : ℝ)*K*E := by
  let L := ContinuousLinearMap.fst ℝ Plane ℝ
  let R := ContinuousLinearMap.snd ℝ Plane ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ Plane ℝ
  have hR : ‖R‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ Plane ℝ
  have hl := ScaledHolder.memScaledHolder_linear_post ho.uniqueDiffOn L he
  have hr := ScaledHolder.memScaledHolder_linear_post ho.uniqueDiffOn R he
  have hnL : ScaledHolder.scaledHolderNorm S k a r (L ∘ e) ≤ E :=
    (ScaledHolder.scaledHolderNorm_linear_post_le ho.uniqueDiffOn L he).trans
      ((mul_le_mul_of_nonneg_right hL (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _)).trans
        (by simpa using heN))
  have hnR : ScaledHolder.scaledHolderNorm S k a r (R ∘ e) ≤ E :=
    (ScaledHolder.scaledHolderNorm_linear_post_le ho.uniqueDiffOn R he).trans
      ((mul_le_mul_of_nonneg_right hR (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _)).trans
        (by simpa using heN))
  let B := (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ)
  have hB : ‖B‖ ≤ 1 := norm_innerSL_le ℝ
  have hm := ScaledHolder.memScaledHolder_bilinear hs ho.uniqueDiffOn
    (by have := he.2.2.1; linarith : 0 < 2*r) hd k B hg hl
  have hn := ScaledHolder.scaledHolderNorm_bilinear_le hs ho.uniqueDiffOn k B hg hl hd
  have hK := (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _).trans hgN
  have hE := (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _).trans heN
  have hn' : ScaledHolder.scaledHolderNorm S k a r
      (fun x => inner ℝ (g x) (e x).1) ≤ (ScaledHolder.productConstant k : ℝ)*K*E := by
    change ScaledHolder.scaledHolderNorm S k a r
      (fun x => B (g x) ((L ∘ e) x)) ≤ _
    calc
      _ ≤ _ := hn
      _ ≤ _ := by
        have hp : 0 ≤ (ScaledHolder.productConstant k : ℝ) := Nat.cast_nonneg _
        have hn0 := ScaledHolder.scaledHolderNorm_nonneg S k a r g
        have hn1 := ScaledHolder.scaledHolderNorm_nonneg S k a r (L ∘ e)
        calc
          _ ≤ (ScaledHolder.productConstant k : ℝ)*1*K*E := by gcongr
          _ = _ := by ring
  refine ⟨hr.sub ho.uniqueDiffOn hm, ?_⟩
  exact (ScaledHolder.scaledHolderNorm_sub_le ho.uniqueDiffOn hr hm).trans
    (add_le_add hnR hn')

/-- The exact tube residual is quadratic on the source patch when its
horizontal displacement has scaled size at most `D ε r`. The coordinate
error is kept as a separate field. -/
theorem exactGraphResidual_all_norm
    (k : ℕ) {a I K D E : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hI : 0 ≤ I) (hK : 0 ≤ K) (hD : 0 ≤ D) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S T : Set Plane} (b u : Plane → ℝ)
      (g d : Plane → Plane) (e : Plane → Plane × ℝ) {r ε : ℝ},
      Convex ℝ S → IsOpen S → Convex ℝ T → IsOpen T → S ⊆ T →
      0 < r → r ≤ 1 → 0 ≤ ε → 9*D*ε ≤ 1/3 →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder T (k+3) a r b →
      ScaledHolder.scaledHolderNorm T (k+3) a r b ≤ 1 →
      ScaledHolder.MemScaledHolder T (k+1) a r u →
      ScaledHolder.scaledHolderNorm T (k+1) a r u ≤ ε →
      ScaledHolder.MemScaledHolder S (k+1) a r g →
      ScaledHolder.scaledHolderNorm S (k+1) a r g ≤ K*r →
      ScaledHolder.MemScaledHolder S (k+2) a r (id : Plane → Plane) →
      ScaledHolder.scaledHolderNorm S (k+2) a r (id : Plane → Plane) ≤ I*r →
      ScaledHolder.MemScaledHolder S (k+2) a r d →
      ScaledHolder.scaledHolderNorm S (k+2) a r d ≤ (D*ε)*r →
      ScaledHolder.MemScaledHolder S k a r e →
      ScaledHolder.scaledHolderNorm S k a r e ≤ E*ε^2 →
      (∀ x ∈ S, fderiv ℝ b x = innerSL ℝ (g x)) →
      (∀ x ∈ S, d x = articleGraphChangeHorizontalShift (g x) (u x) + (e x).1) →
      (∀ x ∈ S, ∀ y ∈ S, x+d y ∈ T) →
      ScaledHolder.MemScaledHolder S k a r
        (fun x => b x + (articleGraphChangeFirstVariation (g x) (u x)).2 + (e x).2 -
          b (x+d x) - u (x+d x)) ∧
      ScaledHolder.scaledHolderNorm S k a r
        (fun x => b x + (articleGraphChangeFirstVariation (g x) (u x)).2 + (e x).2 -
          b (x+d x) - u (x+d x)) ≤ C*ε^2 := by
  obtain ⟨A,hA,hTay⟩ := graphTaylorRemainder_all_norm k a (3*I) ha ha1 (by positivity)
  obtain ⟨H,hH,hShift⟩ := scaled_field_shift_norm k a (3*I) (by positivity)
  let C := 9*A*D^2 + 3*H*D + E + (ScaledHolder.productConstant k : ℝ)*(3*K)*E
  have hp : 0 ≤ (ScaledHolder.productConstant k : ℝ) := Nat.cast_nonneg _
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro S T b u g d e r ε hs ho ht hto hsub hr hr1 he hsmall hds hdt hb hbN
    hu huN hg hgN hi hiN hd hdN heM heN hgrad hdx hmix
  have hd1 := scaledHolder_open_lower hs ho hd (by omega : k+1 ≤ k+2) hds
  have hd1N : ScaledHolder.scaledHolderNorm S (k+1) a r d ≤ (3*D*ε)*r :=
    hd1.2.trans (by nlinarith only [mul_le_mul_of_nonneg_left hdN (by norm_num : (0:ℝ) ≤ 3)])
  have hi1 := scaledHolder_open_lower hs ho hi (by omega : k+1 ≤ k+2) hds
  have hi1N : ScaledHolder.scaledHolderNorm S (k+1) a r (id : Plane → Plane) ≤ (3*I)*r :=
    hi1.2.trans (by nlinarith only [mul_le_mul_of_nonneg_left hiN (by norm_num : (0:ℝ) ≤ 3)])
  have htay := hTay b d hs ho ht hto hb hbN
    (fun j hj => by
      obtain ⟨hm,hn⟩ := scaledHolder_open_lower hs ho hd hj hds
      exact ⟨hm, hn.trans (by
        nlinarith only [mul_le_mul_of_nonneg_left hdN (by norm_num : (0:ℝ) ≤ 3)])⟩)
    (fun j hj => by
      obtain ⟨hm,hn⟩ := scaledHolder_open_lower hs ho hi hj hds
      exact ⟨hm, hn.trans (by
        nlinarith only [mul_le_mul_of_nonneg_left hiN (by norm_num : (0:ℝ) ≤ 3)])⟩)
    (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ 3*D*ε)
    (by linarith only [hsmall] : 3*D*ε ≤ 1/3) hsub hmix hds hdt
  have hshift := hShift u d hs ho ht hto hu huN hd1.1 hd1N hi1.1 hi1N
    he (by positivity : 0 ≤ 3*D*ε)
    (by linarith only [hsmall] : 3*D*ε ≤ 1/3) hsub hmix hds hdt
  have hg' := scaledHolder_open_lower hs ho hg (by omega : k ≤ k+1) hds
  have hg'N : ScaledHolder.scaledHolderNorm S k a r g ≤ 3*K := by
    have h := hg'.2.trans (mul_le_mul_of_nonneg_left hgN (by norm_num : (0:ℝ) ≤ 3))
    nlinarith only [h, mul_nonneg hK (sub_nonneg.mpr hr1)]
  obtain ⟨hmE,hnE⟩ := exactGraphResidual_error_bound hs ho hds g e hg'.1 hg'N heM heN
  have htay' := htay.1.const_smul ho.uniqueDiffOn (-1)
  have htay'N := ScaledHolder.scaledHolderNorm_smul S ho.uniqueDiffOn htay.1 (-1)
  simp only [neg_one_smul, norm_neg, norm_one, one_mul] at htay' htay'N
  have hm := (htay'.sub ho.uniqueDiffOn hshift.1).add hmE ho.uniqueDiffOn
  have heq : EqOn
      (fun x => -graphTaylorRemainder b x (d x) - (u (x+d x)-u x) +
        ((e x).2 - inner ℝ (g x) (e x).1))
      (fun x => b x + (articleGraphChangeFirstVariation (g x) (u x)).2 + (e x).2 -
        b (x+d x) - u (x+d x)) S := by
    intro x hx
    simpa only [hdx x hx] using (exactGraphResidual_identity b u g e x (hgrad x hx)).symm
  have hm' := hm.congr heq
  have heN' := congrArg ENNReal.toReal (ScaledHolder.eScaledHolderNorm_congr S k a r heq)
  change ScaledHolder.scaledHolderNorm S k a r _ = ScaledHolder.scaledHolderNorm S k a r _ at heN'
  refine ⟨hm',?_⟩
  rw [← heN']
  calc
    _ ≤ _ := ScaledHolder.scaledHolderNorm_add_le ho.uniqueDiffOn
      (htay'.sub ho.uniqueDiffOn hshift.1) hmE
    _ ≤ _ := by
      have hh := ScaledHolder.scaledHolderNorm_sub_le ho.uniqueDiffOn htay' hshift.1
      rw [htay'N] at hh
      change ScaledHolder.scaledHolderNorm S k a r
        (fun x => -graphTaylorRemainder b x (d x) - (u (x+d x)-u x)) ≤ _ at hh
      dsimp [C]
      calc
        _ ≤ _ := add_le_add hh le_rfl
        _ ≤ (A*1*(3*D*ε)^2 + H*ε*(3*D*ε)) +
          (E*ε^2 + (ScaledHolder.productConstant k : ℝ)*(3*K)*(E*ε^2)) :=
            add_le_add (add_le_add htay.2 hshift.2) hnE
        _ = _ := by ring

/-- The horizontal component of the exact tube has the same scaled
O(ε r) size as its linear part when ε ≤ r. -/
theorem exactGraph_horizontal_displacement_norm
    (k : ℕ) {a K E : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hK : 0 ≤ K) (hE : 0 ≤ E) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {S : Set Plane} (g : Plane → Plane)
      (u : Plane → ℝ) (e : Plane → Plane × ℝ) {r ε : ℝ},
      Convex ℝ S → IsOpen S → 0 < r → r ≤ 1 → 0 ≤ ε → ε ≤ r →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      ScaledHolder.MemScaledHolder S (k+1) a r g →
      ScaledHolder.scaledHolderNorm S (k+1) a r g ≤ K*r →
      ScaledHolder.MemScaledHolder S (k+1) a r u →
      ScaledHolder.scaledHolderNorm S (k+1) a r u ≤ ε →
      ScaledHolder.MemScaledHolder S (k+1) a r e →
      ScaledHolder.scaledHolderNorm S (k+1) a r e ≤ E*ε^2 →
      ScaledHolder.MemScaledHolder S (k+1) a r
        (fun x => articleGraphChangeHorizontalShift (g x) (u x) + (e x).1) ∧
      ScaledHolder.scaledHolderNorm S (k+1) a r
        (fun x => articleGraphChangeHorizontalShift (g x) (u x) + (e x).1) ≤ D*ε*r := by
  obtain ⟨A,hA,hshift⟩ := articleGraphChange_displacement_all_norm k a K ha ha1 hK
  refine ⟨A+E,by positivity,?_⟩
  intro S g u e r ε hs ho hr hr1 he her hd hg hgN hu huN heM heN
  obtain ⟨hm,hn⟩ := hshift g u hs ho hr hr1 hd hg hgN hu huN
  let L := ContinuousLinearMap.fst ℝ Plane ℝ
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ Plane ℝ
  have hmem := ScaledHolder.memScaledHolder_linear_post ho.uniqueDiffOn L heM
  have hnorm : ScaledHolder.scaledHolderNorm S (k+1) a r (L ∘ e) ≤ E*ε^2 := by
    exact (ScaledHolder.scaledHolderNorm_linear_post_le ho.uniqueDiffOn L heM).trans
      ((mul_le_mul_of_nonneg_right hL (ScaledHolder.scaledHolderNorm_nonneg _ _ _ _ _)).trans
        (by simpa using heN))
  have hh := ScaledHolder.scaledHolderNorm_add_le ho.uniqueDiffOn hm hmem
  refine ⟨hm.add hmem ho.uniqueDiffOn, hh.trans ?_⟩
  calc
    _ ≤ A*ε*r + E*ε^2 := add_le_add hn hnorm
    _ ≤ _ := by nlinarith only [mul_nonneg hE (mul_nonneg he (sub_nonneg.mpr her))]

end SteklovLean.Realization.Finite


