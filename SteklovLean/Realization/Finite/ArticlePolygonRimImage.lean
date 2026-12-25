module

public import SteklovLean.Realization.Finite.ArticlePolygonRimGaps

@[expose] public section

/-! The retained polygon rim in the ambient sphere. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V} {b : ℕ} [NeZero b]

def rimMap (A : FiniteDoublingData c U V) (τ d : ℝ) (i : Fin 2) (θ : Real.Angle) :=
  outerSheet c (doublingSheets τ d A i) (boundaryCylinderPoint c θ)

theorem collarLower.rim_inj (h : collarLower A τ d r) (hn : 1/4 ≤ neckScale c)
    (hr : 12 * Real.sqrt τ < r) (i : Fin 2)
    (hs : ∀ θ ∈ parameterRim A τ d i, ‖rimMap A τ d i θ -
      annulusCylinderPosition c (boundaryCylinderPoint c θ)‖ ≤ Real.sqrt τ / 4) :
    InjOn (rimMap A τ d i) (parameterRim A τ d i) := by
  intro θ hθ φ hφ e
  let p := boundaryCylinderPoint c θ
  let q := boundaryCylinderPoint c φ
  have hd : centreDistance p q ≤ Real.sqrt τ / 4 + Real.sqrt τ / 4 := by
    have h₁ := hs θ hθ
    have h₂ := hs φ hφ
    rw [e,← dist_eq_norm,dist_comm] at h₁
    rw [← dist_eq_norm] at h₂
    exact (dist_triangle _ (rimMap A τ d i φ) _).trans (add_le_add h₁ h₂)
  have hp : p ∈ collarPatch A τ r θ := by
    refine ⟨⟨hθ.1,?_⟩,?_⟩
    · change Real.artanh c ≤ Real.artanh c + 1/2
      linarith
    · apply (collarLift_le_distance hn θ p).trans_lt
      change 24 * centreDistance p p < r
      simp only [centreDistance,dist_self,mul_zero]
      linarith [Real.sqrt_nonneg τ]
  have hq : q ∈ collarPatch A τ r θ := by
    refine ⟨⟨hφ.1,?_⟩,(collarLift_le_distance hn θ q).trans_lt ?_⟩
    · change Real.artanh c ≤ Real.artanh c + 1/2
      linarith
    · change 24 * centreDistance p q < r
      linarith
  exact congrArg Prod.snd (h.injOn i θ hp hq (congrArg (collarCoord c θ) e))

theorem genusZero_rimMap (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i : Fin 2,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      let S := parameterRim A τ d i
      let f := rimMap A τ d i
      ContinuousOn f S ∧ InjOn f S ∧ ∀ θ ∈ S, ‖f θ‖ = 1 := by
  obtain ⟨r,hr,H⟩ := genusZero_collarLower b
  obtain ⟨δ,κ,hδ,hκ,E⟩ := outer_sheet_shift
  obtain ⟨ε,hε,F⟩ := outerSheet_sphere
  let K := min 1 κ
  have hK : 0 < K := lt_min one_pos hκ
  filter_upwards [H,genusZero_proper_cuts b,genusZero_window_height b
    (show 0 < min δ (min (r/24) (ε/2)) by positivity) hK,
    baseAway_separated (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d h hp hw G hd hd1 i A τ S f
  change 0 < d at hd
  let c := realizationCriticalParameter d
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have sep := G _ le_rfl A (fun j => Fin.elim0 j)
  have ht := Real.sqrt_pos.mpr (genusZeroWaist_pos b d)
  obtain ⟨hδ',hrest⟩ := le_min_iff.mp hw.1
  obtain ⟨hr',hε'⟩ := le_min_iff.mp hrest
  have bound (θ : Real.Angle) (hθ : θ ∈ S) :
      |doublingSheets τ d A i (boundaryCylinderPoint c θ)| ≤ K * Real.sqrt τ := by
    have hm : Real.artanh c ≤ realizationCriticalHeight d + 2 := by
      unfold realizationCriticalHeight c
      linarith [Real.log_nonneg ((one_le_div hd).mpr (by linarith : d ≤ 1))]
    have hu := hw.2.2 _ hm (sep _ hθ.1)
    unfold doublingSheets
    split <;> simpa only [abs_neg] using hu
  refine ⟨?_,h.rim_inj (critical_neck_lower hd hd1) (by linarith) i ?_,?_⟩
  · have hq : Continuous (fun θ : Real.Angle => boundaryCylinderPoint c θ) := by
      unfold boundaryCylinderPoint
      fun_prop
    exact (hp.2 i _ (baseAway_closed hc.1 hc.2 A _) sep).1.comp hq.continuousOn
      (fun _ hθ => hθ.1)
  · intro θ hθ
    exact E hc.1 hc.2 ht hδ' _ _ ((bound θ hθ).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le))
  intro θ hθ
  apply F hc.1 hc.2 (doublingSheets τ d A i) θ
  exact (bound θ hθ).trans_lt ((mul_le_mul_of_nonneg_right
    (min_le_left (1:ℝ) κ) ht.le).trans_lt (by linarith))


end SteklovLean.Realization.Finite.BridgeScale
