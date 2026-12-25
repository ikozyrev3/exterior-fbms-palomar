module

public import SteklovLean.Realization.Finite.ArticleCollarExclusion
public import SteklovLean.Realization.Finite.ArticlePolygonRimImage

@[expose] public section

/-! Ambient separation of distinct polygon gaps across both vertical sheets. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
variable {c τ d : ℝ} {b : ℕ} [NeZero b]

theorem boundary_chord (hc : 0 < c) (hc1 : c < 1) (θ φ : Real.Angle) :
    centreDistance (boundaryCylinderPoint c θ) (boundaryCylinderPoint c φ) =
      c * angleChord (φ-θ) := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hc.le (norm_nonneg _))).mp
  rw [ambient_chord_identity]
  change (annulusRadius c (Real.artanh c) - annulusRadius c (Real.artanh c))^2 +
    annulusRadius c (Real.artanh c) * annulusRadius c (Real.artanh c) * angleChord (φ-θ)^2 +
      (neckScale c * (Real.artanh c - Real.artanh c))^2 = _
  rw [annulusRadius_boundary hc hc1]
  unfold angleChord
  ring

theorem boundary_chord_ray (hc : 0 < c) (hc1 : c < 1) (j : ZMod b) (x : ℝ) :
    centreDistance (boundaryCylinderPoint c (regularPolygonPhase b j : Real.Angle))
      (boundaryCylinderPoint c (polygonRay j x)) ≤ |x| := by
  rw [boundary_chord hc hc1]
  have e : polygonRay j x - (regularPolygonPhase b j : Real.Angle) = (x : Real.Angle) := by
    change regularPolygonCircleHom b j + (x : AddCircle (2*Real.pi)) -
      (regularPolygonPhase b j : AddCircle (2*Real.pi)) = _
    rw [regularPolygonPhase_coe,add_sub_cancel_left]
    rfl
  rw [e]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc1.le).trans (angleChord_coe_le_abs x)

theorem polygon_sector_unique {ρ x y : ℝ} {j k : ZMod b}
    (hx : x ∈ Ioo (2*ρ) (polygonStep b - 2*ρ))
    (hy : y ∈ Ioo (2*ρ) (polygonStep b - 2*ρ))
    (hc : 1/2 ≤ c) (hc1 : c < 1)
    (hd : centreDistance (boundaryCylinderPoint c (polygonRay j x))
      (boundaryCylinderPoint c (polygonRay k y)) ≤ ρ/2) : j = k := by
  let φ := polygonRay k y - polygonRay j x
  rw [boundary_chord (by linarith) hc1] at hd
  have hb : |φ.toReal| ≤ 3*ρ := by
    have hl := angleChord_lower_bound_toReal φ
    have hp : 0 ≤ angleChord φ := norm_nonneg _
    change c * angleChord φ ≤ _ at hd
    nlinarith
  have e : polygonRay j (x + φ.toReal) = polygonRay k y := by
    have H : polygonRay j (x + φ.toReal) = polygonRay j x + (φ.toReal : Real.Angle) := by
      unfold polygonRay
      rw [AddCircle.coe_add,← add_assoc]
      rfl
    rw [H,Real.Angle.coe_toReal]
    exact add_sub_cancel _ _
  exact (polygonRay_unique e (by linarith [hx.1,hy.2,(abs_le.mp hb).1,abs_nonneg φ.toReal])
    (by linarith [hx.2,hy.1,(abs_le.mp hb).2,abs_nonneg φ.toReal])).1

def gapSector (b : ℕ) [NeZero b] (d : ℝ) (j : ZMod b) : Set ExteriorAmbient :=
  let ρ := Real.sqrt (genusZeroWaist b d)
  let c := realizationCriticalParameter d
  {Z | ∃ x ∈ Ioo (2*ρ) (polygonStep b - 2*ρ),
    ‖Z - annulusCylinderPosition c (boundaryCylinderPoint c (polygonRay j x))‖ ≤ ρ/4}

theorem gapSector_disjoint (b : ℕ) [NeZero b] (hd : 0 < d) (hd1 : d < 1/2) :
    Pairwise fun j k => Disjoint (gapSector b d j) (gapSector b d k) := by
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  intro j k hjk
  apply disjoint_left.mpr
  rintro Z ⟨x,hx,h⟩ ⟨y,hy,g⟩
  rw [← dist_eq_norm,dist_comm] at h
  rw [← dist_eq_norm] at g
  apply hjk
  exact polygon_sector_unique hx hy (realizationCriticalParameter_ge_half hd1.le) hc.2
    ((dist_triangle _ Z _).trans ((add_le_add h g).trans (by linarith)))

theorem genusZero_gapSector (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ i (s t : ZMod b → ℝ), smallPolygonCuts s t →
        parameterRim A τ d i = ⋃ j, polygonGap s t j →
        ∀ j, rimMap A τ d i '' polygonGap s t j ⊆ gapSector b d j := by
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  filter_upwards [hlim,genusZero_rimMap b,genusZero_sheet_bands b,
    bounded_sheet_shift (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b) hl,
    baseAway_separated (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d hbg hR hb H G hd hd1 A τ i s t hs he j Z hZ
  obtain ⟨θ,hθ,rfl⟩ := hZ
  have hm : θ ∈ parameterRim A τ d i := he.symm ▸ mem_iUnion.mpr ⟨j,hθ⟩
  obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := hθ
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  let c := realizationCriticalParameter d
  let q := boundaryCylinderPoint c (polygonRay j x)
  have far (k : ZMod b) : 2 * Real.sqrt τ <
      centreDistance (seamPole A (.inr k)) q := by
    by_contra! h
    exact (removedRegion_inner (genusZeroWaist_pos b d) hb i (.inr k) h).2 hm
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · have hh := (far j).trans_le (boundary_chord_ray hc.1 hc.2 j x)
    rwa [abs_of_pos ((hs j).2.2.1.trans_le hx)] at hh
  · have hh := boundary_chord_ray hc.1 hc.2 (j+1) (x-polygonStep b)
    rw [polygonRay_next,add_sub_cancel,abs_of_neg (by linarith [(hs (j+1)).2.1] :
      x - polygonStep b < 0)] at hh
    linarith [(far (j+1)).trans_le hh]
  have sep := G _ le_rfl A (fun j => Fin.elim0 j) q hm.1
  have hB : (∑ j, |A.boundaryWeight j|) ≤ L := by
    simp [A,genusZeroNativeData,ZMod.card]
    unfold L
    linarith [abs_nonneg (-genusZeroGamma b)]
  have hF : (∑ j, |A.fullWeight j|) ≤ L := by simpa [A,genusZeroNativeData] using hl.le
  exact H _ le_rfl A hbg.le hB hF i q sep (((hR i).2.2 _ hm).le.trans (by norm_num))

end SteklovLean.Realization.Finite.BridgeScale
