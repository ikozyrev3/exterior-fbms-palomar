module

public import SteklovLean.Realization.Finite.ScaledHolderAnnulusMeanValue

@[expose] public section

noncomputable section
open Set
open scoped ENNReal NNReal Topology BigOperators ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E G F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual differences of all-order jets preserve their norm under a
linear isometric change of chart, not just norms of individual jets. -/
theorem norm_jet_sub_isometry (g : G ≃ₗᵢ[ℝ] E) (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) (j : ℕ) {x y : G} (hx : g x ∈ s) (hy : g y ∈ s) :
    ‖iteratedFDerivWithin ℝ j (u ∘ g) (g ⁻¹' s) x -
      iteratedFDerivWithin ℝ j (u ∘ g) (g ⁻¹' s) y‖ =
    ‖iteratedFDerivWithin ℝ j u s (g x)-iteratedFDerivWithin ℝ j u s (g y)‖ := by
  have hX := g.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u hs hx j
  have hY := g.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u hs hy j
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hX hY
  rw [hX,hY]
  have he : (iteratedFDerivWithin ℝ j u s (g x)).compContinuousLinearMap (fun _ => (g : G →L[ℝ] E)) -
      (iteratedFDerivWithin ℝ j u s (g y)).compContinuousLinearMap (fun _ => (g : G →L[ℝ] E)) =
      (iteratedFDerivWithin ℝ j u s (g x)-iteratedFDerivWithin ℝ j u s (g y)).compContinuousLinearMap
        (fun _ => (g : G →L[ℝ] E)) := by
    ext v
    rfl
  rw [he,ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]

theorem jet_holderQuotient_isometry (g : G ≃ₗᵢ[ℝ] E) (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) (j : ℕ) (a : ℝ) {x y : G} (hx : g x ∈ s) (hy : g y ∈ s) :
    ‖iteratedFDerivWithin ℝ j (u ∘ g) (g ⁻¹' s) x -
      iteratedFDerivWithin ℝ j (u ∘ g) (g ⁻¹' s) y‖/dist x y^a =
    ‖iteratedFDerivWithin ℝ j u s (g x)-iteratedFDerivWithin ℝ j u s (g y)‖/dist (g x) (g y)^a := by
  rw [norm_jet_sub_isometry g s hs u j hx hy,g.dist_map]

/-- Exact supremum transport with the source/target carriers explicit. -/
theorem eSupNormOn_jet_isometry (g : G ≃ₗᵢ[ℝ] E) (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) (j : ℕ) :
    eSupNormOn (g ⁻¹' s) (iteratedFDerivWithin ℝ j (u ∘ g) (g ⁻¹' s)) =
      eSupNormOn s (iteratedFDerivWithin ℝ j u s) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    rw [g.norm_iteratedFDerivWithin_comp_right u hs x.property j]
    exact le_iSup_of_le (⟨g x,x.property⟩ : s) le_rfl
  · apply iSup_le
    intro y
    have hx : g (g.symm y) ∈ s := by simpa only [g.apply_symm_apply] using y.property
    have he := g.norm_iteratedFDerivWithin_comp_right u hs hx j
    rw [g.apply_symm_apply] at he
    rw [← he]
    exact le_iSup_of_le (⟨g.symm y,hx⟩ : g ⁻¹' s) le_rfl

/-- Exact Holder transport derives from differences of the true jets and
an isometric bijection of the ORIGINAL source/target domains. -/
theorem eHolderSeminormOn_jet_isometry (g : G ≃ₗᵢ[ℝ] E) (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) (j : ℕ) (a : ℝ) :
    eHolderSeminormOn (g ⁻¹' s) a (iteratedFDerivWithin ℝ j (u ∘ g) (g ⁻¹' s)) =
      eHolderSeminormOn s a (iteratedFDerivWithin ℝ j u s) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    apply iSup_le
    intro y
    rw [jet_holderQuotient_isometry g s hs u j a x.property y.property]
    exact le_iSup_of_le (⟨g x,x.property⟩ : s)
      (le_iSup_of_le (⟨g y,y.property⟩ : s) le_rfl)
  · apply iSup_le
    intro x
    apply iSup_le
    intro y
    have hx : g (g.symm x) ∈ s := by simpa only [g.apply_symm_apply] using x.property
    have hy : g (g.symm y) ∈ s := by simpa only [g.apply_symm_apply] using y.property
    have he := jet_holderQuotient_isometry g s hs u j a hx hy
    simp only [g.apply_symm_apply] at he
    rw [← he]
    exact le_iSup_of_le (⟨g.symm x,hx⟩ : g ⁻¹' s)
      (le_iSup_of_le (⟨g.symm y,hy⟩ : g ⁻¹' s) le_rfl)

/-- Every term of the FULL original scaled norm is unchanged by a linear
isometric chart change, for all orders, radii and exponents. -/
theorem eScaledHolderNorm_isometry (g : G ≃ₗᵢ[ℝ] E) (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) (k : ℕ) (a r : ℝ) :
    eScaledHolderNorm (g ⁻¹' s) k a r (u ∘ g) = eScaledHolderNorm s k a r u := by
  simp only [eScaledHolderNorm,eSupNormOn_jet_isometry g s hs u,
    eHolderSeminormOn_jet_isometry g s hs u]

theorem scaledHolderNorm_isometry (g : G ≃ₗᵢ[ℝ] E) (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) (k : ℕ) (a r : ℝ) (_hu : MemScaledHolder s k a r u) :
    scaledHolderNorm (g ⁻¹' s) k a r (u ∘ g) = scaledHolderNorm s k a r u := by
  unfold scaledHolderNorm
  rw [eScaledHolderNorm_isometry g s hs u k a r]

/-- The actual finite Holder class is preserved in BOTH directions. -/
theorem memScaledHolder_isometry_iff (g : G ≃ₗᵢ[ℝ] E) (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) (k : ℕ) (a r : ℝ) :
    MemScaledHolder (g ⁻¹' s) k a r (u ∘ g) ↔ MemScaledHolder s k a r u := by
  unfold MemScaledHolder
  rw [eScaledHolderNorm_isometry g s hs u k a r]
  have hc := g.toContinuousLinearEquiv.contDiffOn_comp_iff (f := u) (s := s) (n := k)
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hc
  rw [hc]

/-- Original within-derivative norms also transport EXACTLY, without a
regularity or prescribed chain-rule identity hypothesis. -/
theorem norm_fderivWithin_isometry (g : G ≃ₗᵢ[ℝ] E) (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) {x : G} (hx : g x ∈ s) :
    ‖fderivWithin ℝ (u ∘ g) (g ⁻¹' s) x‖ = ‖fderivWithin ℝ u s (g x)‖ := by
  have hd : fderivWithin ℝ (u ∘ g) (g ⁻¹' s) x =
      (fderivWithin ℝ u s (g x)).comp (g : G →L[ℝ] E) := by
    simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      g.toContinuousLinearEquiv.comp_right_fderivWithin (f := u)
        (g.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mpr hs x hx)
  rw [hd,ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual orthonormal coordinate isometry z |-> (Re z,Im z). -/
def complexPlaneIsometry : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr


theorem complexPlaneIsometry_annulus_preimage (ρ R : ℝ) :
    complexPlaneIsometry ⁻¹' closedAnnulus ρ R = closedAnnulus (E := ℂ) ρ R := by
  ext z
  simp only [mem_preimage,closedAnnulus,mem_ofPred_eq,LinearIsometryEquiv.norm_map]

theorem complexPlaneIsometry_halfAnnulus_preimage (ρ R : ℝ) :
    complexPlaneIsometry ⁻¹' closedHalfAnnulus ρ R = complexHalfAnnulus ρ R := by
  rw [closedHalfAnnulus,preimage_inter,complexPlaneIsometry_annulus_preimage]
  rfl

/-- Unique differentiability of the actual COMPLEX half-annulus follows
from the proved full Euclidean boundary geometry through an exact isometry. -/
theorem complexHalfAnnulus_uniqueDiffOn {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R) :
    UniqueDiffOn ℝ (complexHalfAnnulus ρ R) := by
  have h := complexPlaneIsometry.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mpr
    (closedHalfAnnulus_uniqueDiffOn hρ hR)
  simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,complexPlaneIsometry_halfAnnulus_preimage] using h


/-- The proved nonconvex mean-value bound on the actual EUCLIDEAN domain,
with its OWN original within-derivative and the SAME universal constant. -/
theorem euclideanAnnulus_norm_image_sub_le {ρ R M : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {f : Plane → F} (hf : DifferentiableOn ℝ f (closedAnnulus ρ R)) (hM : 0 ≤ M)
    (hb : ∀ x ∈ closedAnnulus ρ R, ‖fderivWithin ℝ f (closedAnnulus ρ R) x‖ ≤ M)
    {x y : Plane} (hx : x ∈ closedAnnulus ρ R) (hy : y ∈ closedAnnulus ρ R) :
    ‖f x-f y‖ ≤ (M*(1+Real.pi))*dist x y := by
  let ψ := complexPlaneIsometry
  have hdiff : DifferentiableOn ℝ (f ∘ ψ) (closedAnnulus ρ R) := by
    simpa only [ψ,LinearIsometryEquiv.coe_toContinuousLinearEquiv,complexPlaneIsometry_annulus_preimage] using
      ψ.toContinuousLinearEquiv.comp_right_differentiableOn_iff.mpr hf
  have hbound : ∀ z ∈ closedAnnulus ρ R,
      ‖fderivWithin ℝ (f ∘ ψ) (closedAnnulus ρ R) z‖ ≤ M := by
    intro z hz
    have hz' : ψ z ∈ closedAnnulus ρ R := by
      change z ∈ ψ ⁻¹' closedAnnulus ρ R
      simpa only [ψ,complexPlaneIsometry_annulus_preimage] using hz
    have he := norm_fderivWithin_isometry ψ (closedAnnulus ρ R) (closedAnnulus_uniqueDiffOn hρ hR) f hz'
    simp only [ψ,complexPlaneIsometry_annulus_preimage] at he
    rw [he]
    exact hb _ hz'
  have hx' : ψ.symm x ∈ closedAnnulus ρ R := by
    have hh : ψ.symm x ∈ ψ ⁻¹' closedAnnulus ρ R := by simpa only [mem_preimage,ψ.apply_symm_apply] using hx
    simpa only [ψ,complexPlaneIsometry_annulus_preimage] using hh
  have hy' : ψ.symm y ∈ closedAnnulus ρ R := by
    have hh : ψ.symm y ∈ ψ ⁻¹' closedAnnulus ρ R := by simpa only [mem_preimage,ψ.apply_symm_apply] using hy
    simpa only [ψ,complexPlaneIsometry_annulus_preimage] using hh
  have h := closedAnnulus_norm_image_sub_le hρ hdiff hM hbound hx' hy'
  simpa only [Function.comp_apply,ψ.apply_symm_apply,ψ.symm.dist_map] using h

/-- Exact full norm identification on the ORIGINAL Euclidean chart domain. -/
theorem euclideanHalfAnnulus_scaledHolderNorm_isometry {ρ R a r : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    (k : ℕ) (u : Plane → F) (hu : MemScaledHolder (closedHalfAnnulus ρ R) k a r u) :
    scaledHolderNorm (complexHalfAnnulus ρ R) k a r (u ∘ complexPlaneIsometry) =
      scaledHolderNorm (closedHalfAnnulus ρ R) k a r u := by
  simpa only [complexPlaneIsometry_halfAnnulus_preimage] using
    scaledHolderNorm_isometry complexPlaneIsometry (closedHalfAnnulus ρ R) (closedHalfAnnulus_uniqueDiffOn hρ hR) u k a r hu

theorem euclideanHalfAnnulus_memScaledHolder_isometry_iff {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    (k : ℕ) (a r : ℝ) (u : Plane → F) :
    MemScaledHolder (complexHalfAnnulus ρ R) k a r (u ∘ complexPlaneIsometry) ↔
      MemScaledHolder (closedHalfAnnulus ρ R) k a r u := by
  simpa only [complexPlaneIsometry_halfAnnulus_preimage] using
    memScaledHolder_isometry_iff complexPlaneIsometry (closedHalfAnnulus ρ R) (closedHalfAnnulus_uniqueDiffOn hρ hR) u k a r

/-- The proved nonconvex mean-value bound on the actual EUCLIDEAN domain,
with its OWN original within-derivative and the SAME universal constant. -/
theorem euclideanHalfAnnulus_norm_image_sub_le {ρ R M : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {f : Plane → F} (hf : DifferentiableOn ℝ f (closedHalfAnnulus ρ R)) (hM : 0 ≤ M)
    (hb : ∀ x ∈ closedHalfAnnulus ρ R, ‖fderivWithin ℝ f (closedHalfAnnulus ρ R) x‖ ≤ M)
    {x y : Plane} (hx : x ∈ closedHalfAnnulus ρ R) (hy : y ∈ closedHalfAnnulus ρ R) :
    ‖f x-f y‖ ≤ (M*(1+Real.pi))*dist x y := by
  let ψ := complexPlaneIsometry
  have hdiff : DifferentiableOn ℝ (f ∘ ψ) (complexHalfAnnulus ρ R) := by
    simpa only [ψ,LinearIsometryEquiv.coe_toContinuousLinearEquiv,complexPlaneIsometry_halfAnnulus_preimage] using
      ψ.toContinuousLinearEquiv.comp_right_differentiableOn_iff.mpr hf
  have hbound : ∀ z ∈ complexHalfAnnulus ρ R,
      ‖fderivWithin ℝ (f ∘ ψ) (complexHalfAnnulus ρ R) z‖ ≤ M := by
    intro z hz
    have hz' : ψ z ∈ closedHalfAnnulus ρ R := by
      change z ∈ ψ ⁻¹' closedHalfAnnulus ρ R
      simpa only [ψ,complexPlaneIsometry_halfAnnulus_preimage] using hz
    have he := norm_fderivWithin_isometry ψ (closedHalfAnnulus ρ R) (closedHalfAnnulus_uniqueDiffOn hρ hR) f hz'
    simp only [ψ,complexPlaneIsometry_halfAnnulus_preimage] at he
    rw [he]
    exact hb _ hz'
  have hx' : ψ.symm x ∈ complexHalfAnnulus ρ R := by
    have hh : ψ.symm x ∈ ψ ⁻¹' closedHalfAnnulus ρ R := by simpa only [mem_preimage,ψ.apply_symm_apply] using hx
    simpa only [ψ,complexPlaneIsometry_halfAnnulus_preimage] using hh
  have hy' : ψ.symm y ∈ complexHalfAnnulus ρ R := by
    have hh : ψ.symm y ∈ ψ ⁻¹' closedHalfAnnulus ρ R := by simpa only [mem_preimage,ψ.apply_symm_apply] using hy
    simpa only [ψ,complexPlaneIsometry_halfAnnulus_preimage] using hh
  have h := complexHalfAnnulus_norm_image_sub_le hρ hdiff hM hbound hx' hy'
  simpa only [Function.comp_apply,ψ.apply_symm_apply,ψ.symm.dist_map] using h

/-- Original Euclidean-domain full Holder seminorm, with proved geometry. -/
theorem euclideanAnnulus_eHolderSeminormOn_le {ρ R M a : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {f : Plane → F} (hf : DifferentiableOn ℝ f (closedAnnulus ρ R))
    (hM : 0 ≤ M) (hR : 0 < R) (ha : a ≤ 1)
    (hb : ∀ x ∈ closedAnnulus ρ R, ‖fderivWithin ℝ f (closedAnnulus ρ R) x‖ ≤ M) :
    eHolderSeminormOn (closedAnnulus ρ R) a f ≤
      ENNReal.ofReal (M*(1+Real.pi)*(2*R)^(1-a)) := by
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  apply ENNReal.ofReal_le_ofReal
  have hMC : 0 ≤ M*(1+Real.pi) := mul_nonneg hM (by positivity)
  by_cases he : (x : Plane) = (y : Plane)
  · simp only [he,sub_self,norm_zero,zero_div]
    exact mul_nonneg hMC (Real.rpow_nonneg (by positivity) _)
  have hpos := dist_pos.mpr he
  calc
    _ ≤ (M*(1+Real.pi)*dist (x : Plane) y)/dist (x : Plane) y^a :=
      div_le_div_of_nonneg_right (euclideanAnnulus_norm_image_sub_le hρ hρR hf hM hb x.property y.property)
        (Real.rpow_pos_of_pos hpos a).le
    _ = M*(1+Real.pi)*dist (x : Plane) y^(1-a) := by
      rw [Real.rpow_sub hpos,Real.rpow_one,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le
      (closedAnnulus_dist_le x.property y.property) (sub_nonneg.mpr ha)) hMC


/-- All lower TRUE jets on the original Euclidean carrier. -/
theorem euclideanAnnulus_lower_jet_holder_bound {ρ R a : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {u : Plane → F} {k j : ℕ} (hu : ContDiffOn ℝ k u (closedAnnulus ρ R)) (hj : j < k)
    (ha : a ≤ 1)
    (hfinite : eSupNormOn (closedAnnulus ρ R)
      (iteratedFDerivWithin ℝ (j+1) u (closedAnnulus ρ R)) < ⊤) :
    eHolderSeminormOn (closedAnnulus ρ R) a
      (iteratedFDerivWithin ℝ j u (closedAnnulus ρ R)) ≤
      ENNReal.ofReal ((eSupNormOn (closedAnnulus ρ R)
        (iteratedFDerivWithin ℝ (j+1) u (closedAnnulus ρ R))).toReal*
        (1+Real.pi)*(2*R)^(1-a)) := by
  apply euclideanAnnulus_eHolderSeminormOn_le hρ hR
    (hu.differentiableOn_iteratedFDerivWithin (mod_cast hj) (closedAnnulus_uniqueDiffOn hρ hR))
    ENNReal.toReal_nonneg (hρ.trans hR) ha
  intro x hx
  rw [norm_fderivWithin_iteratedFDerivWithin]
  have h := ENNReal.toReal_mono hfinite.ne
    (ofReal_norm_le_eSupNormOn _ (iteratedFDerivWithin ℝ (j+1) u (closedAnnulus ρ R)) x hx)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h


/-- Original Euclidean-domain full Holder seminorm, with proved geometry. -/
theorem euclideanHalfAnnulus_eHolderSeminormOn_le {ρ R M a : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {f : Plane → F} (hf : DifferentiableOn ℝ f (closedHalfAnnulus ρ R))
    (hM : 0 ≤ M) (hR : 0 < R) (ha : a ≤ 1)
    (hb : ∀ x ∈ closedHalfAnnulus ρ R, ‖fderivWithin ℝ f (closedHalfAnnulus ρ R) x‖ ≤ M) :
    eHolderSeminormOn (closedHalfAnnulus ρ R) a f ≤
      ENNReal.ofReal (M*(1+Real.pi)*(2*R)^(1-a)) := by
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  apply ENNReal.ofReal_le_ofReal
  have hMC : 0 ≤ M*(1+Real.pi) := mul_nonneg hM (by positivity)
  by_cases he : (x : Plane) = (y : Plane)
  · simp only [he,sub_self,norm_zero,zero_div]
    exact mul_nonneg hMC (Real.rpow_nonneg (by positivity) _)
  have hpos := dist_pos.mpr he
  calc
    _ ≤ (M*(1+Real.pi)*dist (x : Plane) y)/dist (x : Plane) y^a :=
      div_le_div_of_nonneg_right (euclideanHalfAnnulus_norm_image_sub_le hρ hρR hf hM hb x.property y.property)
        (Real.rpow_pos_of_pos hpos a).le
    _ = M*(1+Real.pi)*dist (x : Plane) y^(1-a) := by
      rw [Real.rpow_sub hpos,Real.rpow_one,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le
      (closedHalfAnnulus_dist_le x.property y.property) (sub_nonneg.mpr ha)) hMC


/-- All lower TRUE jets on the original Euclidean carrier. -/
theorem euclideanHalfAnnulus_lower_jet_holder_bound {ρ R a : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {u : Plane → F} {k j : ℕ} (hu : ContDiffOn ℝ k u (closedHalfAnnulus ρ R)) (hj : j < k)
    (ha : a ≤ 1)
    (hfinite : eSupNormOn (closedHalfAnnulus ρ R)
      (iteratedFDerivWithin ℝ (j+1) u (closedHalfAnnulus ρ R)) < ⊤) :
    eHolderSeminormOn (closedHalfAnnulus ρ R) a
      (iteratedFDerivWithin ℝ j u (closedHalfAnnulus ρ R)) ≤
      ENNReal.ofReal ((eSupNormOn (closedHalfAnnulus ρ R)
        (iteratedFDerivWithin ℝ (j+1) u (closedHalfAnnulus ρ R))).toReal*
        (1+Real.pi)*(2*R)^(1-a)) := by
  apply euclideanHalfAnnulus_eHolderSeminormOn_le hρ hR
    (hu.differentiableOn_iteratedFDerivWithin (mod_cast hj) (closedHalfAnnulus_uniqueDiffOn hρ hR))
    ENNReal.toReal_nonneg (hρ.trans hR) ha
  intro x hx
  rw [norm_fderivWithin_iteratedFDerivWithin]
  have h := ENNReal.toReal_mono hfinite.ne
    (ofReal_norm_le_eSupNormOn _ (iteratedFDerivWithin ℝ (j+1) u (closedHalfAnnulus ρ R)) x hx)
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h


end SteklovLean.Realization.Finite.ScaledHolder


