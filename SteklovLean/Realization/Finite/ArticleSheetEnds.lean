module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.AnnulusGraphEndFlat
public import SteklovLean.Realization.Finite.FiniteTailEndEquivalence

@[expose] public section

/-! Ends of the actual ambient union of a compact central piece and
disjoint half-cylinder tails. No choice of end labels is assumed. -/
noncomputable section
open Set Topology
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open CompactComplementEnds

variable {J : Type} [Finite J] {T : ℝ}
    (F : J → HalfCylinder T → ExteriorAmbient) (hF : ∀ i, IsClosedEmbedding (F i))

def sheetUnion (C : Set ExteriorAmbient) := C ∪ ⋃ i, range (F i)

def sheetCore (C : Set ExteriorAmbient) (u : ℝ) :=
  C ∪ ⋃ i, F i '' {q | (q.1 : ℝ) ≤ u}

def sheetTail (i : J) (u : ℝ) := F i '' {q | u < (q.1 : ℝ)}

include hF in
theorem sheetCore_compact {C : Set ExteriorAmbient} (hC : IsCompact C) (u : ℝ) :
    IsCompact (sheetCore F C u) :=
  hC.union (isCompact_iUnion fun i => (isCompact_time_truncation T u).image (hF i).continuous)

include hF in
theorem sheetTime_bound {C : Set ExteriorAmbient} (hC : IsCompact C) :
    ∃ u : ℝ, ∀ i q, F i q ∈ C → (q.1 : ℝ) ≤ u := by
  have H := isCompact_iUnion fun i => (hF i).isProperMap.isCompact_preimage hC
  obtain ⟨u,hu⟩ := (H.image (show Continuous (fun q : HalfCylinder T => (q.1 : ℝ)) from
    continuous_subtype_val.comp continuous_fst)).bddAbove
  exact ⟨u,fun i q hq => hu ⟨q,mem_iUnion.mpr ⟨i,hq⟩,rfl⟩⟩

omit [Finite J] in
include hF in
theorem sheetTail_connected (i : J) (u : ℝ) : IsConnected (sheetTail F i u) := by
  let _ : PathConnectedSpace Real.Angle :=
    Function.Surjective.pathConnectedSpace (f := fun x : ℝ => (x : Real.Angle))
      (fun φ => ⟨φ.toReal,Real.Angle.coe_toReal φ⟩) Real.Angle.continuous_coe
  have hI : IsConnected {t : Ici T | u < (t : ℝ)} := by
    have eq : (Subtype.val : Ici T → ℝ) '' {t : Ici T | u < (t : ℝ)} = Ici T ∩ Ioi u := by
      ext t
      exact ⟨fun ⟨s,hs,e⟩ => e ▸ ⟨s.property,hs⟩,fun h => ⟨⟨t,h.1⟩,h.2,rfl⟩⟩
    refine ⟨⟨⟨max T (u+1),mem_Ici.mpr (le_max_left _ _)⟩,lt_of_lt_of_le (show u < u+1 by linarith) (le_max_right T _)⟩,?_⟩
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [eq]
    exact ((convex_Ici T).inter (convex_Ioi u)).isPreconnected
  have E : {q : HalfCylinder T | u < (q.1 : ℝ)} =
      {t : Ici T | u < (t : ℝ)} ×ˢ (univ : Set Real.Angle) := by
    ext q
    exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
  unfold sheetTail
  rw [E]
  exact (hI.prod isConnected_univ).image _ (hF i).continuous.continuousOn

variable (hd : Pairwise fun i j => Disjoint (range (F i)) (range (F j)))

include hF hd in
theorem sheetUnion_ends {C : Set ExteriorAmbient} (hC : IsCompact C) :
    ∃ e : SourceEnd ↥(sheetUnion F C) ≃ J, ∃ b : ℝ,
      ∀ n : ℕ, ∃ K : Compacta ↥(sheetUnion F C),
        K.val = Subtype.val ⁻¹' sheetCore F C (b+n) ∧
        ∀ a, neighborhood a K = Subtype.val ⁻¹' sheetTail F (e a) (b+n) := by
  obtain ⟨b,hb⟩ := sheetTime_bound F hF hC
  let M := sheetUnion F C
  have sub (i q) : F i q ∈ M := Or.inr (mem_iUnion.mpr ⟨i,mem_range_self q⟩)
  have subK (n : ℕ) : sheetCore F C (b+n) ⊆ M := by
    rintro x (hx|hx)
    · exact Or.inl hx
    obtain ⟨i,q,_,rfl⟩ := mem_iUnion.mp hx
    exact sub i q
  let K : ℕ → Compacta ↥M := fun n => ⟨Subtype.val ⁻¹' sheetCore F C (b+n),by
    rw [IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_of_subset]
    · exact sheetCore_compact F hF hC _
    · simpa using subK n⟩
  let P := fun i (n : ℕ) => (Subtype.val : ↥M → ExteriorAmbient) ⁻¹' sheetTail F i (b+n)
  have monoK : Monotone (fun n => (K n).val) := by
    intro m n h x hx
    change x.val ∈ sheetCore F C (b+m) at hx
    rcases hx with h'|h'
    · exact Or.inl h'
    obtain ⟨i,q,hq,e⟩ := mem_iUnion.mp h'
    exact Or.inr (mem_iUnion.mpr ⟨i,q,le_trans hq (by gcongr : b+(m:ℝ) ≤ b+n),e⟩)
  have co (A : Compacta ↥M) : ∃ n, A.val ⊆ (K n).val := by
    obtain ⟨u,hu⟩ := sheetTime_bound F hF (A.property.image continuous_subtype_val)
    obtain ⟨n,hn⟩ := exists_nat_gt (u-b)
    refine ⟨n,fun x hx => ?_⟩
    rcases x.property with h|h
    · exact Or.inl h
    obtain ⟨i,q,e⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨i,q,(hu i q ⟨x,hx,e.symm⟩).trans (by linarith),e⟩)
  have dis (n) : Pairwise fun i j => Disjoint (P i n) (P j n) := by
    intro i j ne
    exact ((hd ne).mono (image_subset_range _ _) (image_subset_range _ _)).preimage _
  have outside (i) (n : ℕ) : P i n = (K n).valᶜ ∩
      ((Subtype.val : ↥M → ExteriorAmbient) ⁻¹' ⋃ j : {j // j ≠ i}, range (F j.val))ᶜ := by
    ext x
    constructor
    · rintro ⟨q,hq,e⟩
      change b+n < (q.1 : ℝ) at hq
      constructor
      · intro hx
        change x.val ∈ sheetCore F C (b+n) at hx
        rw [← e] at hx
        rcases hx with h|h
        · linarith [hb i q h]
        obtain ⟨j,p,hp,ep⟩ := mem_iUnion.mp h
        by_cases hji : j = i
        · subst j
          exact hq.not_ge ((hF i).injective ep ▸ hp)
        · exact disjoint_left.mp (hd hji) ⟨p,ep⟩ (mem_range_self q)
      · intro hx
        obtain ⟨j,hj⟩ := mem_iUnion.mp hx
        exact disjoint_left.mp (hd j.property) hj ⟨q,e⟩
    · rintro ⟨hk,ho⟩
      rcases x.property with h|h
      · exact (hk (Or.inl h)).elim
      obtain ⟨j,p,ep⟩ := mem_iUnion.mp h
      have eji : j = i := by
        by_contra ne
        exact ho (mem_iUnion.mpr ⟨⟨j,ne⟩,p,ep⟩)
      subst j
      exact ⟨p,lt_of_not_ge (a := b+(n:ℝ)) (b := (p.1:ℝ)) (fun hp => hk (Or.inr (mem_iUnion.mpr ⟨i,p,hp,ep⟩))),ep⟩
  have hop (i n) : IsOpen (P i n) := by
    rw [outside]
    exact (K n).property.isClosed.isOpen_compl.inter
      ((isClosed_iUnion_of_finite (fun j : {j // j ≠ i} => (hF j.val).isClosed_range)).preimage
        continuous_subtype_val).isOpen_compl
  have cover (n) : (⋃ i, P i n) = (K n).valᶜ := by
    apply le_antisymm (iUnion_subset (fun i => (outside i n).le.trans inter_subset_left))
    intro x hx
    rcases x.property with h|h
    · exact (hx (Or.inl h)).elim
    obtain ⟨i,q,e⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨i,q,lt_of_not_ge (a := b+(n:ℝ)) (b := (q.1:ℝ)) (fun hq => hx (Or.inr (mem_iUnion.mpr ⟨i,q,hq,e⟩))),e⟩
  have conn (i n) : IsConnected (P i n) := by
    have hh := sheetTail_connected F hF i (b+n)
    have E : Subtype.val '' P i n = sheetTail F i (b+n) := by
      apply image_preimage_eq_of_subset
      rintro _ ⟨q,_,rfl⟩
      exact ⟨⟨_,sub i q⟩,rfl⟩
    rw [← E] at hh
    exact ⟨hh.nonempty.of_image,IsInducing.subtypeVal.isPreconnected_image.mp hh.isPreconnected⟩
  have nest (i) : Antitone (P i) := by
    rintro m n h x ⟨q,hq,e⟩
    exact ⟨q,lt_of_le_of_lt (by gcongr : b+(m:ℝ) ≤ b+n) hq,e⟩
  exact ⟨FiniteTailEndEquivalence.endLabel K monoK P hop conn dis cover nest co,b,
    fun n => ⟨K n,rfl,fun a =>
      FiniteTailEndEquivalence.neighborhood_eq_tail K monoK P hop conn dis cover nest co a n⟩⟩


variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hT : Real.artanh c ≤ T)

def tubeBase (h : Real.artanh c ≤ T) (q : HalfCylinder T) : HalfCylinder (Real.artanh c) :=
  (⟨q.1.val,h.trans q.1.property⟩,q.2)

def normalTail (v : HalfCylinder T → ℝ) (q : HalfCylinder T) :=
  articleEndNormalTubeMap c (tubeBase hT q) (v q)

theorem normalTail_continuous {v : HalfCylinder T → ℝ} (hv : Continuous v) :
    Continuous (normalTail hT v) := by
  have hz : Continuous (fun q : HalfCylinder T => (AddCircle.homeomorphCircle' q.2 : ℂ)) :=
    continuous_subtype_val.comp (AddCircle.homeomorphCircle'.continuous.comp continuous_snd)
  have ht : Continuous (fun q : HalfCylinder T => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hr : Continuous (fun q : HalfCylinder T => articleEndNormalTubeRadius c (tubeBase hT q) (v q)) :=
    (continuous_const.mul (Real.continuous_cosh.comp ht)).sub
      (hv.div (Real.continuous_cosh.comp ht) (fun _ => (Real.cosh_pos _).ne'))
  unfold normalTail articleEndNormalTubeMap
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hr.mul (Complex.continuous_re.comp hz)
  · exact hr.mul (Complex.continuous_im.comp hz)
  · have htan : Continuous (fun q : HalfCylinder T => Real.tanh q.1) := by
      simp_rw [Real.tanh_eq_sinh_div_cosh]
      exact (Real.continuous_sinh.comp ht).div (Real.continuous_cosh.comp ht)
        (fun _ => (Real.cosh_pos _).ne')
    exact (continuous_const.add (continuous_const.mul (ht.sub continuous_const))).add (hv.mul htan)

theorem tube_radius_le (c : ℝ) (q : HalfCylinder (Real.artanh c)) (v : ℝ) :
    articleEndNormalTubeRadius c q v ≤ ‖articleEndNormalTubeMap c q v‖ := by
  let z : ℂ := (AddCircle.homeomorphCircle' q.2 : Circle)
  let r := articleEndNormalTubeRadius c q v
  have hz : z.re^2 + z.im^2 = 1 := by
    have hn : ‖z‖^2 = 1 := by rw [show ‖z‖ = 1 from Circle.norm_coe _,one_pow]
    rw [Complex.sq_norm,Complex.normSq_apply] at hn
    nlinarith
  have E : r^2 = (r*z.re)^2 + (r*z.im)^2 := by
    rw [mul_pow,mul_pow,← mul_add,hz,mul_one]
  have H : r^2 ≤ ‖articleEndNormalTubeMap c q v‖^2 := by
    rw [sphereChart_norm_sq_coords]
    exact E.le.trans (le_add_of_nonneg_right (sq_nonneg _))
  change r ≤ _
  nlinarith [norm_nonneg (articleEndNormalTubeMap c q v)]

include hc hc1 in
theorem normalTail_embedding {v : HalfCylinder T → ℝ} (hv : Continuous v)
    (hs : ∀ q, |v q / Real.cosh q.1| < 1/2 * annulusRadius c q.1) :
    IsClosedEmbedding (normalTail hT v) := by
  have hp : IsProperMap (normalTail hT v) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨normalTail_continuous hT hv,?_⟩
    intro K hK
    obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
    refine (isCompact_time_truncation T (4*B/neckScale c)).of_isClosed_subset
      (hK.isClosed.preimage (normalTail_continuous hT hv)) ?_
    intro q hq
    have H := (tube_radius_le c (tubeBase hT q) (v q)).trans (hB _ hq)
    change neckScale c * Real.cosh q.1 - v q / Real.cosh q.1 ≤ B at H
    have hu := (abs_lt.mp (hs q)).2
    unfold annulusRadius at hu
    have ht : (q.1 : ℝ) ≤ 2*Real.cosh q.1 := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp (q.1 : ℝ),Real.exp_pos (-(q.1 : ℝ))]
    have hpos := neckScale_pos hc hc1
    exact (le_div_iff₀ hpos).mpr (by linarith [mul_le_mul_of_nonneg_left ht hpos.le])
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hp.continuous ?_ hp.isClosedMap
  intro p q he
  have e := articleEndNormalTubeMap_injective hc hc1 (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (q₁ := tubeBase hT p) (q₂ := tubeBase hT q) (v₁ := v p) (v₂ := v q)
    (hs p) (hs q) he
  exact Prod.ext (Subtype.ext (congrArg (fun a => a.1.1.val) e))
    (congrArg (fun a => a.1.2) e)

include hc hc1 in
theorem tube_small_of_growth {t v K : ℝ} (hK : 0 < K) (ht : 1 ≤ t)
    (hlarge : 16*K/neckScale c < t) (hv : |v| ≤ K*(1+t)) :
    |v / Real.cosh t| < 1/2 * annulusRadius c t := by
  have hpos := neckScale_pos hc hc1
  have hcosh : t ≤ 2*Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp t,Real.exp_pos (-t)]
  rw [abs_div,abs_of_pos (Real.cosh_pos t),div_lt_iff₀ (Real.cosh_pos t),annulusRadius]
  have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hpos).mp hlarge) (show 0 < t by linarith)
  have h2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ t by linarith) hcosh 2) hpos.le
  linarith [mul_le_mul_of_nonneg_left ht hK.le]

include hc hc1 in
theorem normalTail_ends (v : J → HalfCylinder T → ℝ) (hv : ∀ i, Continuous (v i))
    (hdist : ∀ q, Function.Injective (fun i => v i q))
    {K : ℝ} (hK : 0 < K) (ht : 1 ≤ T) (hlarge : 16*K/neckScale c < T)
    (hg : ∀ i q, |v i q| ≤ K*(1+(q.1 : ℝ)))
    {C : Set ExteriorAmbient} (hC : IsCompact C) :
    let M := sheetUnion (fun i => normalTail hT (v i)) C
    Nat.card (SourceEnd ↥M) = Nat.card J ∧
    ∃ e : SourceEnd ↥M ≃ J, ∃ b : ℝ, ∀ n : ℕ, ∃ A : Compacta ↥M,
      A.val = Subtype.val ⁻¹' sheetCore (fun i => normalTail hT (v i)) C (b+n) ∧
      ∀ a, neighborhood a A = Subtype.val ⁻¹'
        sheetTail (fun i => normalTail hT (v i)) (e a) (b+n) := by
  intro M
  let G := fun i => normalTail hT (v i)
  have hs (i q) : |v i q / Real.cosh q.1| < 1/2 * annulusRadius c q.1 :=
    tube_small_of_growth hc hc1 hK (ht.trans q.1.property) (hlarge.trans_le q.1.property) (hg i q)
  have hG (i) : IsClosedEmbedding (G i) := normalTail_embedding hc hc1 hT (hv i) (hs i)
  have hdis : Pairwise fun i j => Disjoint (range (G i)) (range (G j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ ⟨q,e⟩
    have eq := articleEndNormalTubeMap_injective hc hc1 (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) (q₁ := tubeBase hT q) (q₂ := tubeBase hT p) (v₁ := v j q) (v₂ := v i p)
      (hs j q) (hs i p) e
    have ep : q = p := Prod.ext (Subtype.ext (congrArg (fun a => a.1.1.val) eq))
      (congrArg (fun a => a.1.2) eq)
    subst q
    exact hij (hdist p (congrArg Prod.snd eq.symm))
  obtain ⟨e,H⟩ := sheetUnion_ends G hG hdis hC
  exact ⟨Nat.card_congr e,e,H⟩

/-- The physical auxiliary exponential on the quotient cylinder. -/
def auxiliaryTail (v : HalfCylinder T → ℝ) (q : HalfCylinder T) :=
  let p := tubeBase hT q
  AnnulusGraph.endpoint ((annulusCylinderPosition c p,articleAnnulusCylinderNormal c p),v q)

include hc hc1 in
theorem auxiliaryTail_eq {K : ℝ} (hK : 0 < K) (ht : 1 ≤ T)
    (hlarge : 8*(3+4*K)/neckScale c < T)
    (v : HalfCylinder T → ℝ) (hg : ∀ q, |v q| ≤ K*(1+(q.1 : ℝ))) (q : HalfCylinder T) :
    let p := tubeBase hT q
    auxiliaryTail hT v q = normalTail hT v q ∧
    ∀ y, AnnulusGraph.ExpEndpoint (annulusCylinderPosition c p) (articleAnnulusCylinderNormal c p)
      (v q) y ↔ normalTail hT v q = y := by
  intro p
  let t := (q.1 : ℝ)
  have ht' : 1 ≤ t := ht.trans q.1.property
  have hpos := neckScale_pos hc hc1
  have hsq : t^2 ≤ 8*Real.cosh t := by
    have H : Real.exp t = Real.exp (t/2)^2 := by rw [sq,← Real.exp_add]; ring_nf
    rw [Real.cosh_eq,H]
    nlinarith [Real.add_one_le_exp (t/2),Real.exp_pos (-t)]
  have hr : 3+2*|v q| < annulusRadius c t := by
    have H := (div_lt_iff₀ hpos).mp (hlarge.trans_le q.1.property)
    have h' : |v q| ≤ K*(1+t) := hg q
    unfold annulusRadius
    change 8*(3+4*K) < t*neckScale c at H
    linarith [mul_lt_mul_of_pos_left H (show 0 < t by linarith),
      mul_le_mul_of_nonneg_left hsq hpos.le,mul_le_mul_of_nonneg_left ht' hK.le]
  have H := tube_radius_le c p 0
  rw [articleEndNormalTubeMap_eq_position_add_normal,zero_smul,add_zero,
    articleEndNormalTubeRadius,zero_div,sub_zero] at H
  have hn := articleAnnulusCylinderNormal_unit c p
  rw [real_inner_self_eq_norm_sq] at hn
  have hn' : ‖articleAnnulusCylinderNormal c p‖ = 1 := by
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal c p)]
  have hflat := AnnulusGraph.relative_flat (p := annulusCylinderPosition c p)
    (v := articleAnnulusCylinderNormal c p) (h := v q)
    (by rw [hn',mul_one]; exact hr.trans_le H)
  unfold normalTail
  rw [articleEndNormalTubeMap_eq_position_add_normal]
  exact ⟨hflat.1,hflat.2.1⟩

include hc hc1 in
theorem auxiliaryTail_end_count (v : J → HalfCylinder T → ℝ) (hv : ∀ i, Continuous (v i))
    (hdist : ∀ q, Function.Injective (fun i => v i q))
    {K : ℝ} (hK : 0 < K) (ht : 1 ≤ T) (hlarge : 8*(3+4*K)/neckScale c < T)
    (hg : ∀ i q, |v i q| ≤ K*(1+(q.1 : ℝ)))
    {C : Set ExteriorAmbient} (hC : IsCompact C) :
    Nat.card (SourceEnd ↥(sheetUnion (fun i => auxiliaryTail hT (v i)) C)) = Nat.card J := by
  have E : (fun i => auxiliaryTail hT (v i)) = (fun i => normalTail hT (v i)) :=
    funext fun i => funext fun q => (auxiliaryTail_eq hc hc1 hT hK ht hlarge _ (hg i) q).1
  rw [E]
  exact (normalTail_ends hc hc1 hT v hv hdist hK ht
    (lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) (neckScale_pos hc hc1).le)
      hlarge) hg hC).1

end SteklovLean.Realization.Finite.BridgeScale
