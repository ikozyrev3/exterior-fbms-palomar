module

public import SteklovLean.Realization.Finite.ArticleAuxiliaryAmbientGeodesicFlow
public import SteklovLean.Realization.Finite.ArticleCompactBoundarySprayFlow

@[expose] public section

/-! A single actual auxiliary spray flow over a neighborhood of all
unit-position/bounded-speed phases. Radial homogeneity will extend this
compact phase flow to the unbounded normal phases of the article surface. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Bundle Set Metric
open scoped ContDiff Topology RealInnerProductSpace Manifold

namespace SteklovLean.Realization.Finite

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionChartConormal
open HigherCodimensionStandardExteriorFBMS (standardBasis)

local notation "AuxPhase" => ExteriorAmbient × ExteriorAmbient


/-- Compact phase annulus covering all article initial phases whose radius is
between one and four, with a margin around the lower exterior boundary. -/
def articleSectionTwoAuxiliaryCompactPhaseSet : Set AuxPhase :=
  (closedBall (0 : ExteriorAmbient) 5 ∩
    (ball (0 : ExteriorAmbient) (1 / 2))ᶜ) ×ˢ
      closedBall (0 : ExteriorAmbient) 5

/-- The exact Section 2 spray admits one smooth flow on a neighborhood of
every phase in a compact exterior annulus with bounded velocity. This finite
gluing result uses the true cutoff metric and includes its transition region. -/
theorem articleSectionTwoAuxiliaryAmbientGeodesicSpray_gluedCompactPhaseFlow :
    ∃ (η : ℝ) (V : Set AuxPhase) (β : AuxPhase × ℝ → AuxPhase),
      0 < η ∧ IsOpen V ∧ articleSectionTwoAuxiliaryCompactPhaseSet ⊆ V ∧
      ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) ∧
      (∀ z ∈ V, β (z, 0) = z) ∧
      ∀ z ∈ V, ∀ t ∈ ball (0 : ℝ) η,
        (β (z, t)).1 ≠ 0 ∧
        HasDerivAt (fun s => β (z, s))
          (articleSectionTwoAuxiliaryAmbientGeodesicSpray (β (z, t))) t := by
  classical
  let K : Set AuxPhase := articleSectionTwoAuxiliaryCompactPhaseSet
  have hKcompact : IsCompact K := by
    have hposition : IsCompact
        (closedBall (0 : ExteriorAmbient) 5 ∩
          (ball (0 : ExteriorAmbient) (1 / 2))ᶜ) :=
      (isCompact_closedBall (0 : ExteriorAmbient) 5).inter_right
        isOpen_ball.isClosed_compl
    exact hposition.prod (isCompact_closedBall (0 : ExteriorAmbient) 5)
  let Ksub := {z : AuxPhase // z ∈ K}
  have hlocal (z : Ksub) :
      ∃ (δ : ℝ) (α : AuxPhase × ℝ → AuxPhase),
        0 < δ ∧ δ ≤ 1 / 8 ∧
        ContDiffOn ℝ ∞ α (ball (z : AuxPhase) δ ×ˢ ball (0 : ℝ) δ) ∧
        (∀ q ∈ ball (z : AuxPhase) δ, α (q, 0) = q) ∧
        ∀ q ∈ ball (z : AuxPhase) δ, ∀ t ∈ ball (0 : ℝ) δ,
          (α (q, t)).1 ≠ 0 ∧
          HasDerivAt (fun s => α (q, s))
            (articleSectionTwoAuxiliaryAmbientGeodesicSpray (α (q, t))) t := by
    have hcenterNotBall : (z : AuxPhase).1 ∉
        ball (0 : ExteriorAmbient) (1 / 2) := z.2.1.2
    have hcenterLower : (1 / 2 : ℝ) ≤ ‖(z : AuxPhase).1‖ := by
      have hdist : ¬ dist (z : AuxPhase).1 0 < 1 / 2 := by
        simpa [Metric.mem_ball] using hcenterNotBall
      simpa [dist_zero_right] using (le_of_not_gt hdist)
    have hcenterNe : (z : AuxPhase).1 ≠ 0 := by
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hcenterLower)
    obtain ⟨δ₀, α, hδ₀, hα, h0, hflow⟩ :=
      articleSectionTwoAuxiliaryAmbientGeodesicSpray_exists_smooth_flow
        (z : AuxPhase).1 (z : AuxPhase).2 hcenterNe
    let δ := min δ₀ (1 / 8 : ℝ)
    refine ⟨δ, α, lt_min hδ₀ (by norm_num), min_le_right _ _, ?_, ?_, ?_⟩
    · apply hα.mono
      intro w hw
      exact ⟨ball_subset_ball (min_le_left _ _) hw.1,
        ball_subset_ball (min_le_left _ _) hw.2⟩
    · intro q hq
      exact h0 q (ball_subset_ball (min_le_left _ _) hq)
    · intro q hq t ht
      obtain ⟨hpos, hderiv, _⟩ := hflow q
        (ball_subset_ball (min_le_left _ _) hq) t
        (ball_subset_ball (min_le_left _ _) ht)
      exact ⟨hpos, hderiv⟩
  choose δ α hδ hδle hα h0 hflow using hlocal
  let U : Ksub → Set AuxPhase := fun z => ball (z : AuxPhase) (δ z / 2)
  have hUopen : ∀ z : Ksub, IsOpen (U z) := fun _ => isOpen_ball
  have hcover : K ⊆ ⋃ z : Ksub, U z := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩,
      mem_ball_self (half_pos (hδ ⟨z, hz⟩))⟩
  obtain ⟨s, hs⟩ := hKcompact.elim_finite_subcover U hUopen hcover
  obtain ⟨τ, hτ, hτle⟩ :=
    finiteSet_positive_common_lowerBound s δ (fun z hz => hδ z)
  have hagree : ∀ p : Ksub, p ∈ s → ∀ q : Ksub, q ∈ s →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ w : AuxPhase,
          w ∈ (closedBall (p : AuxPhase) (δ p / 2) ∩
            closedBall (q : AuxPhase) (δ q / 2)) →
          ∀ t ∈ ball (0 : ℝ) ε, α p (w, t) = α q (w, t) := by
    intro p hp q hq
    let J : Set AuxPhase :=
      closedBall (p : AuxPhase) (δ p / 2) ∩
        closedBall (q : AuxPhase) (δ q / 2)
    have hJcompact : IsCompact J := by
      exact (isCompact_closedBall (p : AuxPhase) (δ p / 2)).inter_right
        Metric.isClosed_closedBall
    have hJp : J ⊆ ball (p : AuxPhase) (δ p) := by
      intro w hw
      apply Metric.mem_ball.mpr
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hw.1)
        (by linarith [hδ p])
    have hJq : J ⊆ ball (q : AuxPhase) (δ q) := by
      intro w hw
      apply Metric.mem_ball.mpr
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hw.2)
        (by linarith [hδ q])
    have hfieldAt : ∀ w ∈ J,
        ContDiffAt ℝ 1 articleSectionTwoAuxiliaryAmbientGeodesicSpray w := by
      intro w hw
      have hcenterLower : (1 / 2 : ℝ) ≤ ‖(p : AuxPhase).1‖ := by
        have hnot : ¬ dist (p : AuxPhase).1 0 < 1 / 2 := by
          simpa [Metric.mem_ball] using p.2.1.2
        simpa [dist_zero_right] using (le_of_not_gt hnot)
      have hposdiff : ‖w.1 - (p : AuxPhase).1‖ ≤ dist w p := by
        calc
          ‖w.1 - (p : AuxPhase).1‖ = ‖(w - (p : AuxPhase)).1‖ := by simp
          _ ≤ ‖w - (p : AuxPhase)‖ := by
            simpa using (norm_fst_le (w - (p : AuxPhase)))
          _ = dist w p := by rw [dist_eq_norm]
      have hposbound : ‖w.1 - (p : AuxPhase).1‖ ≤ δ p / 2 :=
        hposdiff.trans (Metric.mem_closedBall.mp hw.1)
      have hwpos : w.1 ≠ 0 := by
        intro hz
        rw [hz, zero_sub, norm_neg] at hposbound
        have hδsmall : δ p / 2 ≤ 1 / 16 := by linarith [hδle p]
        linarith
      exact (articleSectionTwoAuxiliaryAmbientGeodesicSpray_contDiffOn.contDiffAt
        (articleAuxiliaryAmbientGeodesicDomain_isOpen.mem_nhds hwpos)).of_le
          (by norm_num)
    exact smoothLocalFlows_agree_uniform_on_compact
      articleSectionTwoAuxiliaryAmbientGeodesicSpray J
      (ball (p : AuxPhase) (δ p)) (ball (q : AuxPhase) (δ q))
      (δ p) (δ q) (α p) (α q) hJcompact hJp hJq isOpen_ball isOpen_ball
      (hα p) (hα q) (hδ p) (hδ q) (h0 p) (h0 q)
      (fun z hz t ht => (hflow p z hz t ht).2)
      (fun z hz t ht => (hflow q z hz t ht).2)
      hfieldAt
  let pairs : Finset (Ksub × Ksub) := s.product s
  let radius : Ksub × Ksub → ℝ := fun pq =>
    if hp : pq.1 ∈ s then
      if hq : pq.2 ∈ s then Classical.choose (hagree pq.1 hp pq.2 hq)
      else 1
    else 1
  have hradius : ∀ pq ∈ pairs, 0 < radius pq := by
    intro pq hpq
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    have heq : radius pq = Classical.choose (hagree pq.1 hp pq.2 hq) := by
      simp [radius, hp, hq]
    rw [heq]
    exact (Classical.choose_spec (hagree pq.1 hp pq.2 hq)).1
  obtain ⟨τ₀, hτ₀, hτ₀le⟩ :=
    finiteSet_positive_common_lowerBound pairs radius hradius
  let η : ℝ := min τ τ₀
  have hη : 0 < η := lt_min hτ hτ₀
  have hηδ (p : Ksub) (hp : p ∈ s) : η ≤ δ p :=
    (min_le_left _ _).trans (hτle p hp)
  have hηpair (p q : Ksub) (hp : p ∈ s) (hq : q ∈ s) :
      η ≤ radius (p, q) :=
    (min_le_right _ _).trans
      (hτ₀le (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩))
  have hagreeUniform (p q : Ksub) (hp : p ∈ s) (hq : q ∈ s)
      (w : AuxPhase)
      (hw : w ∈ (closedBall (p : AuxPhase) (δ p / 2) ∩
        closedBall (q : AuxPhase) (δ q / 2)))
      (t : ℝ) (ht : t ∈ ball (0 : ℝ) η) : α p (w, t) = α q (w, t) := by
    have hspec := Classical.choose_spec (hagree p hp q hq)
    have hradiusEq : radius (p, q) = Classical.choose (hagree p hp q hq) := by
      simp [radius, hp, hq]
    have hbound : η ≤ Classical.choose (hagree p hp q hq) := by
      rw [← hradiusEq]
      exact hηpair p q hp hq
    exact hspec.2 w hw t (ball_subset_ball hbound ht)
  let V : Set AuxPhase := ⋃ p ∈ s, ball (p : AuxPhase) (δ p / 2)
  let β : AuxPhase × ℝ → AuxPhase := fun w =>
    if hw : w.1 ∈ V then α (Classical.choose (Set.mem_iUnion₂.mp hw)) w else 0
  have hlocalEq (p : Ksub) (hp : p ∈ s) (w : AuxPhase)
      (hw : w ∈ ball (p : AuxPhase) (δ p / 2))
      (t : ℝ) (ht : t ∈ ball (0 : ℝ) η) : β (w, t) = α p (w, t) := by
    have hv : w ∈ V := Set.mem_iUnion₂.mpr ⟨p, hp, hw⟩
    let witness := Set.mem_iUnion₂.mp hv
    let q := Classical.choose witness
    have hq := Classical.choose_spec witness
    have hwclosedP : w ∈ closedBall (p : AuxPhase) (δ p / 2) :=
      Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hw))
    have hwclosedQ : w ∈ closedBall (q : AuxPhase) (δ q / 2) :=
      Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hq.2))
    have heq := hagreeUniform p q hp hq.1 w ⟨hwclosedP, hwclosedQ⟩ t ht
    have hβeq : β (w, t) = α q (w, t) := by
      dsimp [β]
      rw [dite_eq_left hv]
    exact hβeq.trans heq.symm
  have hlocalSmooth (p : Ksub) (hp : p ∈ s) :
      ContDiffOn ℝ ∞ β
        (ball (p : AuxPhase) (δ p / 2) ×ˢ ball (0 : ℝ) η) := by
    apply ((hα p).mono ?_).congr
    · intro w hw
      exact hlocalEq p hp w.1 hw.1 w.2 hw.2
    · intro w hw
      exact ⟨ball_subset_ball (by linarith [hδ p]) hw.1,
        ball_subset_ball (hηδ p hp) hw.2⟩
  have hVopen : IsOpen V := by
    apply isOpen_iUnion
    intro p
    apply isOpen_iUnion
    intro hp
    exact isOpen_ball
  let D : Ksub → Set (AuxPhase × ℝ) := fun p =>
    if hp : p ∈ s then
      ball (p : AuxPhase) (δ p / 2) ×ˢ ball (0 : ℝ) η else ∅
  have hDopen : ∀ p, IsOpen (D p) := by
    intro p
    by_cases hp : p ∈ s
    · simp [D, hp, isOpen_ball.prod isOpen_ball]
    · simp [D, hp]
  have hDsmooth : ∀ p, ContDiffOn ℝ ∞ β (D p) := by
    intro p
    by_cases hp : p ∈ s
    · simpa [D, hp] using hlocalSmooth p hp
    · simp [D, hp]
  have hDunion : (⋃ p, D p) = V ×ˢ ball (0 : ℝ) η := by
    ext w
    constructor
    · intro hw
      obtain ⟨p, hwp⟩ := Set.mem_iUnion.mp hw
      by_cases hp : p ∈ s
      · have hDval : D p =
            ball (p : AuxPhase) (δ p / 2) ×ˢ ball (0 : ℝ) η := by simp [D, hp]
        rw [hDval] at hwp
        rcases hwp with ⟨hz, ht⟩
        exact ⟨Set.mem_iUnion₂.mpr ⟨p, hp, hz⟩, ht⟩
      · have hDval : D p = (∅ : Set (AuxPhase × ℝ)) := by simp [D, hp]
        rw [hDval] at hwp
        exact hwp.elim
    · rintro ⟨hz, ht⟩
      obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hz
      apply Set.mem_iUnion.mpr
      refine ⟨p, ?_⟩
      have hDval : D p =
          ball (p : AuxPhase) (δ p / 2) ×ˢ ball (0 : ℝ) η := by simp [D, hp]
      rw [hDval]
      exact ⟨hzp, ht⟩
  have hβsmooth : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) := by
    rw [← hDunion]
    exact ContDiffOn.iUnion_of_isOpen hDsmooth hDopen
  have hβinitial : ∀ z ∈ V, β (z, 0) = z := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hz
    exact (hlocalEq p hp z hzp 0 (mem_ball_self hη)).trans
      (h0 p z (ball_subset_ball (by linarith [hδ p]) hzp))
  have hβflow : ∀ z ∈ V, ∀ t ∈ ball (0 : ℝ) η,
      (β (z, t)).1 ≠ 0 ∧
      HasDerivAt (fun t' => β (z, t'))
        (articleSectionTwoAuxiliaryAmbientGeodesicSpray (β (z, t))) t := by
    intro z hz t ht
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp hz
    have hzpFull : z ∈ ball (p : AuxPhase) (δ p) :=
      ball_subset_ball (by linarith [hδ p]) hzp
    have hpath : (fun t' => β (z, t')) =ᶠ[𝓝 t]
        (fun t' => α p (z, t')) := by
      filter_upwards [isOpen_ball.mem_nhds ht] with t' ht'
      exact hlocalEq p hp z hzp t' ht'
    obtain ⟨hpos, hderiv⟩ :=
      hflow p z hzpFull t (ball_subset_ball (hηδ p hp) ht)
    have hderiv' := hderiv.congr_of_eventuallyEq hpath
    have hvelocity : articleSectionTwoAuxiliaryAmbientGeodesicSpray (α p (z, t)) =
        articleSectionTwoAuxiliaryAmbientGeodesicSpray (β (z, t)) := by
      rw [← hlocalEq p hp z hzp t ht]
    rw [hvelocity] at hderiv'
    exact ⟨by simpa [← hlocalEq p hp z hzp t ht] using hpos, hderiv'⟩
  refine ⟨η, V, β, hη, hVopen, ?_, hβsmooth, hβinitial, hβflow⟩
  intro z hz
  obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.mp (hs hz)
  exact Set.mem_iUnion₂.mpr ⟨p, hp, hzp⟩


/-- Open phase region where a straight trajectory remains inside the exact
metric's flat outer tail for a common time interval. -/
def articleSectionTwoAuxiliaryOuterPhaseDomain : Set AuxPhase :=
  {q | 13 / 4 < ‖q.1‖ ∧ ‖q.2‖ < (3 / 2 : ℝ) * ‖q.1‖}

theorem articleSectionTwoAuxiliaryOuterPhaseDomain_isOpen :
    IsOpen articleSectionTwoAuxiliaryOuterPhaseDomain := by
  change IsOpen ({q : AuxPhase | 13 / 4 < ‖q.1‖} ∩
    {q : AuxPhase | ‖q.2‖ < (3 / 2 : ℝ) * ‖q.1‖})
  exact (isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_lt (by fun_prop) (by fun_prop))

/-- The straight phase candidate solves the exact Section 2 spray equation
on an open neighborhood of every sufficiently large relative-speed phase,
with a common time interval. -/
theorem articleSectionTwoAuxiliaryAmbientStraightPhaseFlow_exact_on_outerDomain
    (q : AuxPhase) (hq : q ∈ articleSectionTwoAuxiliaryOuterPhaseDomain)
    (t : ℝ) (ht : t ∈ ball (0 : ℝ) (1 / 32)) :
    (articleSectionTwoAuxiliaryAmbientStraightPhaseFlow (q, t)).1 ≠ 0 ∧
    HasDerivAt
      (fun s => articleSectionTwoAuxiliaryAmbientStraightPhaseFlow (q, s))
      (articleSectionTwoAuxiliaryAmbientGeodesicSpray
        (articleSectionTwoAuxiliaryAmbientStraightPhaseFlow (q, t))) t := by
  have htime : |t| < 1 / 32 := by
    change dist t 0 < 1 / 32 at ht
    rw [dist_zero_right, Real.norm_eq_abs] at ht
    exact ht
  have houter : 3 < ‖q.1 + t • q.2‖ := by
    have hreverse : ‖q.1‖ ≤ ‖q.1 + t • q.2‖ + ‖t • q.2‖ := by
      calc
        ‖q.1‖ = ‖(q.1 + t • q.2) - t • q.2‖ := by congr 1 <;> abel
        _ ≤ ‖q.1 + t • q.2‖ + ‖t • q.2‖ := norm_sub_le _ _
    have hsmul : ‖t • q.2‖ = |t| * ‖q.2‖ := norm_smul t q.2
    have hproduct : |t| * ‖q.2‖ < (3 / 64 : ℝ) * ‖q.1‖ := by
      calc
        |t| * ‖q.2‖ ≤ (1 / 32 : ℝ) * ‖q.2‖ :=
          mul_le_mul_of_nonneg_right htime.le (norm_nonneg q.2)
        _ < (1 / 32 : ℝ) * ((3 / 2 : ℝ) * ‖q.1‖) :=
          mul_lt_mul_of_pos_left hq.2 (by norm_num)
        _ = (3 / 64 : ℝ) * ‖q.1‖ := by ring
    have hpathLower : (61 / 64 : ℝ) * ‖q.1‖ ≤ ‖q.1 + t • q.2‖ := by
      rw [hsmul] at hreverse
      nlinarith
    have hradius : 13 / 4 < ‖q.1‖ := hq.1
    have hbound : 3 < (61 / 64 : ℝ) * ‖q.1‖ := by
      calc
        3 < (61 / 64 : ℝ) * (13 / 4) := by norm_num
        _ < (61 / 64 : ℝ) * ‖q.1‖ :=
          mul_lt_mul_of_pos_left hradius (by norm_num)
    exact lt_of_lt_of_le hbound hpathLower
  have hfirst : HasDerivAt (fun s : ℝ => q.1 + s • q.2) q.2 t := by
    simpa [add_comm] using ((hasDerivAt_id t).smul_const q.2).const_add q.1
  have hline : HasDerivAt (fun s : ℝ => (q.1 + s • q.2, q.2))
      (q.2, 0) t := by
    exact hfirst.prodMk (by simpa using hasDerivAt_const t q.2)
  have hflat := articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_flat_of_three_lt
    (q.1 + t • q.2) q.2 houter
  have hflow := hline.congr_deriv hflat.symm
  constructor
  · change q.1 + t • q.2 ≠ 0
    exact norm_pos_iff.mp (lt_trans (by norm_num) houter)
  · simpa [articleSectionTwoAuxiliaryAmbientStraightPhaseFlow] using hflow


end SteklovLean.Realization.Finite


