module

public import SteklovLean.Realization.Assembly.GraphTail
public import SteklovLean.Realization.Assembly.MarkedCap
public import SteklovLean.Realization.Assembly.SurfaceWitness
public import SteklovLean.Realization.Finite.NativeEndPlaneLimits

@[expose] public section

/-! # The ends of the model statement

The graphs outside a compact set are regular ends in the sense of the model statement: they are disjoint, exhaust the surface outside a
compact set, have the same limiting plane, and converge to the punctures of the compactification. -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Topology Filter Metric Function Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay SteklovLean.CompactComplementEnds

local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem planeIso_symm (x : E2) : planeIso.symm x = ⟨x 0,x 1⟩ := by
  refine planeIso.injective ?_
  rw [planeIso.apply_symm_apply]
  have e := Complex.orthonormalBasisOneI_repr_apply ⟨x 0,x 1⟩
  ext k
  refine Eq.trans ?_ (congrFun e k).symm
  fin_cases k <;> rfl

variable {S : Set E3} {ℓ : ℕ} {F : Fin ℓ → ℂ → ℝ} {μ ζ : Fin ℓ → ℝ} {A R₀ R : ℝ}

/-- The part of the surface on the graph. -/
def tailSet (S : Set E3) (F : ℂ → ℝ) (R : ℝ) : Set ↥S := {X | X.val ∈ graphTail F R}

theorem splitTails.open_tail (h : splitTails S F R) (i : Fin ℓ) : IsOpen (tailSet S (F i) R) := by
  refine isOpen_iff_mem_nhds.mpr fun X hX => ?_
  have := h.nhds (i := i) (X := X.val) hX
  rw [← map_nhds_subtype_val] at this
  exact this

theorem lift_continuousAt {F : ℂ → ℝ} {Z : ℂ} (h : ContinuousAt F Z) : ContinuousAt (fun Z => lift Z (F Z)) Z := by
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun k => ?_)
  fin_cases k
  · exact Complex.continuous_re.continuousAt
  · exact Complex.continuous_im.continuousAt
  · exact h

/-- The horizontal coordinate as a parameter. -/
def splitTails.parameter (h : splitTails S F R) (i : Fin ℓ) : {Z : ℂ // R < ‖Z‖} ≃ₜ tailSet S (F i) R where
  toFun Z :=
    have k : lift Z.1 (F i Z.1) ∈ graphTail (F i) R := ⟨by rw [hor_lift]; exact Z.2,by rw [hor_lift]; exact lift_two _ _⟩
    ⟨⟨_,h.sub i k⟩,k⟩
  invFun X := ⟨hor X.1.1,X.2.1⟩
  left_inv Z := Subtype.ext (hor_lift _ _)
  right_inv X := Subtype.ext (Subtype.ext (by
    change lift (hor X.1.1) (F i (hor X.1.1)) = X.1.1
    rw [← X.2.2,lift_hor]))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun Z => ?_) _) _
    exact ContinuousAt.comp (f := Subtype.val) (g := fun Z => lift Z (F i Z)) (lift_continuousAt (h.smooth i _ Z.2).continuousAt)
      continuous_subtype_val.continuousAt
  continuous_invFun := (hor_continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

/-- The end as a graph in the sense of the compactification theory. -/
def splitTails.presentation (h : splitTails S F R) (g : graphTails S F μ ζ A R₀) (hR : R₀ ≤ R) (P : (X : ↥S) → SmoothPatch S X)
    (i : Fin ℓ) : RegularGraphEndPresentation (Subtype.val : ↥S → E3) where
  radius := R
  radius_pos := one_pos.trans_le h.one
  height := F i
  height_smooth _ hZ := (h.smooth_height P i hZ).contDiffWithinAt
  frame := AffineIsometryEquiv.refl ℝ E3
  source := tailSet S (F i) R
  source_open := h.open_tail i
  parameter := h.parameter i
  graph_eq _ := rfl
  growth := μ i
  offset := ζ i
  expansion := ⟨A,R,g.constant,h.one,fun Z hZ => (g.height i Z (hR.trans hZ)).1⟩

variable (P : (X : ↥S) → SmoothPatch S X)

/-- The end as a graph in the sense of the model statement. -/
def splitTails.modelEnd (h : splitTails S F R) (g : graphTails S F μ ζ A R₀) (hR : R₀ ≤ R) (i : Fin ℓ) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    RealizationChallenge.ArticleRegularGraphEnd (surfaceImmersion P) :=
  letI := surfaceCharts P
  haveI := surface_isManifold P
  { R := R
    hR := one_pos.trans_le h.one
    f := F i ∘ planeIso.symm
    smooth := fun x hx => by
      have : R < ‖planeIso.symm x‖ := by rw [planeIso.symm.norm_map]; exact hx
      exact ((h.smooth_height P i this).comp x planeIso.symm.contDiff.contDiffAt).contDiffWithinAt
    growth := μ i
    verticalConstant := ζ i
    remainderConstant := A
    remainderConstant_nonneg := g.constant
    value_asymptotic := fun x hx => by
      have := (g.height i (planeIso.symm x) (by rw [planeIso.symm.norm_map]; exact hR.trans hx)).1
      rwa [planeIso.symm.norm_map] at this
    endSet := tailSet S (F i) R
    endSet_open := h.open_tail i
    chart := (planeIso.symm.toHomeomorph.subtype fun x => by
      change _ ↔ R < ‖planeIso.symm x‖
      rw [planeIso.symm.norm_map]).trans (h.parameter i)
    frame := AffineIsometryEquiv.refl ℝ _
    immersion_chart := fun x => by
      change lift (planeIso.symm x.1) (F i (planeIso.symm x.1)) = RealizationChallenge.graphPoint (F i ∘ planeIso.symm) x.1
      unfold lift RealizationChallenge.graphPoint
      rw [Function.comp_apply,planeIso_symm] }

/-- **The ends of the model statement.** -/
theorem model_ends (g : graphTails S F μ ζ A R₀) (cl : IsClosed S) (inj : Injective μ) (ne : ∀ i, μ i ≠ 0) {N : Type} [TopologicalSpace N]
    {q : Fin ℓ → N} {c : ↥S → N} {e : SourceEnd ↥S ≃ Fin ℓ} (lim : ∀ a, Tendsto c (nativeSourceEndFilter a) (𝓝 (q (e a)))) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    ∃ (E : Fin ℓ → RealizationChallenge.ArticleRegularGraphEnd (surfaceImmersion P)) (σ : Fin ℓ ≃ Fin ℓ),
      (∀ i, RealizationChallenge.IsCatenoidalArticleEnd (E i)) ∧ RealizationChallenge.HasParallelLimitingPlanes E ∧
      (∀ ⦃i j⦄, i ≠ j → Disjoint (E i).endSet (E j).endSet) ∧
      (∃ core : Set ↥S, IsCompact core ∧ ∀ p, p ∉ core ↔ ∃ i, p ∈ (E i).endSet) ∧
      ∀ i (U : Set N), IsOpen U → q (σ i) ∈ U → ∃ T : ℝ, ∀ x, (hT : (E i).R ≤ T) → (hx : T < ‖x‖) →
        c ((E i).chart ⟨x,lt_of_le_of_lt hT hx⟩) ∈ U := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  obtain ⟨R,hR,h⟩ := g.separate cl inj
  let G := h.presentation g hR P
  have ct : Continuous (Subtype.val : ↥S → E3) := continuous_subtype_val
  have dis {i j : Fin ℓ} (n : i ≠ j) : Disjoint (tailSet S (F i) R) (tailSet S (F j) R) :=
    disjoint_left.mpr fun X a b => h.ne i j _ n a.1 (a.2.symm.trans b.2)
  let a (i : Fin ℓ) : SourceEnd ↥S := (G i).sourceEnd ct
  have ia : Injective a := by
    intro i j eq
    by_contra n
    have m₁ := (G i).source_mem_nativeSourceEndFilter ct
    have m₂ := (G j).source_mem_nativeSourceEndFilter ct
    change tailSet S (F i) R ∈ nativeSourceEndFilter (a i) at m₁
    change tailSet S (F j) R ∈ nativeSourceEndFilter (a j) at m₂
    rw [eq] at m₁
    haveI := nativeSourceEndFilter_neBot (a j)
    obtain ⟨X,hX⟩ := Filter.nonempty_of_mem (inter_mem m₁ m₂)
    exact disjoint_left.mp (dis n) hX.1 hX.2
  let σ : Fin ℓ ≃ Fin ℓ := Equiv.ofBijective (fun i => e (a i)) (Finite.injective_iff_bijective.mp (e.injective.comp ia))
  refine ⟨h.modelEnd P g hR,σ,ne,⟨fun i ε hε => ?_,WithLp.toLp 2 ![0,0,1],?_,fun i => ⟨1,one_ne_zero,?_⟩⟩,fun i j n => dis n,
    ⟨Subtype.val ⁻¹' (S ∩ {X | ‖hor X‖ ≤ R}),?_,fun X => ?_⟩,fun i U hU hq => ?_⟩
  · refine ⟨max (max R₀ 1) (A/ε+1),fun x hx => ?_⟩
    have n₁ : R₀ ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
    have n₂ : 0 < ‖x‖ := one_pos.trans_le ((le_max_right _ _).trans ((le_max_left _ _).trans hx))
    have n₃ : A/ε < ‖x‖ := by linarith [(le_max_right (max R₀ 1) (A/ε+1)).trans hx]
    have b := (g.height i (planeIso.symm x) (by rw [planeIso.symm.norm_map]; exact n₁)).2.2
    rw [planeIso.symm.norm_map] at b
    change ‖fderiv ℝ (F i ∘ planeIso.symm) x‖ < ε
    let J : E2 →L[ℝ] ℂ := planeIso.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have eq : fderiv ℝ (F i ∘ planeIso.symm) x = (fderiv ℝ (F i) (planeIso.symm x)).comp J :=
      planeIso.symm.toContinuousLinearEquiv.comp_right_fderiv (f := F i) (x := x)
    rw [eq]
    refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_).trans_lt ((div_lt_iff₀ n₂).mpr ((div_lt_iff₀' hε).mp n₃))
    have one : ‖J‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact (planeIso.symm.norm_map v).le
    exact (mul_le_of_le_one_right (norm_nonneg _) one).trans b
  · intro z
    have := congrArg (fun X : E3 => X 2) z
    simp at this
  · rw [one_smul]
    rfl
  · exact (cl.isClosedEmbedding_subtypeVal).isCompact_preimage h.core
  · constructor
    · intro n
      have : R < ‖hor X.val‖ := not_le.mp fun k => n ⟨X.2,k⟩
      obtain ⟨i,hi⟩ := h.cover X.val X.2 this
      exact ⟨i,hi⟩
    · rintro ⟨i,hi⟩ ⟨-,k⟩
      exact absurd hi.1 (not_lt.mpr k)
  · obtain ⟨K,hK⟩ : ∃ K : Compacta ↥S, neighborhood (a i) K ⊆ c ⁻¹' U := lim (a i) (hU.mem_nhds hq)
    obtain ⟨T,-,sub⟩ := (G i).represents_canonical_sourceEnd ct K
    refine ⟨T,fun x hT hx => hK (sub ⟨⟨planeIso.symm x,?_⟩,?_,rfl⟩)⟩
    · change R < _
      rw [planeIso.symm.norm_map]
      exact lt_of_le_of_lt hT hx
    · change T < ‖planeIso.symm x‖
      rw [planeIso.symm.norm_map]
      exact hx


end SteklovLean.Realization.Assembly
