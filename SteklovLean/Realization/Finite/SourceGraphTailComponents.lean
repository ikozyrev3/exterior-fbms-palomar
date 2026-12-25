module

public import SteklovLean.CompactComplementEnds
public import SteklovLean.ExteriorPunctureChart
public import SteklovLean.Realization.Finite.SourceRegularGraphEnds
public import SteklovLean.RegularGraphEndTailTopology

@[expose] public section

/-! Actual connected components selected by regular source graph tails.
Only the literal weak source presentation is used; stronger inherited
regular-end derivative assumptions are not imported as hypotheses. -/
noncomputable section
open Set Topology
namespace SteklovLean.Realization.Finite
open RegularEndSmoothParametrization RegularGraphEndTailTopology
open ExteriorPunctureChart CompactComplementEnds

/-- Exact norm-preserving carrier comparison; the inherited positive
exterior includes the additional norm>1 condition, discharged explicitly. -/
def complexExteriorBaseHomeomorph (R : ℝ) (hR : 1 ≤ R) :
    {z : ℂ // R < ‖z‖} ≃ₜ positiveExteriorBase R where
  toFun z := ⟨baseComplex.symm z.1, by
    change R < ‖baseComplex.symm z.1‖ ∧ 1 < ‖baseComplex.symm z.1‖
    simpa only [baseComplex.symm.norm_map] using And.intro z.2 (hR.trans_lt z.2)⟩
  invFun x := ⟨baseComplex x.1, by simpa only [baseComplex.norm_map] using x.2.1⟩
  left_inv := by intro z; apply Subtype.ext; exact baseComplex.apply_symm_apply _
  right_inv := by intro x; apply Subtype.ext; exact baseComplex.symm_apply_apply _
  continuous_toFun := (baseComplex.symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (baseComplex.continuous.comp continuous_subtype_val).subtype_mk _

theorem complexExterior_connectedSpace (R : ℝ) (hR : 1 ≤ R) :
    ConnectedSpace {z : ℂ // R < ‖z‖} := by
  letI : ConnectedSpace (positiveExteriorBase R) := positiveExteriorBase_connectedSpace (by linarith)
  exact (complexExteriorBaseHomeomorph R hR).symm.surjective.connectedSpace
    (complexExteriorBaseHomeomorph R hR).symm.continuous

variable {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}

/-- The ACTUAL far source tail is connected, by its original chart. -/
theorem RegularGraphEndPresentation.tail_connected (G : RegularGraphEndPresentation X)
    {S : ℝ} (hRS : G.radius ≤ S) (hS : 1 ≤ S) : IsConnected (G.tail S) := by
  letI : ConnectedSpace {z : ℂ // S < ‖z‖} := complexExterior_connectedSpace S hS
  let inc : {z : ℂ // S < ‖z‖} → {z : ℂ // G.radius < ‖z‖} :=
    fun z ↦ ⟨z.1, hRS.trans_lt z.2⟩
  have hi : Continuous inc := continuous_subtype_val.subtype_mk _
  let f : {z : ℂ // S < ‖z‖} → M := fun z ↦ (G.parameter (inc z) : M)
  have hf : Continuous f := continuous_subtype_val.comp (G.parameter.continuous.comp hi)
  have he : Set.range f = G.tail S := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨inc z, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z.1,hz⟩, rfl⟩
  rw [← he]
  exact isConnected_range hf

/-- A preconnected ORIGINAL source subset avoiding K has one actual
component label in the existing complement topology. -/
theorem compactComplement_component_eq {A K : Set M} (hA : IsPreconnected A)
    (hd : Disjoint A K) {p q : M} (hp : p ∈ A) (hq : q ∈ A) :
    ConnectedComponents.mk (⟨p, fun hk ↦ Set.disjoint_left.mp hd hp hk⟩ : (Kᶜ : Set M)) =
      ConnectedComponents.mk (⟨q, fun hk ↦ Set.disjoint_left.mp hd hq hk⟩ : (Kᶜ : Set M)) := by
  let B : Set (Kᶜ : Set M) := Subtype.val ⁻¹' A
  have he : Subtype.val '' B = A := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx
      exact ⟨⟨x, fun hk ↦ Set.disjoint_left.mp hd hx hk⟩, hx, rfl⟩
  have hB : IsPreconnected B := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [he]
    exact hA
  exact ConnectedComponents.coe_eq_coe'.mpr (hB.subset_connectedComponent hq hp)

/-- Far original tails avoid every compact and are connected/nonempty,
with one shared radius threshold chosen independently of later points. -/
theorem RegularGraphEndPresentation.exists_connected_tail_avoiding
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (K : Compacta M) :
    ∃ S : ℝ, G.radius ≤ S ∧ 1 ≤ S ∧ IsConnected (G.tail S) ∧ Disjoint (G.tail S) K.1 := by
  obtain ⟨S, hRS, hd⟩ := G.tail_avoids_compact hX K.2
  let T := max S 1
  have hRT : G.radius ≤ T := hRS.trans (le_max_left S 1)
  have h1T : 1 ≤ T := le_max_right S 1
  exact ⟨T, hRT, h1T, G.tail_connected hRT h1T,
    hd.symm.mono_left (G.tail_mono (le_max_left S 1))⟩

/-- A chosen far radius; all defining geometric properties are proved above. -/
def RegularGraphEndPresentation.compactTailRadius
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (K : Compacta M) : ℝ :=
  (G.exists_connected_tail_avoiding hX K).choose

theorem RegularGraphEndPresentation.compactTailRadius_spec
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (K : Compacta M) :
    G.radius ≤ G.compactTailRadius hX K ∧ 1 ≤ G.compactTailRadius hX K ∧
    IsConnected (G.tail (G.compactTailRadius hX K)) ∧
    Disjoint (G.tail (G.compactTailRadius hX K)) K.1 :=
  (G.exists_connected_tail_avoiding hX K).choose_spec

/-- A genuine point of the chosen original tail. -/
def RegularGraphEndPresentation.compactTailPoint
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (K : Compacta M) : M :=
  (G.compactTailRadius_spec hX K).2.2.1.nonempty.choose

theorem RegularGraphEndPresentation.compactTailPoint_mem
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (K : Compacta M) :
    G.compactTailPoint hX K ∈ G.tail (G.compactTailRadius hX K) :=
  (G.compactTailRadius_spec hX K).2.2.1.nonempty.choose_spec

/-- Component of an actual tail point in the actual source complement. -/
def RegularGraphEndPresentation.compactTailComponent
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (K : Compacta M) :
    ConnectedComponents (K.1ᶜ : Set M) :=
  ConnectedComponents.mk ⟨G.compactTailPoint hX K, fun hk ↦
    Set.disjoint_left.mp (G.compactTailRadius_spec hX K).2.2.2
      (G.compactTailPoint_mem hX K) hk⟩

/-- Every connected far tail avoiding K chooses the SAME component.
The common point is taken farther out in the two original nested tails. -/
theorem RegularGraphEndPresentation.component_eq_compactTailComponent
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (K : Compacta M)
    {S : ℝ} (hRS : G.radius ≤ S) (hS : 1 ≤ S) (hd : Disjoint (G.tail S) K.1)
    {p : M} (hp : p ∈ G.tail S) :
    ConnectedComponents.mk (⟨p, fun hk ↦ Set.disjoint_left.mp hd hp hk⟩ : (K.1ᶜ : Set M)) =
      G.compactTailComponent hX K := by
  let T := G.compactTailRadius hX K
  have ht := G.compactTailRadius_spec hX K
  obtain ⟨w, hw⟩ := (G.tail_connected (hRS.trans (le_max_left S T))
    (hS.trans (le_max_left S T))).nonempty
  have hwS : w ∈ G.tail S := G.tail_mono (le_max_left S T) hw
  have hwT : w ∈ G.tail T := G.tail_mono (le_max_right S T) hw
  exact (compactComplement_component_eq (G.tail_connected hRS hS).isPreconnected hd hp hwS).trans
    (compactComplement_component_eq ht.2.2.1.isPreconnected ht.2.2.2 hwT
      (G.compactTailPoint_mem hX K))

/-- The canonical OUTER source end of the weak regular graph presentation.
Coherence is proved, rather than included in presentation data. -/
def RegularGraphEndPresentation.sourceEnd
    (G : RegularGraphEndPresentation X) (hX : Continuous X) : SourceEnd M where
  component := G.compactTailComponent hX
  coherent := by
    intro K L hKL
    have ht := G.compactTailRadius_spec hX L
    have hd : Disjoint (G.tail (G.compactTailRadius hX L)) K.1 :=
      ht.2.2.2.mono_right hKL
    exact G.component_eq_compactTailComponent hX K ht.1 ht.2.1 hd
      (G.compactTailPoint_mem hX L)

/-- The canonical end contains a genuine far original tail outside every compact. -/
theorem RegularGraphEndPresentation.tail_subset_sourceEnd_neighborhood
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (K : Compacta M) :
    G.tail (G.compactTailRadius hX K) ⊆ neighborhood (G.sourceEnd hX) K := by
  intro p hp
  have ht := G.compactTailRadius_spec hX K
  exact ⟨⟨p, fun hk ↦ Set.disjoint_left.mp ht.2.2.2 hp hk⟩,
    G.component_eq_compactTailComponent hX K ht.1 ht.2.1 ht.2.2.2 hp, rfl⟩


end SteklovLean.Realization.Finite


