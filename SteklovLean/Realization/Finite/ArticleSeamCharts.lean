module

public import SteklovLean.Realization.Finite.ArticleSeamDescent
public import SteklovLean.Realization.Finite.ArticleSourceAttachment

@[expose] public section

/-! Charts through the two ends of a family of attached rectangles. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale

def seamStart (t : seamHalf) : Icc (0:ℝ) 1 :=
  ⟨t.val,t.property.1,t.property.2.le⟩

theorem seamStart_open : IsOpenEmbedding seamStart := by
  apply IsOpenEmbedding.inclusion (show Ico (0:ℝ) 1 ⊆ Icc 0 1 from Ico_subset_Icc_self)
  have e : (Subtype.val : Icc (0:ℝ) 1 → ℝ) ⁻¹' Ico 0 1 =
      {t : Icc (0:ℝ) 1 | t.val < 1} := by
    ext t
    exact ⟨fun h => h.2,fun h => ⟨t.property.1,h⟩⟩
  rw [e]
  exact isOpen_lt continuous_subtype_val continuous_const

def seamEnd (t : seamHalf) : Icc (0:ℝ) 1 := unitInterval.symm (seamStart t)

theorem seamEnd_open : IsOpenEmbedding seamEnd :=
  unitInterval.symmHomeomorph.isOpenEmbedding.comp seamStart_open

variable {D A : Type} [TopologicalSpace D] [TopologicalSpace A] (l r : A → D)

omit [TopologicalSpace D] [TopologicalSpace A] in
theorem seam_avoid {f : seamHalf × A → D} {k : seamHalf → Icc (0:ℝ) 1}
    {x : D} {t : Icc (0:ℝ) 1} (a : A) (hx : x ∉ range f) (ht : t ∉ range k) :
    let F := Sum.map f (Prod.map k (@id A))
    Sum.inl x ∉ range F ∧ Sum.inr (t,a) ∉ range F := by
  constructor
  · rintro (⟨y,e⟩)
    cases y with
    | inl z => exact hx ⟨z,Sum.inl.inj e⟩
    | inr z => contradiction
  rintro ⟨y,e⟩
  cases y with
  | inl z => contradiction
  | inr z => exact ht ⟨z.1,congrArg Prod.fst (Sum.inr.inj e)⟩

theorem sourceSeam.left_chart {f : seamHalf × A → D} (hf : IsOpenEmbedding f)
    (hl : ∀ a, f (seamOrigin,a) = l a) (hr : ∀ a, r a ∉ range f) :
    ∃ e : seamInterval × A → Quot (sourceSeam l r), IsOpenEmbedding e ∧
      (∀ t a, e (seamNegative t,a) = Quot.mk _ (.inl (f (t,a)))) ∧
      (∀ t a, e (seamPositive t,a) = Quot.mk _ (.inr (seamStart t,a))) := by
  apply seam_strip (sourceSeam l r) hf (seamStart_open.prodMap IsOpenEmbedding.id)
  · intro a
    rw [hl]
    exact .left a
  intro x y h
  cases h with
  | left a => exact .inr ⟨a,congrArg Sum.inl (hl a).symm,rfl⟩
  | right a =>
    refine .inl (seam_avoid a (hr a) ?_)
    rintro ⟨t,ht⟩
    exact t.property.2.ne (congrArg Subtype.val ht)

theorem sourceSeam.right_chart {f : seamHalf × A → D} (hf : IsOpenEmbedding f)
    (hr : ∀ a, f (seamOrigin,a) = r a) (hl : ∀ a, l a ∉ range f) :
    ∃ e : seamInterval × A → Quot (sourceSeam l r), IsOpenEmbedding e ∧
      (∀ t a, e (seamNegative t,a) = Quot.mk _ (.inl (f (t,a)))) ∧
      (∀ t a, e (seamPositive t,a) = Quot.mk _ (.inr (seamEnd t,a))) := by
  have h1 : seamEnd seamOrigin = ⟨1,by simp⟩ := Subtype.ext (sub_zero _)
  apply seam_strip (sourceSeam l r) hf (seamEnd_open.prodMap IsOpenEmbedding.id)
  · intro a
    rw [hr]
    change sourceSeam l r _ (.inr (seamEnd seamOrigin,a))
    rw [h1]
    exact .right a
  intro x y h
  cases h with
  | right a =>
    refine .inr ⟨a,congrArg Sum.inl (hr a).symm,?_⟩
    exact congrArg (fun t => Sum.inr (t,a)) h1.symm
  | left a =>
    refine .inl (seam_avoid a (hl a) ?_)
    rintro ⟨t,ht⟩
    have h : 1 - t.val = 0 := congrArg Subtype.val ht
    linarith [t.property.2]

omit [TopologicalSpace D] in
theorem sourceSeam.rim_strip {P : D → Prop} {Q : A → Prop}
    (hl : ∀ a, P (l a) ↔ Q a) (hr : ∀ a, P (r a) ↔ Q a)
    {f : seamHalf × A → D} (hf : ∀ t a, P (f (t,a)) ↔ Q a)
    {k : seamHalf → Icc (0:ℝ) 1} {e : seamInterval × A → Quot (sourceSeam l r)}
    (hn : ∀ t a, e (seamNegative t,a) = Quot.mk _ (.inl (f (t,a))))
    (hp : ∀ t a, e (seamPositive t,a) = Quot.mk _ (.inr (k t,a))) :
    e ⁻¹' (Quot.mk _ '' {x | Sum.elim P (fun p => Q p.2) x}) =
      {p | Q p.2} := by
  let R := sourceSeam l r
  let L := Sum.elim P (fun p : Icc (0:ℝ) 1 × A => Q p.2)
  have glue : ∀ x y, R x y → L x = L y := by
    intro x y h
    cases h with
    | left a => exact propext (hl a)
    | right a => exact propext (hr a)
  have H (x) : Quot.mk R x ∈ Quot.mk R '' {z | L z} ↔ L x := by
    constructor
    · rintro ⟨y,hy,h⟩
      exact Eq.mp (congrArg (Quot.lift L glue) h) hy
    exact fun hx => ⟨x,hx,rfl⟩
  ext p
  change e p ∈ Quot.mk R '' {z | L z} ↔ Q p.2
  obtain ⟨⟨t,a⟩|⟨t,a⟩,rfl⟩ := (seam_halves A).surjective p
  · exact (hn t a ▸ (H (.inl (f (t,a)))).trans (hf t a) :
      e (seamNegative t,a) ∈ Quot.mk R '' {z | L z} ↔ Q a)
  exact (hp t a ▸ H (.inr (k t,a)) :
    e (seamPositive t,a) ∈ Quot.mk R '' {z | L z} ↔ Q a)

end SteklovLean.Realization.Finite.BridgeScale
