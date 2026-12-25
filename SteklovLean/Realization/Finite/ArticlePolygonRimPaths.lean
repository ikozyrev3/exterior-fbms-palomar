module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticlePolygonLoops
public import SteklovLean.Realization.Finite.ArticlePolygonSectorDistance

@[expose] public section

/-! Parametrizing each retained polygon gap by a simple path with specified corners. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
variable {b : ℕ} [NeZero b] {τ d r : ℝ}

theorem interval_image_path {x y : ℝ} (h : x < y) {X : Type} [TopologicalSpace X]
    (f : ℝ → X) (hc : ContinuousOn f (Icc x y)) (hi : InjOn f (Icc x y)) :
    ∃ p : Path (f x) (f y), Function.Injective p ∧ range p = f '' Icc x y := by
  let g (t : unitInterval) := x + (y-x)*t.val
  have hg : ∀ t, g t ∈ Icc x y := by
    intro t
    unfold g
    constructor <;> nlinarith [t.property.1,t.property.2]
  let p : Path (f x) (f y) := {
    toFun := f ∘ g
    continuous_toFun := hc.comp_continuous (by unfold g; fun_prop) hg
    source' := by simp [g]
    target' := by simp [g] }
  refine ⟨p,?_,?_⟩
  · intro s t e
    have H := hi (hg s) (hg t) e
    exact Subtype.ext (mul_left_cancel₀ (sub_pos.mpr h).ne' (add_left_cancel H))
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,hg t,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  have hy := sub_pos.mpr h
  let t : unitInterval := ⟨(z-x)/(y-x),div_nonneg (sub_nonneg.mpr hz.1) hy.le,
    (div_le_one hy).mpr (by linarith [hz.2])⟩
  exact ⟨t,congrArg f (show g t = z by simp [g,t,mul_div_cancel₀ _ hy.ne'])⟩

def rimPaths (h : collarAtlas (genusZeroNativeData b d) τ d r) (i : Fin 2)
    (R : ZMod b → Set ExteriorAmbient) :=
  ∀ j, ∃ p : Path (h.arc i j (sideAngle true)) (h.arc i (j+1) (sideAngle false)),
    Function.Injective p ∧ range p = R j

theorem genusZero_rimPaths (b : ℕ) [NeZero b] (hr : 0 < r) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ h : collarAtlas (genusZeroNativeData b d)
      (genusZeroWaist b d) d r, ∀ i, ∃ R, rimChain h i R ∧
        (∀ j, R j ⊆ gapSector b d j) ∧ rimPaths h i R := by
  filter_upwards [genusZero_orderedRim b hr,genusZero_rimMap b,genusZero_gapSector b,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d ho hm hs hd hd1 h i
  obtain ⟨hc,hi,_⟩ := hm i
  let f := rimMap (genusZeroNativeData b d) (genusZeroWaist b d) d i
  obtain ⟨s,t,small,e,H⟩ := ho h i
  have paths : rimPaths h i (fun j => f '' polygonGap s t j) := by
    intro j
    let I := Icc (t j) (polygonStep b + s (j+1))
    have hl : t j < polygonStep b + s (j+1) := by linarith [(small j).2.2.2,(small (j+1)).1]
    have sub : MapsTo (polygonRay j) I
        (parameterRim (genusZeroNativeData b d) (genusZeroWaist b d) d i) := by
      intro x hx
      rw [e]
      exact mem_iUnion.mpr ⟨j,x,hx,rfl⟩
    have cont : Continuous (polygonRay j) := by unfold polygonRay; fun_prop
    have inj : InjOn (f ∘ polygonRay j) I := by
      rintro x hx y hy he
      exact (polygonRay_unique (hi (sub hx) (sub hy) he)
        (by linarith [hx.1,hy.2,(small j).2.2.1,(small (j+1)).2.1])
        (by linarith [hx.2,hy.1,(small j).2.2.1,(small (j+1)).2.1])).2
    obtain ⟨p,hp,ep⟩ := interval_image_path hl _ (hc.comp cont.continuousOn sub) inj
    rw [image_comp] at ep
    unfold collarAtlas.arc collarAtlas.sheet
    rw [(H j).1,(H j).2]
    exact ⟨p,hp,ep⟩
  have ex := (ho h i).chain_with (P := fun R => ∀ j, R j ⊆ gapSector b d j) hc hi (hs i)
  obtain ⟨R,hR,hsub⟩ := ex
  refine ⟨R,hR,hsub,?_⟩
  have eq : R = fun j => f '' polygonGap s t j := by
    funext j
    apply Subset.antisymm
    · intro X hX
      have hx : X ∈ ⋃ k, R k := mem_iUnion.mpr ⟨j,hX⟩
      rw [← hR.1,e,image_iUnion] at hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      have hj : j = k := by
        by_contra hn
        exact disjoint_left.mp (gapSector_disjoint b hd hd1 hn)
          (hsub j hX) (hs i s t small e k hk)
      exact hj.symm ▸ hk
    intro X hX
    have hx : X ∈ ⋃ k, f '' polygonGap s t k := mem_iUnion.mpr ⟨j,hX⟩
    rw [← image_iUnion,← e] at hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hR.1 ▸ hx : X ∈ ⋃ k, R k)
    have hj : j = k := by
      by_contra hn
      exact disjoint_left.mp (gapSector_disjoint b hd hd1 hn)
        (hs i s t small e j hX) (hsub k hk)
    exact hj.symm ▸ hk
  exact eq.symm ▸ paths

end SteklovLean.Realization.Finite.BridgeScale
