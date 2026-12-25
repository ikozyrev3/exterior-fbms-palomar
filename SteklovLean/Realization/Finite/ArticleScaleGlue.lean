module

public import SteklovLean.Realization.Finite.ArticleSurfaceFunction

@[expose] public section

/-! Gluing a scale function from finitely many sheets and bridges. On a sheet the
function is `l (1 - Σ ζ) + Σ ζ r`, where the cutoffs `ζ` single out the disks around the
centres and `r` is the horizontal radius there. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

variable {I W : Type} [Finite I] [Fintype W]

/-- Sheets `S`, bridges `P`, and the local scale functions `l` of the sheets, `s` of the
bridges and `r` of the disks around the centres, which are cut off by `ζ`. -/
structure scalePieces (S : I → Set ExteriorAmbient) (P : W → Set ExteriorAmbient)
    (l : I → ExteriorAmbient → ℝ) (s r : W → ExteriorAmbient → ℝ)
    (ζ : I → W → ExteriorAmbient → ℝ) : Prop where
  sheet_closed : ∀ i, IsClosed (S i)
  bridge_closed : ∀ e, IsClosed (P e)
  sheet_disjoint : Pairwise fun i k => Disjoint (S i) (S k)
  bridge_disjoint : Pairwise fun e f => Disjoint (P e) (P f)
  sheet_scale : ∀ i, ∀ X ∈ S i, surfaceRegularAt ∞ (S i) (l i) X ∧ 0 < l i X
  bridge_scale : ∀ e, ∀ X ∈ P e, surfaceRegularAt ∞ (P e) (s e) X ∧ 0 < s e X
  cut_smooth : ∀ i e, ContDiff ℝ ∞ (ζ i e)
  cut_unit : ∀ i e X, ζ i e X ∈ Icc (0:ℝ) 1
  cut_single : ∀ i, ∀ X ∈ S i, ∀ e f, ζ i e X ≠ 0 → ζ i f X ≠ 0 → e = f
  radius : ∀ i e, ∀ X ∈ S i, X ∈ tsupport (ζ i e) → ContDiffAt ℝ ∞ (r e) X ∧ 0 < r e X
  contact : ∀ i e, ∀ X ∈ S i, X ∈ P e → ζ i e =ᶠ[𝓝 X] 1 ∧ s e =ᶠ[𝓝[P e] X] r e

/-- The scale function on one sheet. -/
def sheetScale (l : I → ExteriorAmbient → ℝ) (r : W → ExteriorAmbient → ℝ)
    (ζ : I → W → ExteriorAmbient → ℝ) (i : I) (X : ExteriorAmbient) : ℝ :=
  l i X * (1 - ∑ e, ζ i e X) + ∑ e, ζ i e X * r e X

namespace scalePieces
variable {S : I → Set ExteriorAmbient} {P : W → Set ExteriorAmbient}
  {l : I → ExteriorAmbient → ℝ} {s r : W → ExteriorAmbient → ℝ}
  {ζ : I → W → ExteriorAmbient → ℝ} (H : scalePieces S P l s r ζ)
include H

/-- In the disk of the centre `e` only the cutoff of `e` enters. -/
theorem sheet_eq {i : I} {X : ExteriorAmbient} (hX : X ∈ S i) {e : W} (he : ζ i e X ≠ 0) :
    sheetScale l r ζ i X = l i X * (1 - ζ i e X) + ζ i e X * r e X := by
  have h0 (f : W) (hf : f ≠ e) : ζ i f X = 0 := by
    by_contra h
    exact hf (H.cut_single i X hX f e h he)
  unfold sheetScale
  rw [Fintype.sum_eq_single e h0,Fintype.sum_eq_single e fun f hf => by rw [h0 f hf,zero_mul]]

omit H in
/-- Away from all disks the scale function is the one of the sheet. -/
theorem sheet_away {i : I} {X : ExteriorAmbient} (h : ∀ e, ζ i e X = 0) :
    sheetScale l r ζ i X = l i X := by
  simp [sheetScale,h]

/-- The scale function of a sheet lies between its two local scales. -/
theorem sheet_between {i : I} {X : ExteriorAmbient} (hX : X ∈ S i) {m M : ℝ}
    (h1 : l i X ∈ Icc m M) (h2 : ∀ e, ζ i e X ≠ 0 → r e X ∈ Icc m M) :
    sheetScale l r ζ i X ∈ Icc m M := by
  by_cases h : ∀ e, ζ i e X = 0
  · rwa [sheet_away h]
  · push Not at h
    obtain ⟨e,he⟩ := h
    rw [H.sheet_eq hX he]
    obtain ⟨a,b⟩ := H.cut_unit i e X
    obtain ⟨c,d⟩ := h2 e he
    constructor <;> nlinarith [h1.1,h1.2]

theorem sheet_pos {i : I} {X : ExteriorAmbient} (hX : X ∈ S i) : 0 < sheetScale l r ζ i X := by
  by_cases h : ∀ e, ζ i e X = 0
  · rw [sheet_away h]
    exact (H.sheet_scale i X hX).2
  · push Not at h
    obtain ⟨e,he⟩ := h
    rw [H.sheet_eq hX he]
    obtain ⟨a,b⟩ := H.cut_unit i e X
    have a' : 0 < ζ i e X := lt_of_le_of_ne a he.symm
    have h1 := (H.sheet_scale i X hX).2
    have h2 := (H.radius i e X hX (subset_tsupport _ he)).2
    exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le (sub_nonneg.mpr b)) (mul_pos a' h2)

theorem sheet_regular {i : I} {X : ExteriorAmbient} (hX : X ∈ S i) :
    surfaceRegularAt ∞ (S i) (sheetScale l r ζ i) X := by
  have h1 : ContDiffAt ℝ ∞ (fun Y => 1 - ∑ e, ζ i e Y) X :=
    contDiffAt_const.sub (ContDiffAt.sum fun e _ => (H.cut_smooth i e).contDiffAt)
  have h2 : ContDiffAt ℝ ∞ (fun Y => ∑ e, ζ i e Y * r e Y) X := by
    refine ContDiffAt.sum fun e _ => ?_
    by_cases h : X ∈ tsupport (ζ i e)
    · exact (H.cut_smooth i e).contDiffAt.mul (H.radius i e X hX h).1
    · have h3 : (fun Y => ζ i e Y * r e Y) =ᶠ[𝓝 X] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with Y hY
        rw [hY]
        exact zero_mul _
      exact contDiffAt_const.congr_of_eventuallyEq h3
  exact ((H.sheet_scale i X hX).1.mul (.of_ambient h1)).add (.of_ambient h2)

/-- Near a contact point the sheet function is the horizontal radius. -/
theorem sheet_contact {i : I} {e : W} {X : ExteriorAmbient} (hX : X ∈ S i) (he : X ∈ P e) :
    sheetScale l r ζ i =ᶠ[𝓝[S i] X] r e := by
  filter_upwards [(H.contact i e X hX he).1.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with Y h1 hY
  have h2 : ζ i e Y = 1 := h1
  rw [H.sheet_eq hY (by rw [h2]; exact one_ne_zero),h2]
  ring

/-- The glued scale function: regular and positive on the surface, equal to the local
functions on the bridges and on the sheets. -/
theorem glue : ∃ R : ExteriorAmbient → ℝ,
    (∀ X ∈ (⋃ i, S i) ∪ ⋃ e, P e,
      surfaceRegularAt ∞ ((⋃ i, S i) ∪ ⋃ e, P e) R X ∧ 0 < R X) ∧
    (∀ e, ∀ X ∈ P e, R X = s e X) ∧ ∀ i, ∀ X ∈ S i, R X = sheetScale l r ζ i X := by
  classical
  let R : ExteriorAmbient → ℝ := fun X =>
    if h : ∃ e, X ∈ P e then s h.choose X
    else if h : ∃ i, X ∈ S i then sheetScale l r ζ h.choose X else 1
  have hP (e) (X) (hX : X ∈ P e) : R X = s e X := by
    have h : ∃ e, X ∈ P e := ⟨e,hX⟩
    have e1 : h.choose = e := by
      by_contra hne
      exact disjoint_left.mp (H.bridge_disjoint hne) h.choose_spec hX
    change dite _ _ _ = _
    rw [dite_eq_left h,e1]
  have hS (i) (X) (hX : X ∈ S i) : R X = sheetScale l r ζ i X := by
    by_cases h : ∃ e, X ∈ P e
    · obtain ⟨e,he⟩ := h
      rw [hP e X he,(H.contact i e X hX he).2.self_of_nhdsWithin he,
        (H.sheet_contact hX he).self_of_nhdsWithin hX]
    · have h' : ∃ i, X ∈ S i := ⟨i,hX⟩
      have e1 : h'.choose = i := by
        by_contra hne
        exact disjoint_left.mp (H.sheet_disjoint hne) h'.choose_spec hX
      change dite _ _ _ = _
      rw [dite_eq_right h,dite_eq_left h',e1]
  have away {K : Set ExteriorAmbient} (hK : IsClosed K) {X : ExteriorAmbient} (h : X ∉ K)
      (G : ExteriorAmbient → ℝ) : R =ᶠ[𝓝[K] X] G := by
    have e : 𝓝[K] X = ⊥ := by
      rwa [← notMem_closure_iff_nhdsWithin_eq_bot,hK.closure_eq]
    rw [e]
    exact Filter.eventually_bot
  have eS (i) (X) : R =ᶠ[𝓝[S i] X] sheetScale l r ζ i := by
    filter_upwards [self_mem_nhdsWithin] with Y hY using hS i Y hY
  have eP (e) (X) : R =ᶠ[𝓝[P e] X] s e := by
    filter_upwards [self_mem_nhdsWithin] with Y hY using hP e Y hY
  have pieces {X : ExteriorAmbient} {G : ExteriorAmbient → ℝ} (hG : ContDiffAt ℝ ∞ G X)
      (h1 : ∀ i, X ∈ S i → R =ᶠ[𝓝[S i] X] G) (h2 : ∀ e, X ∈ P e → R =ᶠ[𝓝[P e] X] G) :
      surfaceRegularAt ∞ ((⋃ i, S i) ∪ ⋃ e, P e) R X := by
    refine ⟨G,hG,?_⟩
    change ∀ᶠ Y in 𝓝[_] X, R Y = G Y
    rw [nhdsWithin_union,eventually_sup,nhdsWithin_iUnion,nhdsWithin_iUnion,eventually_iSup,
      eventually_iSup]
    refine ⟨fun i => ?_,fun e => ?_⟩
    · by_cases h : X ∈ S i
      · exact h1 i h
      · exact away (H.sheet_closed i) h G
    · by_cases h : X ∈ P e
      · exact h2 e h
      · exact away (H.bridge_closed e) h G
  refine ⟨R,?_,hP,hS⟩
  intro X hX
  by_cases hb : ∃ e, X ∈ P e
  · obtain ⟨e,he⟩ := hb
    obtain ⟨h1,h2⟩ := H.bridge_scale e X he
    refine ⟨?_,by rw [hP e X he]; exact h2⟩
    have uni (f) (hf : X ∈ P f) : f = e := by
      by_contra hne
      exact disjoint_left.mp (H.bridge_disjoint hne) hf he
    obtain ⟨G,hG,eG⟩ := h1
    by_cases hs : ∃ i, X ∈ S i
    · obtain ⟨i,hi⟩ := hs
      have c := H.contact i e X hi he
      refine pieces (H.radius i e X hi (subset_tsupport _ ?_)).1 (fun k hk => ?_) fun f hf => ?_
      · change ζ i e X ≠ 0
        rw [c.1.self_of_nhds]
        exact one_ne_zero
      · exact (eS k X).trans (H.sheet_contact hk he)
      · rw [uni f hf]
        exact (eP e X).trans c.2
    · refine pieces hG (fun k hk => absurd ⟨k,hk⟩ hs) fun f hf => ?_
      rw [uni f hf]
      exact (eP e X).trans eG
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (hX.resolve_right fun h => hb (mem_iUnion.mp h))
    refine ⟨?_,by rw [hS i X hi]; exact H.sheet_pos hi⟩
    obtain ⟨G,hG,eG⟩ := H.sheet_regular hi
    refine pieces hG (fun k hk => ?_) fun e he => absurd ⟨e,he⟩ hb
    have e1 : k = i := by
      by_contra hne
      exact disjoint_left.mp (H.sheet_disjoint hne) hk hi
    rw [e1]
    exact (eS i X).trans eG

end scalePieces
end SteklovLean.Realization.Finite.BridgeScale
