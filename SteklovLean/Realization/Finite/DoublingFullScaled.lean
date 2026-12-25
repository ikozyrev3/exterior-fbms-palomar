module

public import SteklovLean.Realization.Finite.DoublingFullChart
public import SteklovLean.Realization.Finite.GraphScale

@[expose] public section

/-!
# The full bridges of a doubling have bounded geometry

At every point `X` of a full bridge, including the core, the tails, the matching annuli and the seams, there is a chart of the
doubling with the constant `64` at the scale `s X` of the bridge (`full_scaled_chart`). The constant does not depend
on the parameters.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError AnnulusGraph ScaledHolder FreeBoundary
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]
variable {c τ d : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}

/-- The graphs of a full bridge are charts of the doubling inside the seams. -/
theorem full_graph_chart (set : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1) {α' : ℝ} (h : fullGraphs A τ d)
    (k : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ)
    (eP : P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
      (fullModel h hc hc1 k B gap χ).patch (Real.sqrt τ))
    (hv : (fullModel h hc hc1 k B gap χ).valid (Real.sqrt τ)) (reg : fullHeights h hc hc1 k B gap α') (i : Fin 2)
    {y : Plane} (h₁ : (fullModel h hc hc1 k B gap χ).a*(Real.cosh 1+1) < flatRadius y)
    (h₂ : flatRadius y < 4*Real.sqrt τ) :
    let F := fun z => centrePoint A (.inl k)+fullAxesAt A hc hc1 k
      (flatGraph ((fullModel h hc hc1 k B gap χ).f (sheetSign i)) z)
    ∃ Ψ, surfaceChart (doublingSurface A τ d P) Ψ univ y ∧ Ψ y = F y ∧ ∀ᶠ z in 𝓝 y, F z = Ψ z := by
  intro F
  set T := fullModel h hc hc1 k B gap χ
  let ρ := Real.sqrt τ
  have tl := full_model_tailed h hc hc1 k B gap χ hv
  have hs := sheetSign_abs i
  obtain ⟨G,hG,e⟩ := full_height_extension hv hs reg.1 (reg.2 i).1
    (by rw [full_outer_sign]; exact (reg.2 i).2) h₁ h₂.le
  have ev : flatGraph (T.f (sheetSign i)) =ᶠ[𝓝 y] flatGraph G := by
    filter_upwards [e,flatRadius_continuous.continuousAt.eventually_lt_const h₂] with z z₁ z₂
    unfold flatGraph articlePregluingVerticalGraphPoint
    rw [z₁ z₂.le]
  obtain ⟨s,inj⟩ := flatGraph_regular hG
  have cg := (full_collar_graph hv tl hs).2.2.1 y h₁ h₂
  have ch : surfaceChart (T.patch ρ) (flatGraph G) univ y := by
    refine ⟨s.of_le (by norm_num),inj,convex_univ,by rw [interior_univ]; exact univ_nonempty,mem_univ _,?_⟩
    rw [nhdsWithin_univ,← ev.self_of_nhds,← Filter.map_congr ev]
    exact cg
  have m : F y ∈ P (.inl k) := by
    rw [eP]
    have q : T.patch ρ ∈ map (flatGraph (T.f (sheetSign i))) (𝓝 y) := by rw [cg]; exact self_mem_nhdsWithin
    have q' : flatGraph (T.f (sheetSign i)) y ∈ T.patch ρ :=
      mem_of_mem_nhds (s := flatGraph (T.f (sheetSign i)) ⁻¹' T.patch ρ) q
    exact mem_image_of_mem _ q'
  have eF : centrePoint A (.inl k)+fullAxesAt A hc hc1 k (flatGraph G y) = F y :=
    congrArg (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ev.self_of_nhds.symm
  refine ⟨fun z => centrePoint A (.inl k)+fullAxesAt A hc hc1 k (flatGraph G z),?_,eF,?_⟩
  · refine chart_enlarge (M := P (.inl k)) ?_ (fun Y hY => .inr (mem_iUnion.mpr ⟨_,hY⟩)) ?_
    · rw [eP]
      exact chart_move ch _ _
    · rw [eF]
      refine set.patch_nhds m ?_
      rw [full_centreRadius A hc hc1 k (T.f (sheetSign i)) y]
      exact h₂.ne
  · filter_upwards [ev] with z hz
    exact congrArg (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) hz

/-- **Charts of bounded geometry on a full bridge**, at the scale `s` of the bridge, with a constant which does not
depend on the parameters. The scale is at least the radius `a` of the waist. -/
theorem full_scaled_chart (set : doublingSetting A τ d P) (hc : 0 < c) (hc1 : c < 1) (hρ : 0 < Real.sqrt τ)
    {α α' S ε E : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/16) (h : fullGraphs A τ d) (k : U) (B gap : ℝ × ℝ → ℝ) (χ : ℝ → ℝ)
    (eP : P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
      (fullModel h hc hc1 k B gap χ).patch (Real.sqrt τ))
    (rings : fullRings (fullModel h hc hc1 k B gap χ) τ α S ε E) (reg : fullHeights h hc hc1 k B gap α')
    (seam : seamChartedBy A τ d P (.inl k) univ fun i y => centrePoint A (.inl k)+fullAxesAt A hc hc1 k
      (flatGraph ((fullModel h hc hc1 k B gap χ).f (sheetSign i)) y))
    {s : ExteriorAmbient → ℝ} (hs : fullBridgeScale h hc hc1 k B gap χ (P (.inl k)) s)
    {X : ExteriorAmbient} (hX : X ∈ P (.inl k)) :
    τ*A.fullWeight k ≤ s X ∧
      ∃ Φ D y, surfaceChart (doublingSurface A τ d P) Φ D y ∧ Φ y = X ∧ chartScale Φ y (s X) 64 := by
  obtain ⟨hv,small,lo₂,lo₁,err,col⟩ := rings
  set T := fullModel h hc hc1 k B gap χ
  let ρ := Real.sqrt τ
  let p := centrePoint A (.inl k)
  let L := fullAxesAt A hc hc1 k
  have sub : P (.inl k) ⊆ doublingSurface A τ d P := fun Y hY => .inr (mem_iUnion.mpr ⟨_,hY⟩)
  obtain ⟨s₁,s₂,s₃,_⟩ := hs
  obtain ⟨_,r0,r₁,r₂⟩ := s₁ X hX
  change 0 < centreRadius A (.inl k) X at r0
  change centreRadius A (.inl k) X/2 ≤ s X at r₁
  change s X ≤ 2*centreRadius A (.inl k) X at r₂
  have hX' := hX
  rw [eP] at hX'
  obtain ⟨Y,hY,eY⟩ := hX'
  change p+L Y = X at eY
  have tl := full_model_tailed h hc hc1 k B gap χ hv
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  have lo0 : 0 < T.a/ε := div_pos d1 hε
  change T.a ≤ s X ∧ _
  rcases full_patch_cases hv tl hρ hε hε1 err hY with ⟨x,hxS,hx2,rfl⟩ | ⟨e,he,y,y₁,y₂,rfl⟩
  · obtain ⟨cat,e₁,_⟩ := err.1 x hxS hx2
    rw [← T.core_eq] at cat e₁
    have sm : ContDiffAt ℝ 2 T.core x := (cat x (mem_ball_self one_pos)).1
    have h₁ := (cosh_radius_comparison c1 c2 c3 c4 c5 d1 d2 d3 x.1 (x.2 : Real.Angle)).2.1
    have h₂ : T.a*Real.cosh x.1 ≤ T.a*Real.cosh (S+1) := by
      refine mul_le_mul_of_nonneg_left ?_ d1.le
      rw [Real.cosh_le_cosh]
      exact (by linarith : |x.1| ≤ S+1).trans (le_abs_self _)
    have h₃ : 0 < T.a*Real.cosh x.1 := mul_pos d1 (Real.cosh_pos _)
    have h₄ : fullRadius T.χ T.a T.k T.b T.c (x.1,(x.2 : Real.Angle)) < ρ := by linarith
    have es : s X = T.a*Real.cosh x.1 := by
      rw [← eY]
      exact (s₃ (x.1,(x.2 : Real.Angle)) h₄.le).2
    have ch : surfaceChart (T.patch ρ) T.core univ x := by
      refine ⟨sm,injective_of_detJet sm (e₁ x (mem_ball_self one_pos)).1,convex_univ,
        by rw [interior_univ]; exact univ_nonempty,mem_univ _,?_⟩
      rw [nhdsWithin_univ]
      exact T.core_nhds hv h₄
    have hr : centreRadius A (.inl k) X ≠ 4*ρ := by
      intro e
      rw [e] at r₁
      linarith
    refine ⟨by rw [es]; exact le_mul_of_one_le_right d1.le (Real.one_le_cosh _),fun z => p+L (T.core z),univ,x,chart_enlarge (M := P (.inl k)) ?_ sub
      (by rw [show p+L (T.core x) = X from eY]; exact set.patch_nhds hX hr),eY,?_⟩
    · rw [eP]
      exact chart_move ch p L
    · rw [es]
      exact ((cat.chartScale d1 (mem_ball_self one_pos)).place p L).mono h₃ (by norm_num) h₃ (by norm_num)
        (by linarith) (by linarith)
  · obtain ⟨i,rfl⟩ := sheetSign_cases he
    have er : centreRadius A (.inl k) X = flatRadius y := by
      rw [← eY]; exact full_centreRadius A hc hc1 k (T.f (sheetSign i)) y
    rw [er] at r0 r₁ r₂
    have low : 2*(T.a/ε) ≤ flatRadius y := y₁.elim id lo₂.trans
    obtain ⟨Ψ,ch,e₀,ev⟩ : ∃ Ψ, surfaceChart (doublingSurface A τ d P) Ψ univ y ∧
        Ψ y = p+L (flatGraph (T.f (sheetSign i)) y) ∧
          ∀ᶠ z in 𝓝 y, flatRadius z ≤ 4*ρ → p+L (flatGraph (T.f (sheetSign i)) z) = Ψ z := by
      rcases y₂.lt_or_eq with lt | eq
      · obtain ⟨Ψ,ch,e₀,ev⟩ := full_graph_chart set hc hc1 h k B gap χ eP hv reg i
          (show T.a*(Real.cosh 1+1) < flatRadius y by linarith) lt
        exact ⟨Ψ,ch,e₀,ev.mono fun z hz _ => hz⟩
      · obtain ⟨_,_,_,seam⟩ := seam i
        obtain ⟨Ψ,ch,e₀,ev⟩ := seam y (mem_univ _) eq
        rw [nhdsWithin_univ] at ev
        exact ⟨Ψ,ch,e₀,ev⟩
    have sc := (col i).graphScale lo0 hρ low y₂ ch.smooth p L ev
    have lo1 : T.a ≤ T.a/ε := (le_div_iff₀ hε).mpr (mul_le_of_le_one_right d1.le (by linarith))
    refine ⟨by linarith,_,_,0,ch.rescale r0,?_,?_⟩
    · change Ψ (y+flatRadius y • (0 : Plane)) = X
      rw [smul_zero,add_zero,e₀]; exact eY
    · exact chartScale.mono sc r0 (by norm_num) (by linarith) (by norm_num) (by linarith) (by linarith)

end SteklovLean.Realization.Finite.StackOuter
