module

public import SteklovLean.Realization.Flux.GlobalHeight

@[expose] public section

/-!
# The charts of the constructed caps

`full_core_charts`, `half_core_charts`: the parameter maps of the cores of the constructed bridges are charts of the surface, of
bounded geometry at the scale of the surface (`coreCharted`). `full_tails`, `half_tails`: the same for the tails (`sideCharted`).
Together these are the chart hypotheses of `full_cap_force` and `half_cap_force`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

theorem normalPhases_univ (M : Set E3) : normalPhases M univ := fun _ _ _ _ _ => mem_univ _

theorem chartScale.injective {Φ : Plane → E3} {y : Plane} {R C : ℝ} (h : chartScale Φ y R C) (hR : 0 < R) (hC : 0 < C) :
    Injective (fderiv ℝ Φ y) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have l := h.lower v
  rw [hv,norm_zero] at l
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right l (div_pos hR hC))

theorem coreCharted.mono {M : Set E3} {r : E3 → ℝ} {half : Bool} {S C C' : ℝ} {Y : Plane → E3} {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3}
    (h : coreCharted M r half S C Y p L) (hC : 0 < C) (le : C ≤ C') : coreCharted M r half S C' Y p L := fun y hy => by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h y hy
  have := mul_le_mul_of_nonneg_right le h₃.le
  exact ⟨h₁,h₂,h₃,h₄.mono h₃ hC h₃ (hC.trans_le le) this this⟩

theorem sideCharted.mono {M : Set E3} {r : E3 → ℝ} {Φ : ℝ → Plane → E3} {D W : Set Plane} {C C' : ℝ} (h : sideCharted M r Φ D W C)
    (hC : 0 < C) (le : C ≤ C') : sideCharted M r Φ D W C' := fun d hd x hx => by
  obtain ⟨h₁,h₂,Ψ,h₃,h₄,h₅,h₆⟩ := h d hd x hx
  have := mul_le_mul_of_nonneg_right le h₁.le
  exact ⟨h₁,h₂,Ψ,h₃,h₄,chartScale.mono h₅ h₁ hC h₁ (hC.trans_le le) this this,h₆⟩

variable {U V : Type} [Fintype U] [Fintype V]

/-- The scale `r` on the bridge `P` at the full centre `k`: at least half the horizontal radius, and `a cosh σ` on the core. -/
def fullScaled {l : ℝ} (A : FiniteDoublingData l U V) (k : U) (T : FullBridge) (ρ : ℝ) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (P : Set E3)
    (r : E3 → ℝ) : Prop :=
  (∀ X ∈ P, centreRadius A (.inl k) X/2 ≤ r X) ∧
    ∀ y : Plane, fullRadius T.χ T.a T.k T.b T.c (y.1,(y.2 : Real.Angle)) ≤ ρ →
      p+L (T.core y) ∈ P ∧ r (p+L (T.core y)) = T.a*Real.cosh y.1

theorem fullScaled_of {l τ d : ℝ} {A : FiniteDoublingData l U V} (h : fullGraphs A τ d) (hl : 0 < l) (hl1 : l < 1) (k : U)
    (B gap : Plane → ℝ) (χ : ℝ → ℝ) {P : Set E3} {s r : E3 → ℝ} (hs : fullBridgeScale h hl hl1 k B gap χ P s)
    (e : ∀ X ∈ P, r X = s X) :
    fullScaled A k (fullModel h hl hl1 k B gap χ) (Real.sqrt τ) (centrePoint A (.inl k)) (fullAxesAt A hl hl1 k) P r := by
  obtain ⟨s₁,-,s₃,-⟩ := hs
  refine ⟨fun X hX => ?_,fun y hy => ?_⟩
  · rw [e X hX]; exact (s₁ X hX).2.2.1
  · obtain ⟨m,q⟩ := s₃ (y.1,(y.2 : Real.Angle)) hy
    exact ⟨m,(e _ m).trans q⟩

/-- **The core of a full bridge.** -/
theorem full_core_charts {l τ d : ℝ} {A : FiniteDoublingData l U V} {P : U ⊕ V → Set E3} (set : doublingSetting A τ d P)
    (hl : 0 < l) (hl1 : l < 1) {S δ : ℝ} (h : fullGraphs A τ d) (k : U) (B gap : Plane → ℝ) (χ : ℝ → ℝ)
    (eP : P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hl hl1 k X) ''
      (fullModel h hl hl1 k B gap χ).patch (Real.sqrt τ))
    (hv : (fullModel h hl hl1 k B gap χ).valid (Real.sqrt τ))
    (hS : (fullModel h hl hl1 k B gap χ).a*(Real.cosh S+1) < Real.sqrt τ) {r : E3 → ℝ}
    (hr : fullScaled A k (fullModel h hl hl1 k B gap χ) (Real.sqrt τ) (centrePoint A (.inl k)) (fullAxesAt A hl hl1 k) (P (.inl k)) r)
    (near : let T := fullModel h hl hl1 k B gap χ; coreNear false T.χ T.a T.k T.b T.c S δ (uncurry T.B)) :
    let T := fullModel h hl hl1 k B gap χ
    coreCharted (doublingSurface A τ d P) r false S 5 T.core (centrePoint A (.inl k)) (fullAxesAt A hl hl1 k) ∧
      ∀ y ∈ coreStrip false S, r (centrePoint A (.inl k)+fullAxesAt A hl hl1 k (T.core y)) = T.a*Real.cosh y.1 := by
  intro T
  let ρ := Real.sqrt τ
  let p := centrePoint A (.inl k)
  let L := fullAxesAt A hl hl1 k
  obtain ⟨s₁,s₃⟩ := hr
  have key : ∀ y ∈ coreStrip false S, fullRadius T.χ T.a T.k T.b T.c (y.1,(y.2 : Real.Angle)) < ρ ∧
      T.a*Real.cosh y.1 < ρ := fun y hy => by
    have b := (abs_le.mp ((fullRad_facts hv).2.1 y)).2
    have a0 : 0 < T.a := hv.2.1.1
    have S0 : 0 ≤ S := (abs_nonneg _).trans (coreStrip_bounds hy).1
    have c : T.a*Real.cosh y.1 ≤ T.a*Real.cosh S := mul_le_mul_of_nonneg_left
      (by rw [Real.cosh_le_cosh,abs_of_nonneg S0]; exact (coreStrip_bounds hy).1) a0.le
    have hS' : T.a*(Real.cosh S+1) < ρ := hS
    refine ⟨?_,by linarith⟩
    change fullRad T y < ρ
    linarith
  have scale : ∀ y ∈ coreStrip false S, p+L (T.core y) ∈ P (.inl k) ∧ r (p+L (T.core y)) = T.a*Real.cosh y.1 :=
    fun y hy => s₃ y (key y hy).1.le
  refine ⟨fun y hy => ?_,fun y hy => (scale y hy).2⟩
  obtain ⟨m,e⟩ := scale y hy
  obtain ⟨k₁,k₂⟩ := key y hy
  obtain ⟨c₃,-,-,sc⟩ := near y (coreStrip_bounds hy).1 (coreStrip_bounds hy).2
  have a0 : 0 < T.a := hv.2.1.1
  have r0 : 0 < T.a*Real.cosh y.1 := mul_pos a0 (Real.cosh_pos _)
  rw [← T.core_eq] at c₃ sc
  have ch : surfaceChart (T.patch ρ) T.core univ y := by
    refine ⟨c₃.of_le (by norm_num),chartScale.injective sc r0 (by norm_num),convex_univ,
      by rw [interior_univ]; exact univ_nonempty,mem_univ _,?_⟩
    rw [nhdsWithin_univ]
    exact T.core_nhds hv k₁
  refine ⟨chart_enlarge (M := P (.inl k)) ?_ (fun Y hY => .inr (mem_iUnion.mpr ⟨_,hY⟩)) (set.patch_nhds m fun q => ?_),?_,?_,?_⟩
  · rw [eP]; exact chart_move ch p L
  · have r₁ : centreRadius A (.inl k) (p+L (T.core y))/2 ≤ r (p+L (T.core y)) := s₁ _ m
    rw [q,e] at r₁
    have : 0 < ρ := r0.trans k₂
    change 4*ρ/2 ≤ _ at r₁
    linarith
  · exact contDiffAt_const.add (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y c₃)
  · rw [e]; exact r0
  · rw [e]; exact sc.place p L

/-- **The tails of a full bridge.** -/
theorem full_tails {l τ d : ℝ} {A : FiniteDoublingData l U V} {P : U ⊕ V → Set E3} (set : doublingSetting A τ d P)
    (hl : 0 < l) (hl1 : l < 1) (hρ : 0 < Real.sqrt τ) {α α' S ε E : ℝ} (hε : 0 < ε) (h : fullGraphs A τ d) (k : U)
    (B gap : Plane → ℝ) (χ : ℝ → ℝ)
    (eP : P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hl hl1 k X) ''
      (fullModel h hl hl1 k B gap χ).patch (Real.sqrt τ))
    (rings : fullRings (fullModel h hl hl1 k B gap χ) τ α S ε E) (reg : fullHeights h hl hl1 k B gap α')
    (ext : ∀ X ∈ doublingSurface A τ d P, 1 ≤ ‖X‖) {r : E3 → ℝ}
    (hr : fullScaled A k (fullModel h hl hl1 k B gap χ) (Real.sqrt τ) (centrePoint A (.inl k)) (fullAxesAt A hl hl1 k) (P (.inl k)) r)
    {r₀ R' : ℝ} (hr₀ : 2*((fullModel h hl hl1 k B gap χ).a/ε) ≤ r₀) (hR' : R' ≤ 4*Real.sqrt τ) :
    sideCharted (doublingSurface A τ d P) r (fun e y => centrePoint A (.inl k)+fullAxesAt A hl hl1 k
      (flatGraph ((fullModel h hl hl1 k B gap χ).f e) y)) univ (univ ∩ ring r₀ R') 32 := by
  intro e he x hx
  have a0 : 0 < (fullModel h hl hl1 k B gap χ).a/ε := div_pos rings.1.2.1.1 hε
  have x0 : 0 < flatRadius x := by linarith [hx.2.1]
  obtain ⟨Ψ,c₃,e₁,g,-,-,ch⟩ := full_side_charts set hl hl1 hρ hε h k B gap χ eP rings reg ext (normalPhases_univ _) hr₀ hR'
    (show |(1:ℝ)| = 1 by simp) e he x hx.2
  refine ⟨x0,?_,Ψ,c₃,e₁,g,ch⟩
  have hv := rings.1
  have h₁ : (fullModel h hl hl1 k B gap χ).a*(Real.cosh 1+1) < flatRadius x := by linarith [hx.2.1,rings.2.2.2.1]
  have h₂ : flatRadius x < 4*Real.sqrt τ := hx.2.2.trans_le hR'
  have cg := (full_collar_graph hv (full_model_tailed h hl hl1 k B gap χ hv) (d := e)
    (by rcases he with rfl | rfl <;> simp)).2.2.1 x h₁ h₂
  have m : centrePoint A (.inl k)+fullAxesAt A hl hl1 k (flatGraph ((fullModel h hl hl1 k B gap χ).f e) x) ∈ P (.inl k) := by
    rw [eP]
    refine mem_image_of_mem _ (mem_of_mem_nhds (s := flatGraph ((fullModel h hl hl1 k B gap χ).f e) ⁻¹'
      (fullModel h hl hl1 k B gap χ).patch (Real.sqrt τ)) ?_)
    have q : (fullModel h hl hl1 k B gap χ).patch (Real.sqrt τ) ∈
        map (flatGraph ((fullModel h hl hl1 k B gap χ).f e)) (𝓝 x) := by rw [cg]; exact self_mem_nhdsWithin
    exact q
  have q := hr.1 _ m
  rw [full_centreRadius] at q
  linarith

/-- The scale `r` on the image of a half bridge under `L`. -/
def halfScaled (B : StackHalfBridge) (ρ : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) (r : E3 → ℝ) : Prop :=
  (∀ Y ∈ range (B.rectangle ρ), flatRadius (chartPlane Y)/2 ≤ r (L Y)) ∧
    ∀ x ∈ coreDomain B.χ B.a B.k B.c ρ, coreChart B x ∈ range (B.rectangle ρ) ∧ r (L (coreChart B x)) = B.a*Real.cosh x.1

/-- `M` is `L` of the half bridge near its points of radius different from `4ρ`. -/
def halfPlaced (B : StackHalfBridge) (ρ : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) (M : Set E3) : Prop :=
  L '' range (B.rectangle ρ) ⊆ M ∧ ∀ Y ∈ range (B.rectangle ρ), flatRadius (chartPlane Y) ≠ 4*ρ →
    L '' range (B.rectangle ρ) ∈ 𝓝[M] (L Y)

/-- **The core of a half bridge.** -/
theorem half_core_charts {B : StackHalfBridge} {ρ S δ : ℝ} (hv : B.valid ρ) {M : Set E3} {L : E3 ≃ₗᵢ[ℝ] E3}
    (pl : halfPlaced B ρ L M) (hS : B.a*(Real.cosh S+1) < ρ) {r : E3 → ℝ} (hr : halfScaled B ρ L r)
    (near : coreNear true B.χ B.a B.k 0 B.c S δ (uncurry B.B)) :
    coreCharted M r true S 5 (coreChart B) 0 L ∧
      ∀ y ∈ coreStrip true S, r (0+L (coreChart B y)) = B.a*Real.cosh y.1 := by
  have a0 : 0 < B.a := hv.2.1.1
  have key : ∀ y ∈ coreStrip true S, y ∈ halfStrip ∧ forcedFactor B.χ B.a B.k B.c y.1 y.2 < ρ ∧ B.a*Real.cosh y.1 < ρ := fun y hy => by
    have hh : y ∈ halfStrip := coreStrip_domain hy
    have b := (abs_le.mp ((halfRad_facts hv).2.1 y hh)).2
    have S0 : 0 ≤ S := (abs_nonneg _).trans (coreStrip_bounds hy).1
    have c : B.a*Real.cosh y.1 ≤ B.a*Real.cosh S := mul_le_mul_of_nonneg_left
      (by rw [Real.cosh_le_cosh,abs_of_nonneg S0]; exact (coreStrip_bounds hy).1) a0.le
    refine ⟨hh,?_,by linarith⟩
    change halfRad B y < ρ
    linarith
  refine ⟨fun y hy => ?_,fun y hy => by rw [zero_add]; exact (hr.2 y ⟨(key y hy).1,(key y hy).2.1.le⟩).2⟩
  obtain ⟨hh,k₁,k₂⟩ := key y hy
  obtain ⟨m,e⟩ := hr.2 y ⟨hh,k₁.le⟩
  obtain ⟨c₃,-,-,sc⟩ := near y (coreStrip_bounds hy).1 (coreStrip_bounds hy).2
  have r0 : 0 < B.a*Real.cosh y.1 := mul_pos a0 (Real.cosh_pos _)
  change ContDiffAt ℝ 3 (coreChart B) y at c₃
  change chartScale (coreChart B) y _ 5 at sc
  have ch : surfaceChart (range (B.rectangle ρ)) (coreChart B) halfStrip y :=
    ⟨c₃.of_le (by norm_num),chartScale.injective sc r0 (by norm_num),halfStrip_convex,halfStrip_fat,hh,
      core_nhds hv hh k₁ c₃.continuousAt⟩
  have mv := chart_move ch 0 L
  have im : (fun X => 0+L X) '' range (B.rectangle ρ) = L '' range (B.rectangle ρ) := by simp only [zero_add]
  rw [im] at mv
  have ne : flatRadius (chartPlane (coreChart B y)) ≠ 4*ρ := fun q => by
    have r₁ := hr.1 _ m
    rw [q,e] at r₁
    linarith
  refine ⟨chart_enlarge mv pl.1 (by rw [zero_add]; exact pl.2 _ m ne),?_,by rw [zero_add,e]; exact r0,
    by rw [zero_add,e]; exact sc.place 0 L⟩
  · exact contDiffAt_const.add (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y c₃)

/-- **The tails of a half bridge.** -/
theorem half_tails : ∃ C : ℝ, 0 < C ∧ ∀ {B : StackHalfBridge} {τ α S ε E : ℝ}, halfRings B τ α S ε E →
    0 < Real.sqrt τ → Real.sqrt τ ≤ 1/400 → 0 < ε → heightsRegular B (Real.sqrt τ) →
    ∀ {M : Set E3} {L : E3 ≃ₗᵢ[ℝ] E3}, halfPlaced B (Real.sqrt τ) L M → (∀ X ∈ M, 1 ≤ ‖X‖) →
    ∀ {r : E3 → ℝ}, halfScaled B (Real.sqrt τ) L r → ∀ {r₀ R' : ℝ}, 2*(B.a/ε) ≤ r₀ → R' ≤ 4*Real.sqrt τ →
    sideCharted M r (fun d y => 0+L (collarGraph B (Real.sqrt τ) d y)) halfPlane (halfPlane ∩ ring r₀ R') C ∧
      ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ ring r₀ R', x.1 = 0 → ‖0+L (collarGraph B (Real.sqrt τ) d x)‖ = 1 := by
  obtain ⟨C,hC,main⟩ := half_side_charts
  refine ⟨C,hC,?_⟩
  intro B τ α S ε E rings hρ hρ1 hε reg M L pl ext r hr r₀ R' hr₀ hR'
  have side := main rings hρ hρ1 hε reg L pl.1 pl.2 ext (normalPhases_univ _) hr₀ hR' (show |(1:ℝ)| = 1 by simp)
  refine ⟨fun d hd x hx => ?_,fun d hd x hx x0 => ?_⟩
  · obtain ⟨Ψ,c₃,e,g,-,-,ch,-⟩ := side d hd x hx
    have a0 : 0 < B.a/ε := div_pos rings.1.2.1.1 hε
    have r1 : 0 < flatRadius x := by linarith [hx.2.1]
    refine ⟨r1,?_,Ψ,c₃,e,g,ch⟩
    have h₂ : flatRadius x ≤ 4*Real.sqrt τ := (hx.2.2.trans_le hR').le
    have hd' : |d| = 1 := by rcases hd with rfl | rfl <;> simp
    have m := (collar_graph rings.1 (by linarith) hd').2.1 x ⟨hx.1,by linarith [hx.2.1,rings.2.2.2.1],h₂⟩
    have q := hr.1 _ m
    rw [show flatRadius (chartPlane (collarGraph B (Real.sqrt τ) d x)) = flatRadius x from
      congrArg flatRadius (plane_collar (by linarith) h₂).1] at q
    simp only [zero_add]
    linarith
  · obtain ⟨Ψ,-,e,-,-,-,-,n⟩ := side d hd x hx
    rw [show 0+L (collarGraph B (Real.sqrt τ) d x) = Ψ x from e.self_of_nhdsWithin hx.1]
    exact n x0

end SteklovLean.Realization.Flux
