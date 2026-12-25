module

public import SteklovLean.Realization.Finite.DoublingFullChart
public import SteklovLean.Realization.Finite.HalfGraphScale

@[expose] public section

/-!
# A half bridge in a surface has bounded geometry

A half bridge is placed by an isometry `L` into a surface `M`, which coincides with it away from the seam and has charts at
the seam. Then at every point of the bridge, up to the unit sphere and including the core, the tails, the matching annuli
and the seam, there is a chart of `M` with a universal constant at the scale of the bridge (`bridge_scaled_chart`).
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

/-- **Charts of bounded geometry on a half bridge**, at the scale `t` of the bridge. The scale is at least the radius of
the waist. -/
theorem bridge_scaled_chart : ∃ C : ℝ, 0 < C ∧ ∀ {B : StackHalfBridge} {τ α S ε E : ℝ}, halfRings B τ α S ε E →
    0 < Real.sqrt τ → Real.sqrt τ ≤ 1/400 → 0 ≤ S → 0 < ε → ε ≤ 1/16 → heightsRegular B (Real.sqrt τ) →
    ∀ {M : Set ExteriorAmbient} (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient),
    L '' range (B.rectangle (Real.sqrt τ)) ⊆ M →
    (∀ Y ∈ range (B.rectangle (Real.sqrt τ)), flatRadius (chartPlane Y) ≠ 4*Real.sqrt τ →
      L '' range (B.rectangle (Real.sqrt τ)) ∈ 𝓝[M] (L Y)) →
    (∀ (i : Fin 2), ∀ y ∈ halfPlane, flatRadius y = 4*Real.sqrt τ → ∃ Ψ, surfaceChart M Ψ halfPlane y ∧
      Ψ y = L (collarGraph B (Real.sqrt τ) (sheetSign i) y) ∧
      ∀ᶠ z in 𝓝[halfPlane] y, flatRadius z ≤ 4*Real.sqrt τ → L (collarGraph B (Real.sqrt τ) (sheetSign i) z) = Ψ z) →
    ∀ {t : ExteriorAmbient → ℝ}, (∀ Y ∈ range (B.rectangle (Real.sqrt τ)), 0 < flatRadius (chartPlane Y) ∧
      flatRadius (chartPlane Y)/2 ≤ t Y ∧ t Y ≤ 2*flatRadius (chartPlane Y)) →
    (∀ x ∈ coreDomain B.χ B.a B.k B.c (Real.sqrt τ), t (coreChart B x) = B.a*Real.cosh x.1) →
    ∀ {Y : ExteriorAmbient}, Y ∈ range (B.rectangle (Real.sqrt τ)) →
      B.a ≤ t Y ∧ ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = L Y ∧ chartScale Φ y (t Y) C := by
  obtain ⟨C,hC,collar⟩ := collarRings_graphScale
  refine ⟨2*C+10,by positivity,?_⟩
  intro B τ α S ε E rings hρ hρ1 hS hε hε1 reg M L sub nb seam t t₁ t₂ Y hY
  obtain ⟨hv,small,lo₂,lo₁,err,col⟩ := rings
  let ρ := Real.sqrt τ
  change ρ ≤ _ at hρ1
  have hρ4 : 4*ρ < 1 := by linarith
  obtain ⟨r0,r₁,r₂⟩ := t₁ Y hY
  -- a chart of the rectangle away from the seam gives a chart of the surface
  have fin {Φ : Plane → ExteriorAmbient} {T : Set Plane} {y : Plane}
      (ch : surfaceChart (range (B.rectangle ρ)) Φ T y) (e : Φ y = Y) (hr : flatRadius (chartPlane Y) ≠ 4*ρ) :
      surfaceChart M (fun x => L (Φ x)) T y := by
    have mv := chart_move ch 0 L
    simp only [zero_add] at mv
    exact chart_enlarge mv sub (by rw [e]; exact nb Y hY hr)
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  have lo0 : 0 < B.a/ε := div_pos d1 hε
  rcases patch_cases hv hρ hε hε1 hS err hY with ⟨x,hx,hxS,rfl⟩ | ⟨e,he,y,hy,y₁,y₂,rfl⟩
  · have pi4 : Real.pi/2 ≤ 4 := by linarith [Real.pi_le_four]
    obtain ⟨cat,e₁,_⟩ := err.1 x hxS ((show |x.2| ≤ Real.pi/2 from hx).trans pi4)
    have cat' : nearCatenoid (coreChart B) B.a x := cat
    have sm : ContDiffAt ℝ 2 (coreChart B) x := (cat x (mem_ball_self one_pos)).1
    have dev := abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 x.1 (show |x.2| ≤ Real.pi/2 from hx))
    have ch : B.a*Real.cosh x.1 ≤ B.a*Real.cosh (S+1) :=
      mul_le_mul_of_nonneg_left (by rw [Real.cosh_le_cosh,abs_of_pos (show 0 < S+1 by linarith)]; linarith) d1.le
    have ch1 : B.a*1 ≤ B.a*Real.cosh x.1 := mul_le_mul_of_nonneg_left (Real.one_le_cosh _) d1.le
    have h₃ : 0 < B.a*Real.cosh x.1 := mul_pos d1 (Real.cosh_pos _)
    have h₄ : forcedFactor B.χ B.a B.k B.c x.1 x.2 < ρ := by linarith [dev.2]
    have es : t (coreChart B x) = B.a*Real.cosh x.1 := t₂ x ⟨hx,h₄.le⟩
    have hr : flatRadius (chartPlane (coreChart B x)) ≠ 4*ρ := by
      intro e
      rw [e] at r₁
      linarith
    refine ⟨by rw [es]; linarith,fun z => L (coreChart B z),halfStrip,x,fin ⟨sm,
      injective_of_detJet sm (e₁ x (mem_ball_self one_pos)).1,halfStrip_convex,halfStrip_fat,hx,
      core_nhds hv hx h₄ sm.continuousAt⟩ rfl hr,rfl,?_⟩
    have sc := (cat'.chartScale d1 (mem_ball_self one_pos)).place 0 L
    simp only [zero_add] at sc
    rw [es]
    exact sc.mono h₃ (by norm_num) h₃ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) h₃.le) (mul_le_mul_of_nonneg_right (by linarith) h₃.le)
  · obtain ⟨i,rfl⟩ := sheetSign_cases he
    have y₃ : B.a*(Real.cosh 1+1) < flatRadius y := by rcases y₁ with h | h <;> linarith
    have er : flatRadius (chartPlane (collarGraph B ρ (sheetSign i) y)) = flatRadius y :=
      congrArg flatRadius (plane_collar hρ4 y₂).1
    rw [er] at r0 r₁ r₂
    have low : 2*(B.a/ε) ≤ flatRadius y := y₁.elim id lo₂.trans
    obtain ⟨Ψ,T,ch,e₀,ev⟩ : ∃ Ψ T, surfaceChart M Ψ T y ∧
        Ψ y = L (collarGraph B ρ (sheetSign i) y) ∧
          ∀ᶠ z in 𝓝[halfPlane] y, flatRadius z ≤ 4*ρ → L (collarGraph B ρ (sheetSign i) z) = Ψ z := by
      rcases y₂.lt_or_eq with lt | eq
      · obtain ⟨Φ,s,inj,eΦ,nh,ev⟩ := collar_chart hv hρ4 (sheetSign_abs i) reg hy y₃ lt
        exact ⟨_,_,fin ⟨s,inj,halfPlane_convex,halfPlane_fat,hy,nh⟩ eΦ (by rw [er]; exact lt.ne),
          congrArg L eΦ,ev.mono fun z hz _ => congrArg L hz⟩
      · obtain ⟨Ψ,ch,e₀,ev⟩ := seam i y hy eq
        exact ⟨Ψ,_,ch,e₀,ev⟩
    have sc := collar (col i) lo0 hρ (by linarith) hy low y₂ ch.smooth L ev
    have lo1 : B.a ≤ B.a/ε := (le_div_iff₀ hε).mpr (mul_le_of_le_one_right d1.le (by linarith))
    refine ⟨by linarith,_,_,0,ch.rescale r0,?_,?_⟩
    · change Ψ (y+flatRadius y • (0 : Plane)) = _
      rw [smul_zero,add_zero,e₀]
    · refine chartScale.mono sc r0 hC (by linarith) (by positivity) ?_ ?_
      · nlinarith
      · nlinarith

end SteklovLean.Realization.Finite.StackOuter
