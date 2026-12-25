module

public import SteklovLean.Realization.Finite.StackCollarSource

@[expose] public section

/-!
# The scaled bound on the tails and the matching annuli

The three ring estimates of one side of a half bridge give the bound of `Ω 𝔯² H` in the scaled norm of the surface
at the points of radius between `2 lo` and `7ρ/2`, where `lo` is the radius from which the tail estimate holds.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem flatRadius_dist (x y : Plane) : |flatRadius x-flatRadius y| ≤ 2*dist x y := by
  refine (flatRadius_lipschitz x y).trans ?_
  have h₁ : |x.1-y.1| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_left _ _
  have h₂ : |x.2-y.2| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_right _ _
  linarith

/-- Chords of a graph near the centre of the chart control the horizontal distance. -/
theorem chart_chord : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ (h : Plane → ℝ) (x y : Plane), x.1 < 1 → y.1 < 1 →
    ‖chartGraph h x-sphereChartXAxis‖ ≤ 1/4 → ‖chartGraph h y-sphereChartXAxis‖ ≤ 1/4 →
    m*dist x y ≤ ‖chartGraph h x-chartGraph h y‖ := by
  obtain ⟨K,_,hK,_,d₁,_,d₂⟩ := sphereChartInverse_uniform_derivatives
  refine ⟨1/(K+1),by positivity,by rw [div_le_one (by positivity)]; linarith,fun h x y hx hy nx ny => ?_⟩
  have pl (z : Plane) (hz : z.1 < 1) : chartPlane (chartGraph h z) = z :=
    (chartPlane_chart (Y := articlePregluingVerticalGraphPoint h z)
      (by rw [articlePregluingVerticalGraphPoint_coord0]; exact hz)).1.trans
        (articlePregluingVerticalGraphProjection_point _ _)
  set X := chartGraph h x
  set Y := chartGraph h y
  have b := (convex_closedBall sphereChartXAxis (1/4 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    d₂ d₁ (mem_closedBall_iff_norm.mpr ny) (mem_closedBall_iff_norm.mpr nx)
  have c (i : Fin 3) : |(sphereChartInverse X).ofLp i-(sphereChartInverse Y).ofLp i| ≤ K*‖X-Y‖ := by
    have := PiLp.norm_apply_le (sphereChartInverse X-sphereChartInverse Y) i
    rw [Real.norm_eq_abs] at this
    exact this.trans b
  have e : dist x y ≤ K*‖X-Y‖ := by
    rw [← pl x hx,← pl y hy]
    exact max_le (by rw [Real.dist_eq]; exact c 0) (by rw [Real.dist_eq]; exact c 1)
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (X-Y)]

/-- Product with the square of a comparable Lipschitz scale. -/
theorem scale_product {S : Set Plane} {u s : Plane → ℝ} {x : Plane} {r c Λ A α : ℝ} (hr : 0 < r) (hc : 1 ≤ c)
    (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) (hα : 0 < α) (hα1 : α < 1) (hS : ∀ y ∈ S, dist x y ≤ r/32) (hx : x ∈ S)
    (s0 : ∀ y ∈ S, 0 ≤ s y ∧ s y ≤ c*r) (sl : ∀ y ∈ S, |s x-s y| ≤ Λ*dist x y)
    (u0 : ∀ y ∈ S, |u y| ≤ A) (ul : ∀ y ∈ S, |u x-u y| ≤ A*(8/r*dist x y)^α) :
    |(s x/r)^2*u x| ≤ (c^2+2*c*Λ)*A ∧ ∀ y ∈ S,
      |(s x/r)^2*u x-(s y/r)^2*u y| ≤ (c^2+2*c*Λ)*A*(dist x y/(r/32))^α := by
  have q (y : Plane) (hy : y ∈ S) : 0 ≤ s y/r ∧ s y/r ≤ c :=
    ⟨div_nonneg (s0 y hy).1 hr.le,(div_le_iff₀ hr).mpr (s0 y hy).2⟩
  have sq (y : Plane) (hy : y ∈ S) : (s y/r)^2 ≤ c^2 := pow_le_pow_left₀ (q y hy).1 (q y hy).2 2
  have cΛ : 0 ≤ 2*c*Λ*A := by positivity
  constructor
  · rw [abs_mul,abs_of_nonneg (sq_nonneg (s x/r))]
    calc _ ≤ c^2*A := mul_le_mul (sq x hx) (u0 x hx) (abs_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  · intro y hy
    set t := dist x y/(r/32) with ht
    have t0 : 0 ≤ t := by positivity
    have t1 : t ≤ 1 := (div_le_one (by positivity)).mpr (hS y hy)
    have tp : t ≤ t^α := by
      calc t = t^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' t0 t1 hα.le hα1.le
    have p0 : 0 ≤ t^α := Real.rpow_nonneg t0 α
    have dt : dist x y/r ≤ t := by
      rw [ht,div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right dist_nonneg (by norm_num)) hr.le
    have a₁ : |u x-u y| ≤ A*t^α := by
      refine (ul y hy).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hα.le) hA)
      rw [ht,div_div_eq_mul_div,div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hr.le
      linarith [dist_nonneg (x := x) (y := y)]
    have a₂ : |(s x/r)^2-(s y/r)^2| ≤ 2*c*Λ*t^α := by
      have e : (s x/r)^2-(s y/r)^2 = (s x-s y)/r*(s x/r+s y/r) := by ring
      rw [e,abs_mul,abs_div,abs_of_pos hr,abs_of_nonneg (add_nonneg (q x hx).1 (q y hy).1)]
      calc |s x-s y|/r*(s x/r+s y/r) ≤ (Λ*t^α)*(c+c) := by
            refine mul_le_mul ?_ (add_le_add (q x hx).2 (q y hy).2)
              (add_nonneg (q x hx).1 (q y hy).1) (by positivity)
            calc |s x-s y|/r ≤ Λ*dist x y/r := by gcongr; exact sl y hy
              _ = Λ*(dist x y/r) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (dt.trans tp) hΛ
        _ = _ := by ring
    have e : (s x/r)^2*u x-(s y/r)^2*u y = ((s x/r)^2-(s y/r)^2)*u x+(s y/r)^2*(u x-u y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (s y/r))]
    have b₁ := mul_le_mul a₂ (u0 x hx) (abs_nonneg _) (by positivity)
    have b₂ := mul_le_mul (sq y hy) a₁ (abs_nonneg _) (by positivity)
    calc _ ≤ 2*c*Λ*t^α*A+c^2*(A*t^α) := add_le_add b₁ b₂
      _ = _ := by ring

/-- The ring data of one side: the forced tail from the radius `lo` on, the inner and the outer annulus. -/
structure CollarRings (D : StackHalfBridge) (ρ d lo α E : ℝ) : Prop where
  tail : ∃ f : ℂ → ℝ, (∀ y ∈ halfPlane, lo ≤ flatRadius y → flatRadius y ≤ ρ → D.collar ρ d y = f (planeC y)) ∧
    ∀ R, lo ≤ R → R ≤ ρ → BridgeTail.ringJet true R f ∧
      BridgeTail.RingBound true α R E (fun x => R^2*BridgeTail.graphCurv true f x)
  inner : ∃ g : ℂ → ℝ, BridgeTail.ringJet true ρ g ∧
    BridgeTail.RingBound true α ρ E (fun x => ρ^2*BridgeTail.graphCurv true g x) ∧
    ∀ y, planeC y ∈ BridgeTail.ringP true ρ → flatRadius y ≤ 3*ρ → D.collar ρ d y = g (planeC y)
  outer : ∃ g : ℂ → ℝ, BridgeTail.ringJet true ρ g ∧
    BridgeTail.RingBound true α ρ E (fun x => ρ^2*BridgeTail.graphCurv true g x) ∧
    ∀ y, planeC y ∈ BridgeTail.ringP true ρ → 2*ρ ≤ flatRadius y → D.collar ρ d y = g (planeC y)

/-- **The source at the tails and the matching annuli.** -/
theorem collar_source {α c Λ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc : 1 ≤ c) (hΛ : 0 ≤ Λ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
      {H s : ExteriorAmbient → ℝ}, unitNormalOn M ν → (∀ X ∈ M, curvatureAt M (ν X) X (H X)) →
      ∀ (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (D : StackHalfBridge) (ρ d lo E : ℝ),
      0 < ρ → 4*ρ < 1 → 0 < lo → lo ≤ ρ → D.a*(Real.cosh 1+1) < lo → CollarRings D ρ d lo α E →
      ContinuousOn (collarGraph D ρ d) (tailPlane D.a ρ) →
      (∀ y ∈ tailPlane D.a ρ, L (collarGraph D ρ d y) ∈ M ∧
        ‖collarGraph D ρ d y-sphereChartXAxis‖ ≤ 1/4) →
      (∀ y ∈ halfPlane, D.a*(Real.cosh 1+1) < flatRadius y → flatRadius y < 4*ρ →
        map (fun y => L (collarGraph D ρ d y)) (𝓝[halfPlane] y) = 𝓝[M] (L (collarGraph D ρ d y))) →
      (∀ y ∈ tailPlane D.a ρ, flatRadius y/c ≤ s (L (collarGraph D ρ d y)) ∧
        s (L (collarGraph D ρ d y)) ≤ c*flatRadius y ∧ s (L (collarGraph D ρ d y)) ≤ 1) →
      (∀ y ∈ tailPlane D.a ρ, ∀ z ∈ tailPlane D.a ρ,
        |s (L (collarGraph D ρ d y))-s (L (collarGraph D ρ d z))| ≤ Λ*dist y z) →
      ∀ x ∈ halfPlane, 2*lo ≤ flatRadius x → flatRadius x ≤ 7/2*ρ →
        sourceBoundAt M (s (L (collarGraph D ρ d x))) α κ (C*E) (fun X => Ω X*(s X^2*H X))
          (L (collarGraph D ρ d x)) := by
  obtain ⟨m,hm,_,chord⟩ := chart_chord
  obtain ⟨C₀,hC₀,om⟩ := source_omega
  let N := 32*(2*c)/m+1
  have N1 : 1 ≤ N := by
    have : 0 ≤ 32*(2*c)/m := by positivity
    linarith
  let K := (2*c)^2+2*(2*c)*Λ
  have K0 : 0 < K := by positivity
  have κN : 1/(2*N)*N < 1 := by
    have : N ≠ 0 := by linarith
    have : 1/(2*N)*N = 1/2 := by field_simp
    rw [this]; norm_num
  refine ⟨C₀*(N*(K*48)),1/(2*N),by positivity,by positivity,by
    rw [div_le_one (by linarith)]; linarith,?_⟩
  intro M ν H s hν hH L D ρ d lo E hρ hρ1 hlo loρ hlo' rings cont mem nh sb sl x hx x₁ x₂
  set r := flatRadius x with hr
  have r0 : 0 < r := by linarith
  let Φ : Plane → ExteriorAmbient := fun y => L (collarGraph D ρ d y)
  let S : Set Plane := halfPlane ∩ closedBall x (r/32)
  have cH : IsClosed halfPlane := isClosed_le continuous_const continuous_fst
  have vH : Convex ℝ halfPlane := by
    intro y hy z hz p q hp hq _
    change 0 ≤ p*y.1+q*z.1
    exact add_nonneg (mul_nonneg hp hy) (mul_nonneg hq hz)
  have vS : Convex ℝ S := vH.inter (convex_closedBall _ _)
  have xS : x ∈ S := ⟨hx,mem_closedBall_self (by positivity)⟩
  have dS (y : Plane) (hy : y ∈ S) : dist x y ≤ r/32 := mem_closedBall'.mp hy.2
  have fS (y : Plane) (hy : y ∈ S) : 15/16*r ≤ flatRadius y ∧ flatRadius y ≤ 17/16*r := by
    have h₁ := abs_le.mp (flatRadius_dist x y)
    have h₂ := dS y hy
    constructor <;> linarith [h₁.1,h₁.2]
  have tS (y : Plane) (hy : y ∈ S) : y ∈ tailPlane D.a ρ := ⟨hy.1,by linarith [(fS y hy).1],by linarith [(fS y hy).2]⟩
  have E0 : 0 ≤ E := by
    obtain ⟨g,_,b,_⟩ := rings.inner
    have : planeC (2*ρ,0) ∈ BridgeTail.ringP true ρ := by
      have e : flatRadius (2*ρ,0) = 2*ρ := by
        unfold flatRadius articlePregluingRadiusSq
        rw [show (2*ρ)^2+(0:ℝ)^2 = (2*ρ)^2 by ring,Real.sqrt_sq (by positivity)]
      exact ⟨by rw [planeC_norm,e]; linarith,by rw [planeC_norm,e]; linarith,
        fun _ => by rw [planeC_apply]; change 0 < 2*ρ; positivity⟩
    exact (abs_nonneg _).trans (b _ this).1
  -- one ring
  have ring (f : ℂ → ℝ) (R r₁ r₂ : ℝ) (hR : 0 < R) (h₁ : R ≤ r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ 4*R)
      (l : D.a*(Real.cosh 1+1) ≤ r₁) (l' : r₂ ≤ 4*ρ) (rR : r ≤ 4*R)
      (sf : ContDiffOn ℝ ∞ f (BridgeTail.ringP true R))
      (bf : BridgeTail.RingBound true α R E (fun x => R^2*BridgeTail.graphCurv true f x))
      (ef : ∀ y ∈ openRing r₁ r₂, D.collar ρ d y = f (planeC y)) :
      ∀ y ∈ halfRing r₁ r₂, |r^2*H (Φ y)| ≤ 16*E ∧ ∀ z ∈ halfRing r₁ r₂,
        |r^2*H (Φ y)-r^2*H (Φ z)| ≤ 16*E*(8/r*dist y z)^α := by
    have sub : halfRing r₁ r₂ ⊆ tailPlane D.a ρ := fun y hy => ⟨hy.1,l.trans hy.2.1,hy.2.2.trans l'⟩
    have v := ring_values hν hH L (h := D.collar ρ d) hα hR h₁ h₁₂ h₂ (by linarith) sf bf ef
      (L.continuous.comp_continuousOn (cont.mono sub)) (fun y hy => (mem y (sub hy)).1)
      (fun y hy => by
        have := nh y hy.1.le (l.trans_lt hy.2.1) (hy.2.2.trans_le l')
        have e : 𝓝[halfPlane] y = 𝓝 y := nhdsWithin_eq_nhds.mpr (mem_of_superset
          ((isOpen_lt continuous_const continuous_fst).mem_nhds hy.1) fun z (hz : (0:ℝ) < z.1) => (show (0:ℝ) ≤ z.1 from hz.le))
        rwa [e] at this)
    have q : (r/R)^2 ≤ 16 := by
      have : r/R ≤ 4 := (div_le_iff₀ hR).mpr rR
      calc (r/R)^2 ≤ 4^2 := pow_le_pow_left₀ (by positivity) this 2
        _ = 16 := by norm_num
    have e (t : ℝ) : r^2*t = (r/R)^2*(R^2*t) := by field_simp
    intro y hy
    obtain ⟨v₁,v₂⟩ := v y hy
    refine ⟨?_,fun z hz => ?_⟩
    · rw [e,abs_mul,abs_of_nonneg (sq_nonneg (r/R))]
      exact mul_le_mul q v₁ (abs_nonneg _) (by norm_num)
    · rw [e,e (H (Φ z)),← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (r/R)),mul_assoc 16]
      refine mul_le_mul q ((v₂ z hz).trans (mul_le_mul_of_nonneg_left ?_ E0)) (abs_nonneg _) (by norm_num)
      refine Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right ?_ dist_nonneg) hα.le
      rw [div_le_div_iff₀ hR r0]
      linarith
  obtain ⟨f,ef,bf⟩ := rings.tail
  obtain ⟨g,sg,bg,eg⟩ := rings.inner
  obtain ⟨g',sg',bg',eg'⟩ := rings.outer
  have inR (y : Plane) (r₁ r₂ : ℝ) (hy : y ∈ openRing r₁ r₂) (h₁ : ρ ≤ r₁) (h₂ : r₂ ≤ 4*ρ) :
      planeC y ∈ BridgeTail.ringP true ρ :=
    ⟨by rw [planeC_norm]; linarith [hy.2.1],by rw [planeC_norm]; linarith [hy.2.2],fun _ => by
      rw [planeC_apply]; exact hy.1⟩
  let u : Plane → ℝ := fun y => r^2*H (Φ y)
  have P₁ : ∀ y ∈ S, flatRadius y ≤ ρ → |u y| ≤ 16*E ∧ ∀ z ∈ S, flatRadius z ≤ ρ →
      |u y-u z| ≤ 16*E*(8/r*dist y z)^α := by
    intro y hy hyρ
    have k := (fS y hy).1
    have m₁ : r/2 < min ρ (2*r) := lt_min (by linarith) (by linarith)
    have t := ring f (r/2) (r/2) (min ρ (2*r)) (by positivity) le_rfl m₁
      ((min_le_right _ _).trans (by linarith)) (by linarith) ((min_le_left _ _).trans (by linarith)) (by linarith)
      (bf (r/2) (by linarith) (by linarith)).1.smooth (bf (r/2) (by linarith) (by linarith)).2
      (fun z hz => ef z hz.1.le (by linarith [hz.2.1]) (hz.2.2.le.trans (min_le_left _ _)))
    have i (z : Plane) (hz : z ∈ S) (h : flatRadius z ≤ ρ) : z ∈ halfRing (r/2) (min ρ (2*r)) :=
      ⟨hz.1,by linarith [(fS z hz).1],le_min h (by linarith [(fS z hz).2])⟩
    obtain ⟨t₁,t₂⟩ := t y (i y hy hyρ)
    exact ⟨t₁,fun z hz h => t₂ z (i z hz h)⟩
  have P₂ : ∀ y ∈ S, ρ ≤ flatRadius y → flatRadius y ≤ 5/2*ρ → |u y| ≤ 16*E ∧
      ∀ z ∈ S, ρ ≤ flatRadius z → flatRadius z ≤ 5/2*ρ → |u y-u z| ≤ 16*E*(8/r*dist y z)^α := by
    intro y hy k₁ k₂
    obtain ⟨t₁,t₂⟩ := ring g ρ ρ (5/2*ρ) hρ le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) sg.smooth bg (fun z hz => eg z (inR z _ _ hz le_rfl (by linarith)) (by linarith [hz.2.2]))
      y ⟨hy.1,k₁,k₂⟩
    exact ⟨t₁,fun z hz h h' => t₂ z ⟨hz.1,h,h'⟩⟩
  have P₃ : ∀ y ∈ S, 5/2*ρ ≤ flatRadius y → |u y| ≤ 16*E ∧
      ∀ z ∈ S, 5/2*ρ ≤ flatRadius z → |u y-u z| ≤ 16*E*(8/r*dist y z)^α := by
    intro y hy k
    obtain ⟨t₁,t₂⟩ := ring g' ρ (5/2*ρ) (15/4*ρ) hρ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) sg'.smooth bg'
      (fun z hz => eg' z (inR z _ _ hz (by linarith) (by linarith)) (by linarith [hz.2.1]))
      y ⟨hy.1,k,by linarith [(fS y hy).2]⟩
    exact ⟨t₁,fun z hz h => t₂ z ⟨hz.1,h,by linarith [(fS z hz).2]⟩⟩
  have u0 : ∀ y ∈ S, |u y| ≤ 48*E := by
    intro y hy
    have : |u y| ≤ 16*E := by
      rcases le_total (flatRadius y) ρ with h | h
      · exact (P₁ y hy h).1
      rcases le_total (flatRadius y) (5/2*ρ) with h' | h'
      · exact (P₂ y hy h h').1
      · exact (P₃ y hy h').1
    linarith
  have ul := three_strips vS flatRadius_continuous (u := u) (b₁ := ρ) (b₂ := 5/2*ρ) (E := 16*E) (c := 8/r)
    (by linarith) hα (by positivity) (by linarith) (fun y hy z hz h h' => (P₁ y hy h).2 z hz h')
    (fun y hy z hz h₁ h₂ h₃ h₄ => (P₂ y hy h₁ h₂).2 z hz h₃ h₄) (fun y hy z hz h h' => (P₃ y hy h).2 z hz h')
  have c0 : 0 < c := by linarith
  have up (y : Plane) (hy : y ∈ S) : 0 ≤ s (Φ y) ∧ s (Φ y) ≤ 2*c*r := by
    obtain ⟨h₁,h₂,_⟩ := sb y (tS y hy)
    have h₃ := (fS y hy).2
    refine ⟨(div_nonneg (Real.sqrt_nonneg _) c0.le).trans h₁,h₂.trans ?_⟩
    calc c*flatRadius y ≤ c*(2*r) := mul_le_mul_of_nonneg_left (by linarith) c0.le
      _ = 2*c*r := by ring
  obtain ⟨w₁,w₂⟩ := scale_product (S := S) (u := u) (s := fun y => s (Φ y)) (x := x) (c := 2*c) (A := 48*E)
    (α := α) r0 (by linarith) hΛ (by linarith) hα hα1 dS xS up (fun y hy => sl x (tS x xS) y (tS y hy)) u0
    (fun y hy => (ul x xS y hy).trans (le_of_eq (by ring)))
  have ev (y : Plane) : (s (Φ y)/r)^2*u y = s (Φ y)^2*H (Φ y) := by
    change (s (Φ y)/r)^2*(r^2*H (Φ y)) = _
    field_simp
  have sx0 : 0 < s (Φ x) := lt_of_lt_of_le (div_pos r0 c0) (sb x (tS x xS)).1
  have x1 (y : Plane) (hy : y ∈ S) : y.1 < 1 := by
    have : y.1 ≤ flatRadius y := (le_abs_self _).trans (Real.abs_le_sqrt (by
      unfold articlePregluingRadiusSq; linarith [sq_nonneg y.2]))
    linarith [(tS y hy).2.2]
  have hB : 0 ≤ K*(48*E) := by positivity
  have res := patch_bound (M := M) (Φ := Φ) (D := halfPlane) (x := x) (r := r/32) (m := m) (R := s (Φ x))
    (L := N) (α := α) (κ := 1/(2*N)) (B := K*(48*E)) (q := fun X => s X^2*H X) cH hx (by positivity) hm sx0 N1
    (by
      have e : N*(m*(r/32)) = 2*c*r+m*r/32 := by unfold N; field_simp
      have : 0 ≤ m*r/32 := by positivity
      rw [e]; linarith [(up x xS).2]) κN (by positivity) hα hα1 hB
    (L.continuous.comp_continuousOn (cont.mono tS))
    (fun y hy => by
      change _ ≤ ‖L (collarGraph D ρ d x)-L (collarGraph D ρ d y)‖
      rw [← map_sub,L.norm_map]
      exact chord _ x y (x1 x xS) (x1 y hy) (mem x (tS x xS)).2 (mem y (tS y hy)).2)
    (fun y hy => by
      have hy' : y ∈ S := ⟨hy.1,ball_subset_closedBall hy.2⟩
      exact (nh y hy.1 (by linarith [(fS y hy').1]) (by linarith [(fS y hy').2])).ge)
    (by have := w₁; rw [ev] at this; exact this)
    (fun y hy => by have := w₂ y hy; rw [ev,ev] at this; exact this)
  have fin := om res sx0 (sb x (tS x xS)).2.2 (by
    rw [div_le_one (by linarith)]; linarith) hα hα1
  rw [show C₀*(N*(K*48))*E = C₀*(N*(K*(48*E))) by ring]
  exact fin

end SteklovLean.Realization.Finite.StackOuter
