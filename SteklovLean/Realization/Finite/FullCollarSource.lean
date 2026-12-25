module

public import SteklovLean.Realization.Finite.FullBridgeModel
public import SteklovLean.Realization.Finite.FullGraphChart
public import SteklovLean.Realization.Finite.FullScaleLipschitz

@[expose] public section

/-!
# The scaled bound on the collars of a full bridge

The three ring estimates of one side of a full bridge (`FullCollarRings`) give the bound of `Ω 𝔯² H` in the scaled norm
of the surface at the points of radius between `2 lo` and `7ρ/2`, where `lo` is the radius from which the tail estimate
holds. This is the counterpart of `collar_source` for whole annuli.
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

/-- The ring data of one side: the forced tail from the radius `lo` on, the inner and the outer annulus. -/
structure FullCollarRings (D : FullBridge) (ρ d lo α E : ℝ) : Prop where
  tail : ∃ f : ℂ → ℝ, (∀ y : Plane, lo ≤ flatRadius y → flatRadius y ≤ ρ → D.f d y = f (planeC y)) ∧
    ∀ R, lo ≤ R → R ≤ ρ → BridgeTail.ringJet false R f ∧
      BridgeTail.RingBound false α R E (fun x => R^2*BridgeTail.graphCurv false f x)
  inner : ∃ g : ℂ → ℝ, BridgeTail.ringJet false ρ g ∧
    BridgeTail.RingBound false α ρ E (fun x => ρ^2*BridgeTail.graphCurv false g x) ∧
    ∀ y, planeC y ∈ BridgeTail.ringP false ρ → flatRadius y ≤ 3*ρ → D.f d y = g (planeC y)
  outer : ∃ g : ℂ → ℝ, BridgeTail.ringJet false ρ g ∧
    BridgeTail.RingBound false α ρ E (fun x => ρ^2*BridgeTail.graphCurv false g x) ∧
    ∀ y, planeC y ∈ BridgeTail.ringP false ρ → 2*ρ ≤ flatRadius y → D.f d y = g (planeC y)

/-- **The source on the collars of a full bridge.** -/
theorem full_collar_source {α c Λ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hc : 1 ≤ c) (hΛ : 0 ≤ Λ) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
      {H s : ExteriorAmbient → ℝ}, unitNormalOn M ν → (∀ X ∈ M, curvatureAt M (ν X) X (H X)) →
      ∀ (p : ExteriorAmbient) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (D : FullBridge) (ρ d lo E : ℝ),
      0 < ρ → 4*ρ < 1 → 0 < lo → lo ≤ ρ → D.a*(Real.cosh 1+1) < lo → FullCollarRings D ρ d lo α E →
      ContinuousOn (fun y => p+L (flatGraph (D.f d) y)) (tailAnnulus D.a ρ) →
      (∀ y ∈ tailAnnulus D.a ρ, p+L (flatGraph (D.f d) y) ∈ M) →
      (∀ y : Plane, D.a*(Real.cosh 1+1) < flatRadius y → flatRadius y < 4*ρ →
        map (fun y => p+L (flatGraph (D.f d) y)) (𝓝 y) = 𝓝[M] (p+L (flatGraph (D.f d) y))) →
      (∀ y ∈ tailAnnulus D.a ρ, flatRadius y/c ≤ s (p+L (flatGraph (D.f d) y)) ∧
        s (p+L (flatGraph (D.f d) y)) ≤ c*flatRadius y ∧ s (p+L (flatGraph (D.f d) y)) ≤ 1) →
      (∀ y ∈ tailAnnulus D.a ρ, ∀ z ∈ tailAnnulus D.a ρ,
        |s (p+L (flatGraph (D.f d) y))-s (p+L (flatGraph (D.f d) z))| ≤ Λ*dist y z) →
      ∀ x : Plane, 2*lo ≤ flatRadius x → flatRadius x ≤ 7/2*ρ →
        sourceBoundAt M (s (p+L (flatGraph (D.f d) x))) α κ (C*E) (fun X => Ω X*(s X^2*H X))
          (p+L (flatGraph (D.f d) x)) := by
  obtain ⟨m,m1,hm⟩ : ∃ m : ℝ, m = 1 ∧ 0 < m := ⟨1,rfl,one_pos⟩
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
  intro M ν H s hν hH p L D ρ d lo E hρ hρ1 hlo loρ hlo' rings cont mem nh sb sl x x₁ x₂
  set r := flatRadius x with hr
  have r0 : 0 < r := by linarith
  let Φ : Plane → ExteriorAmbient := fun y => p+L (flatGraph (D.f d) y)
  let S : Set Plane := univ ∩ closedBall x (r/32)
  have vS : Convex ℝ S := convex_univ.inter (convex_closedBall _ _)
  have xS : x ∈ S := ⟨mem_univ x,mem_closedBall_self (by positivity)⟩
  have dS (y : Plane) (hy : y ∈ S) : dist x y ≤ r/32 := mem_closedBall'.mp hy.2
  have fS (y : Plane) (hy : y ∈ S) : 15/16*r ≤ flatRadius y ∧ flatRadius y ≤ 17/16*r := by
    have h₁ := abs_le.mp (flatRadius_dist x y)
    have h₂ := dS y hy
    constructor <;> linarith [h₁.1,h₁.2]
  have tS (y : Plane) (hy : y ∈ S) : y ∈ tailAnnulus D.a ρ := ⟨by linarith [(fS y hy).1],by linarith [(fS y hy).2]⟩
  have E0 : 0 ≤ E := by
    obtain ⟨g,_,b,_⟩ := rings.inner
    have : planeC (2*ρ,0) ∈ BridgeTail.ringP false ρ := by
      have e : flatRadius (2*ρ,0) = 2*ρ := by
        unfold flatRadius articlePregluingRadiusSq
        rw [show (2*ρ)^2+(0:ℝ)^2 = (2*ρ)^2 by ring,Real.sqrt_sq (by positivity)]
      exact ⟨by rw [planeC_norm,e]; linarith,by rw [planeC_norm,e]; linarith,
        fun h => by simp at h⟩
    exact (abs_nonneg _).trans (b _ this).1
  -- one ring
  have ring (f : ℂ → ℝ) (R r₁ r₂ : ℝ) (hR : 0 < R) (h₁ : R ≤ r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ 4*R)
      (l : D.a*(Real.cosh 1+1) ≤ r₁) (l' : r₂ ≤ 4*ρ) (rR : r ≤ 4*R)
      (sf : ContDiffOn ℝ ∞ f (BridgeTail.ringP false R))
      (bf : BridgeTail.RingBound false α R E (fun x => R^2*BridgeTail.graphCurv false f x))
      (ef : ∀ y ∈ openFullRing r₁ r₂, D.f d y = f (planeC y)) :
      ∀ y ∈ fullRing r₁ r₂, |r^2*H (Φ y)| ≤ 16*E ∧ ∀ z ∈ fullRing r₁ r₂,
        |r^2*H (Φ y)-r^2*H (Φ z)| ≤ 16*E*(8/r*dist y z)^α := by
    have sub : fullRing r₁ r₂ ⊆ tailAnnulus D.a ρ := fun y hy => ⟨l.trans hy.1,hy.2.trans l'⟩
    have v := full_ring_values hν hH p L (h := D.f d) hα hR h₁ h₁₂ h₂ sf bf ef
      (cont.mono sub) (fun y hy => mem y (sub hy))
      (fun y hy => nh y (l.trans_lt hy.1) (hy.2.trans_le l'))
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
  have inR (y : Plane) (r₁ r₂ : ℝ) (hy : y ∈ openFullRing r₁ r₂) (h₁ : ρ ≤ r₁) (h₂ : r₂ ≤ 4*ρ) :
      planeC y ∈ BridgeTail.ringP false ρ :=
    ⟨by rw [planeC_norm]; linarith [hy.1],by rw [planeC_norm]; linarith [hy.2],fun h => by simp at h⟩
  let u : Plane → ℝ := fun y => r^2*H (Φ y)
  have P₁ : ∀ y ∈ S, flatRadius y ≤ ρ → |u y| ≤ 16*E ∧ ∀ z ∈ S, flatRadius z ≤ ρ →
      |u y-u z| ≤ 16*E*(8/r*dist y z)^α := by
    intro y hy hyρ
    have k := (fS y hy).1
    have m₁ : r/2 < min ρ (2*r) := lt_min (by linarith) (by linarith)
    have t := ring f (r/2) (r/2) (min ρ (2*r)) (by positivity) le_rfl m₁
      ((min_le_right _ _).trans (by linarith)) (by linarith) ((min_le_left _ _).trans (by linarith)) (by linarith)
      (bf (r/2) (by linarith) (by linarith)).1.smooth (bf (r/2) (by linarith) (by linarith)).2
      (fun z hz => ef z (by linarith [hz.1]) (hz.2.le.trans (min_le_left _ _)))
    have i (z : Plane) (hz : z ∈ S) (h : flatRadius z ≤ ρ) : z ∈ fullRing (r/2) (min ρ (2*r)) :=
      ⟨by linarith [(fS z hz).1],le_min h (by linarith [(fS z hz).2])⟩
    obtain ⟨t₁,t₂⟩ := t y (i y hy hyρ)
    exact ⟨t₁,fun z hz h => t₂ z (i z hz h)⟩
  have P₂ : ∀ y ∈ S, ρ ≤ flatRadius y → flatRadius y ≤ 5/2*ρ → |u y| ≤ 16*E ∧
      ∀ z ∈ S, ρ ≤ flatRadius z → flatRadius z ≤ 5/2*ρ → |u y-u z| ≤ 16*E*(8/r*dist y z)^α := by
    intro y hy k₁ k₂
    obtain ⟨t₁,t₂⟩ := ring g ρ ρ (5/2*ρ) hρ le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) sg.smooth bg (fun z hz => eg z (inR z _ _ hz le_rfl (by linarith)) (by linarith [hz.2]))
      y ⟨k₁,k₂⟩
    exact ⟨t₁,fun z hz h h' => t₂ z ⟨h,h'⟩⟩
  have P₃ : ∀ y ∈ S, 5/2*ρ ≤ flatRadius y → |u y| ≤ 16*E ∧
      ∀ z ∈ S, 5/2*ρ ≤ flatRadius z → |u y-u z| ≤ 16*E*(8/r*dist y z)^α := by
    intro y hy k
    obtain ⟨t₁,t₂⟩ := ring g' ρ (5/2*ρ) (15/4*ρ) hρ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) sg'.smooth bg'
      (fun z hz => eg' z (inR z _ _ hz (by linarith) (by linarith)) (by linarith [hz.1]))
      y ⟨k,by linarith [(fS y hy).2]⟩
    exact ⟨t₁,fun z hz h => t₂ z ⟨h,by linarith [(fS z hz).2]⟩⟩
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
  have hB : 0 ≤ K*(48*E) := by positivity
  have res := patch_bound (M := M) (Φ := Φ) (D := univ) (x := x) (r := r/32) (m := m) (R := s (Φ x))
    (L := N) (α := α) (κ := 1/(2*N)) (B := K*(48*E)) (q := fun X => s X^2*H X) isClosed_univ (mem_univ x) (by positivity) hm sx0 N1
    (by
      have e : N*(m*(r/32)) = 2*c*r+m*r/32 := by unfold N; field_simp
      have : 0 ≤ m*r/32 := by positivity
      rw [e]; linarith [(up x xS).2]) κN (by positivity) hα hα1 hB
    (cont.mono tS)
    (fun y hy => by
      change m*dist x y ≤ ‖p+L (flatGraph (D.f d) x)-(p+L (flatGraph (D.f d) y))‖
      rw [m1,add_sub_add_left_eq_sub,← map_sub,L.norm_map,one_mul]
      exact flat_chord _ x y)
    (fun y hy => by
      have hy' : y ∈ S := ⟨hy.1,ball_subset_closedBall hy.2⟩
      rw [nhdsWithin_univ]
      exact (nh y (by linarith [(fS y hy').1]) (by linarith [(fS y hy').2])).ge)
    (by have := w₁; rw [ev] at this; exact this)
    (fun y hy => by have := w₂ y hy; rw [ev,ev] at this; exact this)
  have fin := om res sx0 (sb x (tS x xS)).2.2 (by
    rw [div_le_one (by linarith)]; linarith) hα hα1
  rw [show C₀*(N*(K*48))*E = C₀*(N*(K*(48*E))) by ring]
  exact fin

end SteklovLean.Realization.Finite.StackOuter
