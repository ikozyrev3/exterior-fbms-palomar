module

public import SteklovLean.Realization.Finite.StackSeamMap

@[expose] public section

/-!
# The source norm at the seam

At the points with `7ρ/2 ≤ |y| ≤ 41ρ/10` the patch of the surface lies in the image of `seamMap`. The values from the
outer matching annulus and from the sheet give the bound of `Ω R² H` in the scaled Hölder norm.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The source bound in one chart in which the scale is the horizontal radius. -/
theorem radius_source {α m c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hm : 0 < m) (hc : 1 ≤ c) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ {D : Set Plane}, IsClosed D →
      ∀ {M : Set ExteriorAmbient} {H R : ExteriorAmbient → ℝ}
      {Φ : Plane → ExteriorAmbient} {ρ E : ℝ} {x : Plane}, 0 < ρ → 0 ≤ E → x ∈ D →
      ρ ≤ flatRadius x → flatRadius x ≤ 5*ρ → flatRadius x ≤ 1 →
      let S := D ∩ closedBall x (flatRadius x/32)
      ContinuousOn Φ S → (∀ y ∈ S, m*dist x y ≤ ‖Φ x-Φ y‖) →
      (∀ y ∈ S, 𝓝[M] (Φ y) ≤ map Φ (𝓝[D] y)) → (∀ y ∈ S, R (Φ y) = flatRadius y) →
      (∀ y ∈ S, |ρ^2*H (Φ y)| ≤ E) →
      (∀ y ∈ S, |ρ^2*H (Φ x)-ρ^2*H (Φ y)| ≤ E*(c/ρ*dist x y)^α) →
      sourceBoundAt M (R (Φ x)) α κ (C*E) (fun X => Ω X*(R X^2*H X)) (Φ x) := by
  obtain ⟨C₀,hC₀,om⟩ := source_omega
  let N := 32/m+1
  have N1 : 1 ≤ N := by
    have : 0 ≤ 32/m := by positivity
    linarith
  have κN : 1/(2*N)*N < 1 := by
    have : N ≠ 0 := by linarith
    have : 1/(2*N)*N = 1/2 := by field_simp
    rw [this]; norm_num
  let K : ℝ := 2^2+2*2*2
  refine ⟨C₀*(N*(K*(25*c))),1/(2*N),by positivity,by positivity,by
    rw [div_le_one (by linarith)]; linarith,?_⟩
  intro D cH M H R Φ ρ E x hρ hE hx x₁ x₂ x₃ S cont chord nh rad v₁ v₂
  set r := flatRadius x with hr
  have r0 : 0 < r := by linarith
  have xS : x ∈ S := ⟨hx,mem_closedBall_self (by positivity)⟩
  have dS (y : Plane) (hy : y ∈ S) : dist x y ≤ r/32 := mem_closedBall'.mp hy.2
  let u : Plane → ℝ := fun y => r^2*H (Φ y)
  have q : (r/ρ)^2 ≤ 25 := by
    have : r/ρ ≤ 5 := (div_le_iff₀ hρ).mpr x₂
    calc (r/ρ)^2 ≤ 5^2 := pow_le_pow_left₀ (by positivity) this 2
      _ = 25 := by norm_num
  have e (t : ℝ) : r^2*t = (r/ρ)^2*(ρ^2*t) := by field_simp
  have u₀ : ∀ y ∈ S, |u y| ≤ 25*c*E := by
    intro y hy
    change |r^2*H (Φ y)| ≤ _
    rw [e,abs_mul,abs_of_nonneg (sq_nonneg (r/ρ))]
    refine (mul_le_mul q (v₁ y hy) (abs_nonneg _) (by norm_num)).trans ?_
    have : 25*E*1 ≤ 25*E*c := mul_le_mul_of_nonneg_left hc (by positivity)
    linarith
  have u₁ : ∀ y ∈ S, |u x-u y| ≤ 25*c*E*(8/r*dist x y)^α := by
    intro y hy
    change |r^2*H (Φ x)-r^2*H (Φ y)| ≤ _
    rw [e,e (H (Φ y)),← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (r/ρ))]
    refine (mul_le_mul q (v₂ y hy) (abs_nonneg _) (by norm_num)).trans ?_
    have h₁ : c/ρ*dist x y ≤ c*(8/r*dist x y) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
      rw [← mul_div_assoc,div_le_div_iff₀ hρ r0]
      have : c*r ≤ c*(5*ρ) := mul_le_mul_of_nonneg_left x₂ (by linarith)
      have : 0 ≤ c*ρ := by positivity
      linarith
    have h₂ : (c/ρ*dist x y)^α ≤ c*(8/r*dist x y)^α := by
      refine (Real.rpow_le_rpow (by positivity) h₁ hα.le).trans ?_
      rw [Real.mul_rpow (by linarith) (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc c^α ≤ c^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hc hα1.le
        _ = c := Real.rpow_one c
    calc 25*(E*(c/ρ*dist x y)^α) ≤ 25*(E*(c*(8/r*dist x y)^α)) := by gcongr
      _ = _ := by ring
  have fl (y : Plane) (hy : y ∈ S) : |r-flatRadius y| ≤ 2*dist x y := flatRadius_dist x y
  obtain ⟨w₁,w₂⟩ := scale_product (S := S) (u := u) (s := fun y => R (Φ y)) (x := x) (c := 2) (Λ := 2)
    (A := 25*c*E) (α := α) r0 (by norm_num) (by norm_num) (by positivity) hα hα1 dS xS
    (fun y hy => by
      have h₁ := (abs_le.mp (fl y hy)).1
      have h₂ := dS y hy
      change 0 ≤ R (Φ y) ∧ R (Φ y) ≤ _
      rw [rad y hy]
      exact ⟨Real.sqrt_nonneg _,by linarith⟩)
    (fun y hy => by
      change |R (Φ x)-R (Φ y)| ≤ _
      rw [rad x xS,rad y hy]; exact fl y hy) u₀ u₁
  have ev (y : Plane) : (R (Φ y)/r)^2*u y = R (Φ y)^2*H (Φ y) := by
    change (R (Φ y)/r)^2*(r^2*H (Φ y)) = _
    field_simp
  have ex : R (Φ x) = r := rad x xS
  have res := patch_bound (M := M) (Φ := Φ) (D := D) (x := x) (r := r/32) (m := m) (R := R (Φ x))
    (L := N) (α := α) (κ := 1/(2*N)) (B := K*(25*c*E)) (q := fun X => R X^2*H X) cH hx (by positivity) hm
    (by rw [ex]; exact r0) N1
    (by
      have e : N*(m*(r/32)) = r+m*r/32 := by unfold N; field_simp
      have : 0 ≤ m*r/32 := by positivity
      rw [e,ex]; linarith) κN (by positivity) hα hα1 (by positivity) cont chord
    (fun y hy => nh y ⟨hy.1,ball_subset_closedBall hy.2⟩)
    (by have := w₁; rw [ev] at this; exact this)
    (fun y hy => by have := w₂ y hy; rw [ev,ev] at this; exact this)
  have fin := om res (by rw [ex]; exact r0) (by rw [ex]; exact x₃) (by
    rw [div_le_one (by linarith)]; linarith) hα hα1
  rw [show C₀*(N*(K*(25*c)))*E = C₀*(N*(K*(25*c*E))) by ring]
  exact fin

/-- **The source at the seam.** -/
theorem seam_source {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ κ ≤ 1 ∧
    ∀ {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ ζ e : ℝ}
      {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ} {j : stackMarks ell N k}
      {g : Plane → stackCylinder}, seamData a o p ell ρ ζ e u D k j g →
      ∀ {R H : ExteriorAmbient → ℝ} {ν : ExteriorAmbient → ExteriorAmbient} {E : ℝ},
        unitNormalOn (stackSurface a o p ell ρ u D) ν →
        (∀ X ∈ stackSurface a o p ell ρ u D, curvatureAt (stackSurface a o p ell ρ u D) (ν X) X (H X)) →
        (∀ y ∈ halfPlane, 3*ρ ≤ flatRadius y → flatRadius y < 9/2*ρ →
          R (seamMap a o p ρ e u D j g y) = flatRadius y) →
        (∃ f : ℂ → ℝ, ContDiffOn ℝ ∞ f (BridgeTail.ringP true ρ) ∧
          BridgeTail.RingBound true α ρ E (fun x => ρ^2*BridgeTail.graphCurv true f x) ∧
          ∀ y, planeC y ∈ BridgeTail.ringP true ρ → 2*ρ ≤ flatRadius y →
            (D j.1.val.val j.2).collar ρ e y = f (planeC y)) →
        (∀ y ∈ seamRing ρ, |ρ^2*H (outerSheet (4/5) (u k) (g y))| ≤ E ∧ ∀ z ∈ seamRing ρ,
          |ρ^2*H (outerSheet (4/5) (u k) (g y))-ρ^2*H (outerSheet (4/5) (u k) (g z))| ≤
            E*(800/ρ*dist y z)^α) →
        ∀ x ∈ halfPlane, 7/2*ρ ≤ flatRadius x → flatRadius x ≤ 41/10*ρ →
          sourceBoundAt (stackSurface a o p ell ρ u D) (R (seamMap a o p ρ e u D j g x)) α κ (C*E)
            (fun X => Ω X*(R X^2*H X)) (seamMap a o p ρ e u D j g x) := by
  obtain ⟨K,hK,lip⟩ := spacePlane_lipschitz
  obtain ⟨C,κ,hC,hκ,hκ1,main⟩ := radius_source (m := 1/(K+1)) (c := 800) hα hα1 (by positivity) (by norm_num)
  refine ⟨C*3,κ,by positivity,hκ,hκ1,?_⟩
  intro N a o p ell ρ ζ e u D k j g T R H ν E hν hH rad out sheet x hx x₁ x₂
  have hρ := T.pos
  have hρ1 := T.small
  let W := stackSurface a o p ell ρ u D
  let Φ := seamMap a o p ρ e u D j g
  let L := stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  let S := halfPlane ∩ closedBall x (flatRadius x/32)
  have fS (y : Plane) (hy : y ∈ S) : 3*ρ ≤ flatRadius y ∧ flatRadius y < 9/2*ρ := by
    have h₁ := abs_le.mp (flatRadius_dist x y)
    have h₂ : dist x y ≤ flatRadius x/32 := mem_closedBall'.mp hy.2
    constructor <;> linarith [h₁.1,h₁.2]
  have vH : Convex ℝ halfPlane := by
    intro y hy z hz p q hp hq _
    change 0 ≤ p*y.1+q*z.1
    exact add_nonneg (mul_nonneg hp hy) (mul_nonneg hq hz)
  have vS : Convex ℝ S := vH.inter (convex_closedBall _ _)
  have xS : x ∈ S := ⟨hx,mem_closedBall_self (by unfold flatRadius; positivity)⟩
  have E0 : 0 ≤ E := by
    have e : flatRadius (4*ρ,0) = 4*ρ := by
      unfold flatRadius articlePregluingRadiusSq
      rw [show (4*ρ)^2+(0:ℝ)^2 = (4*ρ)^2 by ring,Real.sqrt_sq (by positivity)]
    exact (abs_nonneg _).trans (sheet (4*ρ,0) ⟨by change 0 ≤ 4*ρ; positivity,e.ge,by rw [e]; linarith⟩).1
  -- the collar side
  obtain ⟨f,sf,bf,ef⟩ := out
  have sub : halfRing (5/2*ρ) (4*ρ) ⊆ tailPlane (D j.1.val.val j.2).a ρ := fun y hy =>
    ⟨hy.1,by have := T.valid.2.1.2.2.2; linarith [hy.2.1],hy.2.2⟩
  obtain ⟨cont,_,nr,_⟩ := collar_graph T.valid (d := e) (by linarith) T.unit
  have col := ring_values hν hH L (h := (D j.1.val.val j.2).collar ρ e) (f := f) (R := ρ) (E := E) (α := α)
    (r₁ := 5/2*ρ) (r₂ := 4*ρ) hα hρ (by linarith) (by linarith) le_rfl (by linarith) sf bf
    (fun z hz => ef z ⟨by rw [planeC_norm]; linarith [hz.2.1],by rw [planeC_norm]; exact hz.2.2,
      fun _ => by rw [planeC_apply]; exact hz.1⟩ (by linarith [hz.2.1]))
    (L.continuous.comp_continuousOn (cont.mono sub))
    (fun y hy => .inr (mem_iUnion.mpr ⟨⟨_,mark_mem j⟩,mem_iUnion.mpr ⟨j.2,T.patch (sub hy)⟩⟩))
    (fun y hy => by
      have lo : (D j.1.val.val j.2).a*(Real.cosh 1+1) < flatRadius y := by
        have := T.valid.2.1.2.2.2; linarith [hy.2.1]
      have ty := sub (show y ∈ halfRing (5/2*ρ) (4*ρ) from ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩)
      have e₀ : 𝓝[halfPlane] y = 𝓝 y := nhdsWithin_eq_nhds.mpr (mem_of_superset
        ((isOpen_lt continuous_const continuous_fst).mem_nhds hy.1) fun z (hz : (0:ℝ) < z.1) => (show (0:ℝ) ≤ z.1 from hz.le))
      have nb := stack_patch_nhds hρ (by linarith) T.sheets T.patches (mark_mem j) j.2 (T.patch ty) (by
        unfold stackRadius
        rw [show (stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)).symm
          (L (collarGraph (D j.1.val.val j.2) ρ e y)) = collarGraph (D j.1.val.val j.2) ρ e y from
            L.symm_apply_apply _,(plane_collar (by linarith) ty.2.2).1]
        exact hy.2.2.ne)
      have sP : (D j.1.val.val j.2).patch ρ (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) ⊆ W :=
        fun X hX => .inr (mem_iUnion.mpr ⟨⟨_,mark_mem j⟩,mem_iUnion.mpr ⟨j.2,hX⟩⟩)
      have e₂ : 𝓝[W] (L (collarGraph (D j.1.val.val j.2) ρ e y)) =
          𝓝[L '' range ((D j.1.val.val j.2).rectangle ρ)] (L (collarGraph (D j.1.val.val j.2) ρ e y)) :=
        le_antisymm (nhdsWithin_le_iff.mpr nb) (nhdsWithin_mono _ sP)
      have n₁ := nr y hy.1.le lo hy.2.2
      rw [e₀] at n₁
      change map (L ∘ collarGraph (D j.1.val.val j.2) ρ e) (𝓝 y) =
        𝓝[W] (L (collarGraph (D j.1.val.val j.2) ρ e y))
      rw [e₂,← map_map,n₁]
      exact L.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _)
  let w : Plane → ℝ := fun y => ρ^2*H (Φ y)
  have P₁ : ∀ y ∈ S, flatRadius y ≤ 4*ρ → |w y| ≤ E ∧ ∀ z ∈ S, flatRadius z ≤ 4*ρ →
      |w y-w z| ≤ E*(800/ρ*dist y z)^α := by
    intro y hy h
    have i (z : Plane) (hz : z ∈ S) (h : flatRadius z ≤ 4*ρ) : z ∈ halfRing (5/2*ρ) (4*ρ) :=
      ⟨hz.1,by linarith [(fS z hz).1],h⟩
    have ew (z : Plane) (h : flatRadius z ≤ 4*ρ) :
        w z = ρ^2*H (L (chartGraph ((D j.1.val.val j.2).collar ρ e) z)) :=
      congrArg (fun X => ρ^2*H X) (seamMap_collar h)
    obtain ⟨t₁,t₂⟩ := col y (i y hy h)
    refine ⟨by rw [ew y h]; exact t₁,fun z hz h' => ?_⟩
    rw [ew y h,ew z h']
    refine (t₂ z (i z hz h')).trans (mul_le_mul_of_nonneg_left ?_ E0)
    refine Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right ?_ dist_nonneg) hα.le
    exact div_le_div_of_nonneg_right (by norm_num) hρ.le
  have P₂ : ∀ y ∈ S, 4*ρ ≤ flatRadius y → |w y| ≤ E ∧ ∀ z ∈ S, 4*ρ ≤ flatRadius z →
      |w y-w z| ≤ E*(800/ρ*dist y z)^α := by
    intro y hy h
    have i (z : Plane) (hz : z ∈ S) (h : 4*ρ ≤ flatRadius z) : z ∈ seamRing ρ := ⟨hz.1,h,(fS z hz).2.le⟩
    have ew (z : Plane) (hz : z ∈ seamRing ρ) : w z = ρ^2*H (outerSheet (4/5) (u k) (g z)) :=
      congrArg (fun X => ρ^2*H X) (T.sheet hz)
    obtain ⟨t₁,t₂⟩ := sheet y (i y hy h)
    refine ⟨by rw [ew y (i y hy h)]; exact t₁,fun z hz h' => ?_⟩
    rw [ew y (i y hy h),ew z (i z hz h')]
    exact t₂ z (i z hz h')
  have wl := three_strips vS flatRadius_continuous (u := w) (b₁ := 4*ρ) (b₂ := 4*ρ) (E := E) (c := 800/ρ)
    le_rfl hα (by positivity) E0 (fun y hy z hz h h' => (P₁ y hy h).2 z hz h')
    (fun y hy z hz _ h₂ _ h₄ => (P₁ y hy h₂).2 z hz h₄) (fun y hy z hz h h' => (P₂ y hy h).2 z hz h')
  have res := main (isClosed_le continuous_const continuous_fst) (M := W) (H := H) (R := R) (Φ := Φ) (ρ := ρ) (E := 3*E) (x := x) hρ (by positivity) hx
    (by linarith) (by linarith) (by linarith)
    (T.continuousOn.mono fun y hy => ⟨hy.1,(fS y hy).1,(fS y hy).2.le⟩)
    (fun y hy => by
      obtain ⟨a₁,a₂,_⟩ := T.inverse hx (fS x xS).1 (fS x xS).2.le
      obtain ⟨b₁,b₂,_⟩ := T.inverse hy.1 (fS y hy).1 (fS y hy).2.le
      have h := lip _ _ _ _ _ (a₂.trans (by norm_num)) (b₂.trans (by norm_num))
      rw [a₁,b₁] at h
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
      change _ ≤ K*‖Φ x-Φ y‖ at h
      linarith [norm_nonneg (Φ x-Φ y)])
    (fun y hy => T.nhds hy.1 (fS y hy).1 (fS y hy).2)
    (fun y hy => rad y hy.1 (fS y hy).1 (fS y hy).2)
    (fun y hy => by
      have : |w y| ≤ E := by
        rcases le_total (flatRadius y) (4*ρ) with h | h
        · exact (P₁ y hy h).1
        · exact (P₂ y hy h).1
      exact this.trans (by linarith))
    (fun y hy => wl x xS y hy)
  rw [mul_assoc]
  exact res

end SteklovLean.Realization.Finite.StackOuter
