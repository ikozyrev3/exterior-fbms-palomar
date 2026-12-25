module

public import SteklovLean.Realization.Assembly.ChartHomeo
public import SteklovLean.Realization.Assembly.GraphRegularity

@[expose] public section

/-!
# The surface as a graph in a conformal chart

`Θ` is a conformal chart of the space with `Θ(0) = X`, whose third axis is the normal of the surface at `X`. Then the surface is near `X` the
image under `Θ` of the graph of a `C²` function on a neighbourhood of `0` in the plane or in the half plane.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function
open scoped Manifold ContDiff RealInnerProductSpace NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

/-- The point over `w` at the height `t`. -/
def lift3 (w : Plane) (t : ℝ) : E3 := w.1 • EuclideanSpace.single 0 1+w.2 • EuclideanSpace.single 1 1+t • EuclideanSpace.single 2 1

@[simp] theorem lift3_0 (w : Plane) (t : ℝ) : lift3 w t 0 = w.1 := by simp [lift3]
@[simp] theorem lift3_1 (w : Plane) (t : ℝ) : lift3 w t 1 = w.2 := by simp [lift3]
@[simp] theorem lift3_2 (w : Plane) (t : ℝ) : lift3 w t 2 = t := by simp [lift3]

theorem lift3_eta (Y : E3) : lift3 (Y 0,Y 1) (Y 2) = Y := by ext i; fin_cases i <;> simp

theorem lift3_inner (w w' : Plane) (t t' : ℝ) : ⟪lift3 w t,lift3 w' t'⟫ = w.1*w'.1+w.2*w'.2+t*t' := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]; ring

theorem lift3_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {f : E → Plane} {t : E → ℝ} {s : Set E} {x : E}
    (hf : ContDiffWithinAt ℝ n f s x) (ht : ContDiffWithinAt ℝ n t s x) : ContDiffWithinAt ℝ n (fun x => lift3 (f x) (t x)) s x :=
  ((hf.fst.smul contDiffWithinAt_const).add (hf.snd.smul contDiffWithinAt_const)).add (ht.smul contDiffWithinAt_const)

/-- A conformal chart of the space on a ball around `0`, with the factor `μ`. The second derivative is that of a conformal map with the
gradient field `γ`. -/
structure confChart (Θ : E3 → E3) (μ : E3 → ℝ) (γ : E3 → E3) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  smooth : ContDiffOn ℝ ∞ Θ (ball 0 ρ)
  factor : ∀ Y ∈ ball (0:E3) ρ, 0 < μ Y
  conf : ∀ Y ∈ ball (0:E3) ρ, ∀ u v, ⟪fderiv ℝ Θ Y u,fderiv ℝ Θ Y v⟫ = μ Y*⟪u,v⟫
  second : ∀ Y ∈ ball (0:E3) ρ, ∀ a b n, ⟪n,a⟫ = 0 → ⟪n,b⟫ = 0 →
    ⟪fderiv ℝ Θ Y n,fderiv ℝ (fderiv ℝ Θ) Y a b⟫ = -(μ Y*⟪a,b⟫)*⟪γ Y,n⟫
  field : ContDiff ℝ ∞ γ

theorem confChart.inj {Θ : E3 → E3} {μ : E3 → ℝ} {γ : E3 → E3} {ρ : ℝ} (h : confChart Θ μ γ ρ) {Y : E3} (hY : Y ∈ ball (0:E3) ρ) :
    Injective (fderiv ℝ Θ Y) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have := h.conf Y hY v v
  rw [hv,inner_zero_left,eq_comm,mul_eq_zero] at this
  exact inner_self_eq_zero.mp (this.resolve_left (h.factor Y hY).ne')

/-- A smooth local inverse of a conformal chart. -/
theorem confChart.inverse {Θ : E3 → E3} {μ : E3 → ℝ} {γ : E3 → E3} {ρ : ℝ} (h : confChart Θ μ γ ρ) : ∃ Ω : E3 → E3, Ω (Θ 0) = 0 ∧
    (∀ᶠ Y in 𝓝 0, Ω (Θ Y) = Y) ∧ (∀ᶠ Z in 𝓝 (Θ 0), Θ (Ω Z) = Z) ∧ ∀ᶠ Z in 𝓝 (Θ 0), ContDiffAt ℝ ∞ Ω Z :=
  smooth_local_inverse isOpen_ball h.smooth (mem_ball_self h.pos)
    (L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ Θ 0).toLinearMap (h.inj (mem_ball_self h.pos))).toContinuousLinearEquiv)
    (ContinuousLinearMap.ext fun v => rfl)

/-- **The inverse of a `C²` map** on a set with unique derivatives. -/
theorem inverse_c2 {U W : Set Plane} {Q f : Plane → Plane} (hU : UniqueDiffOn ℝ U) (hW : UniqueDiffOn ℝ W) (sQ : ContDiffOn ℝ 2 Q U)
    (dQ : ∀ x ∈ U, fderivWithin ℝ Q U x ∈ range ((↑) : (Plane ≃L[ℝ] Plane) → Plane →L[ℝ] Plane)) (cf : ContinuousOn f W) (mf : MapsTo f W U)
    (hf : ∀ p ∈ W, Q (f p) = p) : ContDiffOn ℝ 2 f W := by
  let I : (Plane →L[ℝ] Plane) → Plane →L[ℝ] Plane := ContinuousLinearMap.inverse
  have d (p) (hp : p ∈ W) : HasFDerivWithinAt f (I (fderivWithin ℝ Q U (f p))) W p := by
    obtain ⟨L,hL⟩ := dQ _ (mf hp)
    have h1 : HasFDerivWithinAt Q (L : Plane →L[ℝ] Plane) U (f p) := by
      rw [hL]; exact (sQ.differentiableOn (by norm_num) _ (mf hp)).hasFDerivWithinAt
    have h2 : Tendsto f (𝓝[W] p) (𝓝[U] (f p)) := (cf p hp).tendsto_nhdsWithin mf
    have h3 := HasFDerivWithinAt.of_local_left_inverse h2 h1 hp (eventually_mem_nhdsWithin.mono hf)
    rw [← hL]
    simp only [I,ContinuousLinearMap.inverse_equiv]
    exact h3
  have s1 : ContDiffOn ℝ 1 (fderivWithin ℝ Q U) U := sQ.fderivWithin hU (by norm_num)
  have step (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ 1) (h : ContDiffOn ℝ n f W) : ContDiffOn ℝ (n+1) f W := by
    refine contDiffOn_succ_of_fderivWithin (fun p hp => (d p hp).differentiableWithinAt) (fun h => absurd h (by simp)) ?_
    have h1 : ContDiffOn ℝ n (fun p => fderivWithin ℝ Q U (f p)) W := (s1.of_le hn).comp h mf
    have h2 : ContDiffOn ℝ n (fun p => I (fderivWithin ℝ Q U (f p))) W := fun p hp => by
      obtain ⟨L,hL⟩ := dQ _ (mf hp)
      have c : ContDiffAt ℝ n I (fderivWithin ℝ Q U (f p)) := by rw [← hL]; exact contDiffAt_map_inverse L
      exact c.comp_contDiffWithinAt p (h1 p hp)
    exact h2.congr fun p hp => (d p hp).fderivWithin (hW p hp)
  have a1 := step 0 (by norm_num) (contDiffOn_zero.mpr cf)
  have a2 := step 1 (by norm_num) (a1.of_le (by norm_num))
  exact a2.of_le (by norm_num)

/-- The domain of the graph: the plane at a point off the sphere, the half plane at a point of the sphere. -/
def graphDomain (Θ : E3 → E3) (H : Set Plane) : Prop :=
  H = univ ∧ ‖Θ 0‖ ≠ 1 ∨ H = {w : Plane | 0 ≤ w.1} ∧ ∀ᶠ Y in 𝓝 (0:E3), (‖Θ Y‖ = 1 ↔ Y 0 = 0) ∧ (1 ≤ ‖Θ Y‖ ↔ 0 ≤ Y 0)

theorem graphDomain.zero {Θ : E3 → E3} {H : Set Plane} (h : graphDomain Θ H) : (0:Plane) ∈ H := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
  exacts [mem_univ _,(le_rfl : (0:ℝ) ≤ 0)]

theorem graphDomain.convex {Θ : E3 → E3} {H : Set Plane} (h : graphDomain Θ H) : Convex ℝ H := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
  exacts [convex_univ,convex_halfSpace_ge (ContinuousLinearMap.fst ℝ ℝ ℝ).isLinear 0]

theorem graphDomain.fat {Θ : E3 → E3} {H : Set Plane} (h : graphDomain Θ H) : (interior H).Nonempty := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · simp
  · have s : {w : Plane | 0 < w.1} ⊆ {w : Plane | 0 ≤ w.1} := fun w hw => le_of_lt (show 0 < w.1 from hw)
    exact ⟨(1,0),interior_maximal s (isOpen_lt continuous_const continuous_fst) (show (0:ℝ) < 1 from one_pos)⟩

/-- **The surface is a graph.** -/
theorem graph_over {M : Set E3} {b : ℕ} (rim : surfaceWithRim M b) (clM : IsClosed M) (ext : M ⊆ {X | 1 ≤ ‖X‖}) {Φ : Plane → E3} {D : Set Plane}
    {y : Plane} (h : boundaryChart M Φ D y) {Θ : E3 → E3} {μ : E3 → ℝ} {γ : E3 → E3} {ρ : ℝ} (c : confChart Θ μ γ ρ) (h₀ : Θ 0 = Φ y)
    (nor : ∀ v, ⟪fderiv ℝ Θ 0 (EuclideanSpace.single 2 1),fderivWithin ℝ Φ D y v⟫ = 0) {H : Set Plane} (hH : graphDomain Θ H) :
    ∃ (u : Plane → ℝ) (ε : ℝ), 0 < ε ∧ u 0 = 0 ∧ ContDiffOn ℝ 2 u (ball 0 ε ∩ H) ∧ map (fun w => Θ (lift3 w (u w))) (𝓝[H] 0) = 𝓝[M] (Θ 0) := by
  obtain ⟨Ω,Ω₀,Ω₁,Ω₂,Ω₃⟩ := c.inverse
  have ud := uniqueDiffOn_convex h.convex h.fat
  have uy := ud y h.mem
  let P : E3 → Plane := fun Z => (Ω Z 0,Ω Z 1)
  let q : Plane → Plane := fun z => P (Φ z)
  let t : Plane → ℝ := fun z => Ω (Φ z) 2
  have cΩ : ContDiffAt ℝ ∞ Ω (Φ y) := by rw [← h₀]; exact Ω₃.self_of_nhds
  have sΨ : ContDiffWithinAt ℝ 2 (fun z => Ω (Φ z)) D y := (cΩ.of_le (by simp)).comp_contDiffWithinAt y h.smooth
  have co (i : Fin 3) : ContDiffWithinAt ℝ 2 (fun z => Ω (Φ z) i) D y := (contDiffWithinAt_euclidean.mp sΨ) i
  have sq : ContDiffWithinAt ℝ 2 q D y := (co 0).prodMk (co 1)
  -- the derivative of the projection is injective
  let A := fderivWithin ℝ (fun z => Ω (Φ z)) D y
  have dΨ : HasFDerivWithinAt (fun z => Ω (Φ z)) A D y := (sΨ.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have dq : HasFDerivWithinAt q (((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).comp A).prod ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).comp A)) D y :=
    ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt y dΨ).prodMk
      ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt y dΨ)
  have dΦ := (h.smooth.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have tΦ : Tendsto Φ (𝓝[D] y) (𝓝 (Φ y)) := h.smooth.continuousWithinAt
  have fac (v : Plane) : fderiv ℝ Θ 0 (A v) = fderivWithin ℝ Φ D y v := by
    have dΘ : HasFDerivAt Θ (fderiv ℝ Θ 0) (Ω (Φ y)) := by
      rw [← h₀,Ω₀]
      exact ((c.smooth.contDiffAt (ball_mem_nhds _ c.pos)).differentiableAt (by simp)).hasFDerivAt
    have e₁ := dΘ.comp_hasFDerivWithinAt y dΨ
    have e₂ : HasFDerivWithinAt (Θ ∘ fun z => Ω (Φ z)) (fderivWithin ℝ Φ D y) D y := by
      refine dΦ.congr_of_eventuallyEq ?_ ?_
      · rw [h₀] at Ω₂
        exact tΦ.eventually Ω₂
      · change Θ (Ω (Φ y)) = Φ y
        rw [← h₀,Ω₀]
    exact congrArg (fun T : Plane →L[ℝ] E3 => T v) (uy.eq e₁ e₂)
  have inj : Injective (fderivWithin ℝ q D y) := by
    rw [dq.fderivWithin uy]
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have a₀ : A v 0 = 0 := congrArg Prod.fst hv
    have a₁ : A v 1 = 0 := congrArg Prod.snd hv
    have a₂ : A v 2 = 0 := by
      have := nor v
      rw [← fac,c.conf 0 (mem_ball_self c.pos),mul_eq_zero] at this
      have := this.resolve_left (c.factor 0 (mem_ball_self c.pos)).ne'
      simpa [EuclideanSpace.inner_single_left] using this
    have a : A v = 0 := by ext i; fin_cases i <;> simp [a₀,a₁,a₂]
    exact h.inj (by rw [← fac,a,map_zero,map_zero])
  obtain ⟨g,hg⟩ := homeo_extension h.convex h.fat h.mem (sq.of_le (by norm_num)) inj
  have q₀ : q y = 0 := by simp only [q,P]; rw [← h₀,Ω₀]; rfl
  have g₀ : g y = 0 := by rw [← hg.self_of_nhdsWithin h.mem,q₀]
  -- the topological chart
  let Y : E3 → Plane := fun Z => g.symm (P Z)
  have tc : topChart M Φ Y D y := by
    refine ⟨h.convex,h.fat,h.mem,h.nhds,?_,?_,?_⟩
    · have := h.smooth.eventually (by simp)
      rw [insert_eq_of_mem h.mem] at this
      exact this.mono fun z hz => hz.continuousWithinAt
    · filter_upwards [hg] with z hz
      change g.symm (q z) = z
      rw [hz,g.symm_apply_apply]
    · rw [← h₀]
      filter_upwards [Ω₃] with Z hZ
      have k (i : Fin 3) : ContinuousAt (fun Z => Ω Z i) Z := (contDiffAt_euclidean.mp hZ i).continuousAt
      exact g.symm.continuous.continuousAt.comp ((k 0).prodMk (k 1))
  -- the domain near `y`
  have dom : ∀ᶠ z in 𝓝 y, z ∈ D ↔ g z ∈ H := by
    rcases hH with ⟨rfl,off⟩ | ⟨rfl,hΘ⟩
    · filter_upwards [mem_interior_iff_mem_nhds.mp (tc.interior rim (by rwa [← h₀]))] with z hz
      exact ⟨fun _ => mem_univ _,fun _ => hz⟩
    · have onD : ∀ᶠ z in 𝓝[D] y, (‖Φ z‖ = 1 ↔ (g z).1 = 0) ∧ 0 ≤ (g z).1 := by
        have t₁ : Tendsto (fun z => Ω (Φ z)) (𝓝[D] y) (𝓝 0) := by
          have := sΨ.continuousWithinAt.tendsto
          rwa [← h₀,Ω₀] at this
        rw [h₀] at Ω₂
        filter_upwards [t₁.eventually hΘ,tΦ.eventually Ω₂,hg,tc.tends.eventually self_mem_nhdsWithin] with z k₁ k₂ k₃ k₄
        rw [k₂] at k₁
        rw [← k₃]
        exact ⟨k₁.1,k₁.2.mp (ext k₄)⟩
      refine homeo_halfplane h.convex h.fat h.mem g ?_ (eventually_nhdsWithin_iff.mp (onD.mono fun z hz => hz.2)) ?_
      · obtain ⟨K,s,hs,lip⟩ := (h.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).exists_lipschitzOnWith h.convex
        obtain ⟨Φ',lΦ,eΦ⟩ := lip.extend_finite_dimension
        have cΦ := lΦ.continuous
        have e' : ∀ᶠ z in 𝓝[D] y, Φ z = Φ' z := by filter_upwards [hs] with z hz using eΦ hz
        have ey : Φ y = Φ' y := e'.self_of_nhdsWithin h.mem
        have R := eventually_nhdsWithin_iff.mp tc.right
        have R' := tc.contY
        rw [ey] at R R'
        filter_upwards [(eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp (e'.and (tc.left.and (tc.tends.eventually
          self_mem_nhdsWithin))))),cΦ.continuousAt.eventually R,cΦ.continuousAt.eventually R'] with z k₁ k₂ k₃ hz
        have ne : NeBot (𝓝[D] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
        have k₁ := eventually_nhdsWithin_iff.mpr k₁
        have m : Φ' z ∈ M := clM.mem_of_tendsto (cΦ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (k₁.mono fun w hw => by
          rw [← hw.1]; exact hw.2.2)
        have l₁ : Tendsto (fun w => Y (Φ' w)) (𝓝[D] z) (𝓝 (Y (Φ' z))) :=
          (k₃.tendsto.comp cΦ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have l₂ : Tendsto (fun w => Y (Φ' w)) (𝓝[D] z) (𝓝 z) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (k₁.mono fun w hw => by
            change w = Y (Φ' w)
            rw [← hw.1,hw.2.1])
        rw [← tendsto_nhds_unique l₁ l₂]
        exact (k₂ m).2
      · refine eventually_nhdsWithin_iff.mp ?_
        filter_upwards [onD,tc.near] with z k₁ k₂ p
        exact k₂.interior rim fun e => p.ne' (k₁.1.mp e)
  have sy : g.symm 0 = y := by rw [← g₀,g.symm_apply_apply]
  have ts : Tendsto g.symm (𝓝 0) (𝓝 y) := by have := g.symm.continuous.tendsto 0; rwa [sy] at this
  have mD : ∀ᶠ w in 𝓝 (0:Plane), g.symm w ∈ D ↔ w ∈ H := (ts.eventually dom).mono fun w hw => by rwa [g.apply_symm_apply] at hw
  have flt : map g.symm (𝓝[H] 0) = 𝓝[D] y := by
    refine le_antisymm ?_ ?_
    · refine tendsto_nhdsWithin_iff.mpr ⟨ts.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [mD.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w h₁ h₂ using h₁.mpr h₂
    · have : map g (𝓝[D] y) ≤ 𝓝[H] 0 := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · have := g.continuous.tendsto y
          rw [g₀] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [dom.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w h₁ h₂ using h₁.mp h₂
      calc 𝓝[D] y = map g.symm (map g (𝓝[D] y)) := by rw [map_map,g.symm_comp_self,map_id]
        _ ≤ _ := map_mono this
  -- the height
  let u : Plane → ℝ := fun w => t (g.symm w)
  have eF : (fun w => Θ (lift3 w (u w))) =ᶠ[𝓝[H] 0] Φ ∘ g.symm := by
    have ts' : Tendsto g.symm (𝓝[H] 0) (𝓝[D] y) := flt.le
    rw [h₀] at Ω₂
    filter_upwards [ts'.eventually hg,ts'.eventually (tΦ.eventually Ω₂)] with w h₁ h₂
    have e : (Ω (Φ (g.symm w)) 0,Ω (Φ (g.symm w)) 1) = w := by
      have : q (g.symm w) = w := by rw [h₁,g.apply_symm_apply]
      exact this
    have k := lift3_eta (Ω (Φ (g.symm w)))
    rw [e] at k
    change Θ (lift3 w (Ω (Φ (g.symm w)) 2)) = Φ (g.symm w)
    rw [k]
    exact h₂
  have fm : map (fun w => Θ (lift3 w (u w))) (𝓝[H] 0) = 𝓝[M] (Θ 0) := by
    rw [map_congr eF,← map_map,flt,h.nhds,h₀]
  -- its regularity
  obtain ⟨V,hV,-,sV⟩ := (sq.prodMk (co 2)).contDiffOn (m := 2) le_rfl (by simp)
  have inv : ∀ᶠ z in 𝓝[D] y, fderivWithin ℝ q D z ∈ range ((↑) : (Plane ≃L[ℝ] Plane) → Plane →L[ℝ] Plane) := by
    have k : ContinuousWithinAt (fderivWithin ℝ q D) D y :=
      (sq.fderivWithin_right (m := 0) ud (by norm_num) h.mem).continuousWithinAt
    refine k.eventually (ContinuousLinearEquiv.isOpen.mem_nhds
      ⟨(LinearEquiv.ofInjectiveEndo (fderivWithin ℝ q D y).toLinearMap inj).toContinuousLinearEquiv,ContinuousLinearMap.ext fun v => rfl⟩)
  rw [insert_eq_of_mem h.mem] at hV
  obtain ⟨r,hr,good⟩ := Metric.mem_nhdsWithin_iff.mp ((Filter.eventually_of_mem hV fun z hz => hz).and (inv.and hg))
  let U := D ∩ ball y r
  have uU : UniqueDiffOn ℝ U := ud.inter isOpen_ball
  obtain ⟨ε,hε,small⟩ := Metric.eventually_nhds_iff_ball.mp ((ts.eventually (ball_mem_nhds y hr)).and mD)
  have mU : MapsTo g.symm (ball 0 ε ∩ H) U := fun w hw => ⟨(small w hw.1).2.mpr hw.2,(small w hw.1).1⟩
  have sU : ContDiffOn ℝ 2 (fun z => (q z,t z)) U := sV.mono fun z hz => (good ⟨hz.2,hz.1⟩).1
  have sζ : ContDiffOn ℝ 2 g.symm (ball 0 ε ∩ H) := by
    refine inverse_c2 (Q := q) uU ?_ sU.fst (fun z hz => ?_) g.symm.continuous.continuousOn mU fun w hw => ?_
    · rw [inter_comm]; exact (uniqueDiffOn_convex hH.convex hH.fat).inter isOpen_ball
    · rw [fderivWithin_inter (isOpen_ball.mem_nhds hz.2)]
      exact (good ⟨hz.2,hz.1⟩).2.1
    · have m := mU hw
      rw [(good ⟨m.2,m.1⟩).2.2,g.apply_symm_apply]
  refine ⟨u,ε,hε,?_,sU.snd.comp sζ mU,fm⟩
  change Ω (Φ (g.symm 0)) 2 = 0
  rw [sy,← h₀,Ω₀]; rfl


end SteklovLean.Realization.Assembly
