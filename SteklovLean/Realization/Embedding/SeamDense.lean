module

public import SteklovLean.Realization.Embedding.HalfPatchPair
public import SteklovLean.Realization.Finite.StackNorm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The retained sheets of the stacking near the seams: every retained point is a limit of points around which
the whole sheet is retained. The tube condition of a placed half bridge, read with the normal of the surface. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
  {ρ ζ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}

theorem flatRadius_smul {t : ℝ} (ht : 0 ≤ t) (y : Plane) : flatRadius (t • y) = t*flatRadius y := by
  unfold flatRadius articlePregluingRadiusSq
  rw [show (t • y).1^2+(t • y).2^2 = t^2*(y.1^2+y.2^2) by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring,
    Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]

/-- A retained point near a mark, close to the seam, is the point of a section over its coordinates. -/
theorem seam_point (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    {x : stackCylinder} (hx : x ∈ stackCut a o p ell ρ k (u k)) (j : stackMarks ell N k)
    (hd : centreDistance (stackCentre a j) x ≤ 20*ρ) (hr : flatRadius (markCoord a o p (u k) j x) ≤ 9/2*ρ) :
    ∃ g, seamSection a o p ell ρ u k j g ∧ markCoord a o p (u k) j x ∈ seamRing ρ ∧
      x = g (markCoord a o p (u k) j x) := by
  obtain ⟨g,hg⟩ := seam_section H hρ j
  have S : seamSection a o p ell ρ u k j g :=
    ⟨fun y hy => (hg y hy).1,fun y hy => (hg y hy).2.1,fun y hy => (hg y hy).2.2⟩
  have h4 := (mark_position H (by linarith) hd).trans (by norm_num : (3:ℝ) ≤ 4)
  have h₁ := (abs_le.mp (H.distance hζ hρ hx.1 h4 (mark_mem j) j.2)).2
  change _-centreDistance (stackCentre a j) x ≤ _ at h₁
  have h₂ := H.near _ (mark_mem j) j.1.property.2 j.2 x hx.1 (by linarith)
  rw [mark_radius] at h₂
  exact ⟨g,S,S.unique H hζ hρ (by linarith) hx (by linarith) hr⟩

/-- **The points around which the whole sheet is retained are dense in the retained sheet.** -/
theorem cut_dense (H : sheetSetting a o p ell ρ ζ u D k) (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    {x : stackCylinder} (hx : x ∈ stackCut a o p ell ρ k (u k)) :
    x ∈ closure {q | stackCut a o p ell ρ k (u k) ∈ 𝓝 q} := by
  rcases le_total (Real.artanh (4/5)+1) (x.1 : ℝ) with ht | ht
  · exact subset_closure (H.end_nhds hζ hρ (by linarith) ht).1
  by_cases cl : cleared a o p ell ρ k (u k) (3/2) (81/20) x
  · exact subset_closure (H.nhds hζ hρ (by linarith) cl ((compact_position ht).trans (by norm_num))).1
  unfold cleared at cl
  push Not at cl
  obtain ⟨j,hj⟩ := cl
  have far : 3/2*ρ ≤ centreDistance (stackCentre a j) x := by
    by_contra! h
    refine (H.loc.band x hx.1 j (by linarith)).2.1 (by linarith) ?_
    rcases (mem_iInter.mp hx.2) j with h' | h'
    · change 16*ρ ≤ centreDistance (stackCentre a j) x at h'
      linarith
    · exact h'
  obtain ⟨n₁,n₂⟩ := hj far
  rw [mark_radius] at n₂
  obtain ⟨g,S,hy,ex⟩ := seam_point H hζ hρ hρ1 hx j n₁ (by linarith)
  set y := markCoord a o p (u k) j x
  have r0 : 4*ρ ≤ flatRadius y := hy.2.1
  have ev : ∀ᶠ t in 𝓝[>] (1:ℝ), t • y ∈ seamRing ρ ∧ 4*ρ < flatRadius (t • y) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (show (1:ℝ) < 10/9 by norm_num))] with t h₁ h₂
    change 1 < t at h₁
    have e := flatRadius_smul (by linarith : (0:ℝ) ≤ t) y
    have b₁ : 1*flatRadius y < t*flatRadius y := mul_lt_mul_of_pos_right h₁ (by linarith)
    have b₂ : t*flatRadius y ≤ 10/9*(81/20*ρ) := mul_le_mul h₂.le n₂.le (by linarith) (by norm_num)
    refine ⟨⟨?_,by rw [e]; linarith,by rw [e]; linarith⟩,by rw [e]; linarith⟩
    change 0 ≤ t*y.1
    exact mul_nonneg (by linarith) hy.1
  have lim : Tendsto (fun t : ℝ => t • y) (𝓝[>] 1) (𝓝[seamRing ρ] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,ev.mono fun _ h => h.1⟩
    have : Tendsto (fun t : ℝ => t • y) (𝓝 1) (𝓝 ((1:ℝ) • y)) := (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have lim' := (S.continuousOn H hρ y hy).tendsto.comp lim
  rw [ex]
  exact mem_closure_of_tendsto lim' (ev.mono fun t h => (S.nhds H hζ hρ (by linarith) h.1 h.2).1)

/-- The tube condition of a set, read in an isometric image. -/
theorem pair_place {κ c : ℝ} {M : Set E} (T : E ≃ₗᵢ[ℝ] E)
    (h : ∀ {P : Set E} {μ : E → E}, unitNormalOn P μ → M ⊆ P → ∀ X ∈ M, ∀ Y ∈ M, ‖X-Y‖ ≤ c →
      tubePair κ X Y (μ X) (μ Y))
    {Q : Set E} {ν : E → E} (hν : unitNormalOn Q ν) (sub : T '' M ⊆ Q) :
    ∀ X ∈ T '' M, ∀ Y ∈ T '' M, ‖X-Y‖ ≤ c → tubePair κ X Y (ν X) (ν Y) := by
  obtain ⟨μ,hμ,e⟩ := hν.isometry T.symm
  rintro _ ⟨X,hX,rfl⟩ _ ⟨Y,hY,rfl⟩ near
  have mem {Z : E} (hZ : Z ∈ M) : T Z ∈ Q := sub (mem_image_of_mem _ hZ)
  have sub' : M ⊆ T.symm '' Q := fun Z hZ => ⟨T Z,mem hZ,T.symm_apply_apply Z⟩
  have eμ {Z : E} (hZ : Z ∈ M) : T (μ Z) = ν (T Z) := by
    have h := e (T Z) (mem hZ)
    rw [T.symm_apply_apply] at h
    rw [h,T.apply_symm_apply]
  have res := (h hμ sub' X hX Y hY (by rwa [← map_sub,T.norm_map] at near)).isometry T 0
  rwa [zero_add,zero_add,eμ hX,eμ hY] at res

/-- The limit of pairs with the tube condition. -/
theorem pair_limit {κ e : ℝ} {M : Set E} {ν : E → E} (hν : unitNormalOn M ν) {A : Type} [TopologicalSpace A]
    [FrechetUrysohnSpace A] {f : A → E} {K G : Set A} (hf : ContinuousOn f K) (sub : f '' K ⊆ M) (hG : G ⊆ K)
    (hK : K ⊆ closure G) {e' : ℝ} (he : e < e')
    (h : ∀ x ∈ G, ∀ y ∈ G, ‖f x-f y‖ ≤ e' → tubePair κ (f x) (f y) (ν (f x)) (ν (f y))) :
    ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ e → tubePair κ (f x) (f y) (ν (f x)) (ν (f y)) := by
  intro x hx y hy near
  obtain ⟨s,sG,sx⟩ := mem_closure_iff_seq_limit.mp (hK hx)
  obtain ⟨t,tG,ty⟩ := mem_closure_iff_seq_limit.mp (hK hy)
  have lim {z : A} {r : ℕ → A} (hz : z ∈ K) (rG : ∀ n, r n ∈ G) (h : Tendsto r atTop (𝓝 z)) :
      Tendsto (fun n => f (r n)) atTop (𝓝 (f z)) ∧ Tendsto (fun n => ν (f (r n))) atTop (𝓝 (ν (f z))) := by
    have h₁ : Tendsto r atTop (𝓝[K] z) := tendsto_nhdsWithin_iff.mpr ⟨h,Eventually.of_forall fun n => hG (rG n)⟩
    have h₂ := (hf z hz).tendsto.comp h₁
    refine ⟨h₂,(hν.1 _ (sub (mem_image_of_mem _ hz))).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h₂,?_⟩)⟩
    exact Eventually.of_forall fun n => sub (mem_image_of_mem _ (hG (rG n)))
  obtain ⟨x₁,x₂⟩ := lim hx sG sx
  obtain ⟨y₁,y₂⟩ := lim hy tG ty
  have L := (x₁.prodMk_nhds y₁).prodMk_nhds (x₂.prodMk_nhds y₂)
  have ev : ∀ᶠ n in atTop, ‖f (s n)-f (t n)‖ ≤ e' :=
    ((x₁.sub y₁).norm.eventually_lt_const (near.trans_lt he)).mono fun _ h => h.le
  exact (tubePair_closed κ).mem_of_tendsto L (ev.mono fun n hn => h _ (sG n) _ (tG n) hn)

end SteklovLean.Realization.Embedding
