module

public import SteklovLean.Realization.Finite.ArticleDoublingScaleExists
public import SteklovLean.Realization.Finite.ArticleStackingNearCentre
public import SteklovLean.Realization.Finite.ArticleStackingPatchSeparation

@[expose] public section

/-! The scale function on the physical stacking. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale

/-- A scale function on the placed half bridge, exactly `a cosh σ` on the bridge. -/
def StackHalfBridge.placedScale (D : StackHalfBridge) (ρ : ℝ) (θ : Real.Angle) (b p : ℝ)
    (s : ExteriorAmbient → ℝ) : Prop :=
  let P := D.patch ρ θ b p
  (∀ X ∈ P, surfaceRegularAt ∞ P s X ∧ 0 < stackRadius θ b p X ∧
    stackRadius θ b p X/2 ≤ s X ∧ s X ≤ 2*stackRadius θ b p X) ∧
  (∀ X ∈ P, 2*ρ ≤ stackRadius θ b p X → s X = stackRadius θ b p X) ∧
  (∀ x ∈ coreDomain D.χ D.a D.k D.c ρ,
    let X := stackFrame θ b p (sphereChart (forcedHalf D.χ D.a D.k D.c D.B x.1 x.2))
    X ∈ P ∧ s X = D.a*Real.cosh x.1) ∧
  ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ x ∈ halfCollar ρ,
    s (stackFrame θ b p (chartGraph (D.collar ρ e) x)) = halfTailScale D.χ D.a D.k D.c ρ e x

theorem StackHalfBridge.hasScale.place {D : StackHalfBridge} {ρ : ℝ} {s : ExteriorAmbient → ℝ}
    (h : D.hasScale ρ s) (θ : Real.Angle) (b p : ℝ) :
    D.placedScale ρ θ b p (s ∘ (stackFrame θ b p).symm) := by
  let L := stackFrame θ b p
  obtain ⟨h1,h2,h3,h4⟩ := h
  have back (X : ExteriorAmbient) : L.symm (L X) = X := L.symm_apply_apply X
  have rad (X : ExteriorAmbient) : stackRadius θ b p (L X) = flatRadius (chartPlane X) :=
    congrArg (fun Y => flatRadius (chartPlane Y)) (back X)
  refine ⟨?_,?_,?_,fun e he x hx => (congrArg s (back _)).trans (h4 e he x hx)⟩
  · rintro _ ⟨X,hX,rfl⟩
    obtain ⟨k1,k2⟩ := h1 X hX
    refine ⟨k1.isometry L,?_⟩
    change 0 < stackRadius θ b p (L X) ∧ stackRadius θ b p (L X)/2 ≤ s (L.symm (L X)) ∧
      s (L.symm (L X)) ≤ 2*stackRadius θ b p (L X)
    rw [rad,back]
    exact k2
  · rintro _ ⟨X,hX,rfl⟩ h4
    change 2*ρ ≤ stackRadius θ b p (L X) at h4
    change s (L.symm (L X)) = stackRadius θ b p (L X)
    rw [rad] at h4 ⊢
    rw [back]
    exact h2 X hX h4
  · intro x hx
    obtain ⟨k1,k2⟩ := h3 x hx
    exact ⟨mem_image_of_mem _ k1,(congrArg s (back _)).trans k2⟩

/-- The contact arcs lie at horizontal radius `4ρ` near the centre. -/
theorem stack_arc_radius {D : StackHalfBridge} {ρ : ℝ} (hρ : 0 < ρ) (hs : ρ ≤ 1/120)
    (θ : Real.Angle) (b p sign : ℝ) (hh : ∀ y ∈ halfAnnulus ρ, |D.outer sign y| ≤ ρ)
    (φ : coreAngles) :
    stackRadius θ b p (D.arc ρ θ b p sign φ) = 4*ρ ∧
      ‖D.arc ρ θ b p sign φ-stackPoint θ b p‖ ≤ 16*ρ := by
  let y := collarRay ρ φ
  have hy : y ∈ halfAnnulus ρ := collarRay_mem hρ φ
  have hr : articlePregluingRadiusSq y = (4*ρ)^2 := by
    simp only [articlePregluingRadiusSq,y,collarRay,ray]
    linear_combination (4*ρ)^2 * Real.cos_sq_add_sin_sq φ.val
  have hyc : y ∈ halfCollar ρ := by
    refine ⟨hy.1,?_,hr.le⟩
    rw [hr]
    nlinarith
  have e : (stackFrame θ b p).symm (D.arc ρ θ b p sign φ) = chartGraph (D.outer sign) y :=
    (stackFrame θ b p).symm_apply_apply _
  constructor
  · unfold stackRadius
    rw [e,(chartPlane_graph (by linarith) hρ (D.outer sign) hyc).1]
    unfold flatRadius
    rw [hr,Real.sqrt_sq (by positivity)]
  · rw [← (stackFrame θ b p).symm.norm_map,map_sub,e]
    unfold stackPoint
    rw [LinearIsometryEquiv.symm_apply_apply]
    let Y := articlePregluingVerticalGraphPoint (D.outer sign) y
    have h2 : ‖Y‖ ≤ 5*ρ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [sphereChart_norm_sq_coords,articlePregluingVerticalGraphPoint_coord0,
        articlePregluingVerticalGraphPoint_coord1,articlePregluingVerticalGraphPoint_coord2]
      have h3 := sq_le_sq' (abs_le.mp (hh y hy)).1 (abs_le.mp (hh y hy)).2
      change _ ≤ ρ^2 at h3
      unfold articlePregluingRadiusSq at hr
      nlinarith
    refine (sphereChart_axis_dist (Y := Y) (by linarith)).trans ?_
    linarith

/-- The cutoff around the centres: one fixed function of `X - Z`, equal to one for `|X - Z| ≤ δ` and to
zero for `|X - Z| ≥ 2δ`. -/
def stackBump (δ : ℝ) (Y : ExteriorAmbient) : ℝ := by
  classical
  exact if h : 0 < δ then (⟨δ,2*δ,h,by linarith⟩ : ContDiffBump (0 : ExteriorAmbient)) Y else 0

theorem stackBump_eq {δ : ℝ} (h : 0 < δ) (Z X : ExteriorAmbient) :
    stackBump δ (X-Z) = (⟨δ,2*δ,h,by linarith⟩ : ContDiffBump Z) X := by
  unfold stackBump
  rw [dite_eq_left h]
  simp only [ContDiffBump.apply,sub_zero]

theorem stackBump_contDiff (δ : ℝ) : ContDiff ℝ ∞ (stackBump δ) := by
  by_cases h : 0 < δ
  · have : stackBump δ = (⟨δ,2*δ,h,by linarith⟩ : ContDiffBump (0 : ExteriorAmbient)) := by
      funext Y
      unfold stackBump
      rw [dite_eq_left h]
    rw [this]
    exact ContDiffBump.contDiff _
  · have : stackBump δ = fun _ => 0 := by
      funext Y
      unfold stackBump
      rw [dite_eq_right h]
    rw [this]
    exact contDiff_const

/-- The scale function of a stacking: regular and positive on the surface, equal to the
given functions on the bridges, to the horizontal radius on the sheets near the centres of
their own bridges, and to `λ(t)` outside the balls of radius `2δ`. -/
def stackingScale {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ δ : ℝ) (u : ℕ → stackCylinder → ℝ)
    (D : (i : ℕ) → Fin (N i) → StackHalfBridge)
    (s : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ) (R : ExteriorAmbient → ℝ) : Prop :=
  let S := stackSurface a o p ell ρ u D
  (∀ X ∈ S, surfaceRegularAt ∞ S R X ∧ 0 < R X) ∧
  (∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∀ X ∈ (D i j).patch ρ (a i j) (o i j) (p i j), R X = s i j X) ∧
  ∀ k ∈ Finset.Icc 1 ell, ∀ q ∈ stackCut a o p ell ρ k (u k),
    let X := outerSheet (4/5) (u k) q
    let dist := fun (i : ℕ) (j : Fin (N i)) => ‖X-stackPoint (a i j) (o i j) (p i j)‖
    (∀ i ∈ Finset.Ioo 0 ell, (i = k-1 ∨ i = k) → ∀ j, dist i j ≤ δ →
      R X = stackRadius (a i j) (o i j) (p i j) X ∧ dist i j/2 ≤ R X ∧ R X ≤ 2*dist i j) ∧
    ((∀ i ∈ Finset.Ioo 0 ell, (i = k-1 ∨ i = k) → ∀ j, 2*δ ≤ dist i j) →
      R X = annulusRadius (4/5) q.1) ∧
    ((∀ i ∈ Finset.Ioo 0 ell, (i = k-1 ∨ i = k) → ∀ j, δ ≤ dist i j) →
      δ/2 ≤ R X ∧ R X ≤ annulusRadius (4/5) q.1+4*δ) ∧
    ∀ i ∈ Finset.Ioo 0 ell, (i = k-1 ∨ i = k) → ∀ j, dist i j < 2*δ →
      R X = annulusRadius (4/5) q.1*(1-stackBump δ (X-stackPoint (a i j) (o i j) (p i j)))+
        stackBump δ (X-stackPoint (a i j) (o i j) (p i j))*stackRadius (a i j) (o i j) (p i j) X

theorem stacking_scale {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
    {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ δ : ℝ} {u : ℕ → stackCylinder → ℝ}
    {D : (i : ℕ) → Fin (N i) → StackHalfBridge} (hρ : 0 < ρ) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192)
    (hρδ : 17*ρ ≤ δ)
    (sep : ∀ k ∈ Finset.Icc 1 ell, ∀ i ∈ Finset.Ioo 0 ell, ∀ i' ∈ Finset.Ioo 0 ell,
      (i = k-1 ∨ i = k) → (i' = k-1 ∨ i' = k) → ∀ j j',
      (⟨i,j⟩ : Σ i, Fin (N i)) ≠ ⟨i',j'⟩ →
      4*δ < ‖stackPoint (a i j) (o i j) (p i j)-stackPoint (a i' j') (o i' j') (p i' j')‖)
    (near : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∀ k ∈ Finset.Icc 1 ell, (i = k-1 ∨ i = k) →
      ∀ x ∈ stackBase a ell ρ k,
      let X := outerSheet (4/5) (u k) x
      let Z := stackPoint (a i j) (o i j) (p i j)
      let R := stackRadius (a i j) (o i j) (p i j)
      ‖X-Z‖ ≤ 1/8192 → 0 < ‖X-Z‖ ∧ ‖X-Z‖/2 ≤ R X ∧ R X ≤ 2*‖X-Z‖ ∧ ContDiffAt ℝ ∞ R X)
    (cl : ∀ k ∈ Finset.Icc 1 ell, IsClosed (outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k)))
    (emb : ∀ k ∈ Finset.Icc 1 ell,
      IsEmbedding ((stackCut a o p ell ρ k (u k)).domRestrict (outerSheet (4/5) (u k))))
    (reg : ∀ k ∈ Finset.Icc 1 ell, ∀ q ∈ stackCut a o p ell ρ k (u k), ∃ Φ,
      sheetExt (u k) (cylinderLift q q) Φ ∧ Function.Injective (fderiv ℝ Φ (cylinderLift q q)))
    (sd : ∀ k ∈ Finset.Icc 1 ell, ∀ l ∈ Finset.Icc 1 ell, k ≠ l →
      Disjoint (outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k))
        (outerSheet (4/5) (u l) '' stackCut a o p ell ρ l (u l)))
    (pc : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, IsClosed ((D i j).patch ρ (a i j) (o i j) (p i j)))
    (pd : Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
      Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
        ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    (cont : ∀ i ∈ Finset.Ioo 0 ell, ∀ j,
      let P := (D i j).patch ρ (a i j) (o i j) (p i j)
      let sheet := fun k => outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k)
      P ∩ sheet i = range ((D i j).arc ρ (a i j) (o i j) (p i j) (-1)) ∧
      P ∩ sheet (i+1) = range ((D i j).arc ρ (a i j) (o i j) (p i j) 1) ∧
      ∀ k ∈ Finset.Icc 1 ell, k ≠ i → k ≠ i+1 → Disjoint P (sheet k))
    (outer : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ y ∈ halfAnnulus ρ,
      |(D i j).outer e y| ≤ ρ)
    {s : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ}
    (hs : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).placedScale ρ (a i j) (o i j) (p i j) (s i j)) :
    ∃ R, stackingScale a o p ell ρ δ u D s R := by
  classical
  let W := Σ i : Finset.Ioo 0 ell, Fin (N i)
  let S : Finset.Icc 1 ell → Set ExteriorAmbient := fun k =>
    outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k)
  let P : W → Set ExteriorAmbient := fun e =>
    (D e.1 e.2).patch ρ (a e.1 e.2) (o e.1 e.2) (p e.1 e.2)
  let Z : W → ExteriorAmbient := fun e => stackPoint (a e.1 e.2) (o e.1 e.2) (p e.1 e.2)
  let r : W → ExteriorAmbient → ℝ := fun e => stackRadius (a e.1 e.2) (o e.1 e.2) (p e.1 e.2)
  let adj : Finset.Icc 1 ell → W → Prop := fun k e => e.1.val = k.val-1 ∨ e.1.val = k.val
  choose l lval lreg using fun k : Finset.Icc 1 ell => sheet_parameter_scale
    (by norm_num : (0:ℝ) < 4/5) (by norm_num) (emb k k.property) (reg k k.property)
  let b : W → ExteriorAmbient → ℝ := fun e => (⟨δ,2*δ,hδ,by linarith⟩ : ContDiffBump (Z e))
  let ζ : Finset.Icc 1 ell → W → ExteriorAmbient → ℝ := fun k e X => if adj k e then b e X else 0
  have b0 (e) (X) (h : 2*δ ≤ ‖X-Z e‖) : b e X = 0 :=
    ContDiffBump.zero_of_le_dist _ (by rw [dist_eq_norm]; exact h)
  have b1 (e) (X) (h : ‖X-Z e‖ ≤ δ) : b e X = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (by rw [mem_closedBall,dist_eq_norm]; exact h)
  have z1 {k e} (h : adj k e) : ζ k e = b e := by
    funext X
    exact ite_eq_left h
  have z0 {k e} (h : ¬ adj k e) : ζ k e = 0 := by
    funext X
    exact ite_eq_right h
  have bs (k e) (X) (h : X ∈ tsupport (ζ k e)) : adj k e ∧ ‖X-Z e‖ ≤ 2*δ := by
    by_cases ha : adj k e
    · refine ⟨ha,?_⟩
      rw [z1 ha] at h
      have h1 : tsupport (b e) = closedBall (Z e) (2*δ) := ContDiffBump.tsupport_eq _
      rwa [h1,mem_closedBall,dist_eq_norm] at h
    · rw [z0 ha] at h
      simp at h
  have bn (k e) (X) (h : ζ k e X ≠ 0) : adj k e ∧ ‖X-Z e‖ < 2*δ := by
    have ha := (bs k e X (subset_tsupport _ h)).1
    refine ⟨ha,?_⟩
    by_contra! h1
    rw [z1 ha] at h
    exact h (b0 e X h1)
  have nr (k : Finset.Icc 1 ell) (e : W) (ha : adj k e) (q) (hq : q ∈ stackCut a o p ell ρ k (u k)) :=
    near e.1 e.1.property e.2 k k.property ha q hq.1
  -- contact points
  have con (k : Finset.Icc 1 ell) (e : W) (X) (h1 : X ∈ S k) (h2 : X ∈ P e) :
      adj k e ∧ r e X = 4*ρ ∧ ‖X-Z e‖ < δ := by
    obtain ⟨c1,c2,c3⟩ := cont e.1 e.1.property e.2
    have io := Finset.mem_Ioo.mp e.1.property
    have arc (t : ℝ) (ht : t = 1 ∨ t = -1)
        (hm : X ∈ range ((D e.1 e.2).arc ρ (a e.1 e.2) (o e.1 e.2) (p e.1 e.2) t)) :
        r e X = 4*ρ ∧ ‖X-Z e‖ < δ := by
      obtain ⟨φ,rfl⟩ := hm
      obtain ⟨g1,g2⟩ := stack_arc_radius hρ (by linarith) (a e.1 e.2) (o e.1 e.2) (p e.1 e.2) t
        (outer e.1 e.1.property e.2 t ht) φ
      exact ⟨g1,g2.trans_lt (by linarith)⟩
    obtain ⟨k,hk⟩ := k
    by_cases e1 : k = e.1.val
    · subst e1
      exact ⟨Or.inr rfl,arc (-1) (Or.inr rfl) (c1 ▸ ⟨h2,h1⟩)⟩
    by_cases e2 : k = e.1.val+1
    · subst e2
      exact ⟨Or.inl (by simp),arc 1 (Or.inl rfl) (c2 ▸ ⟨h2,h1⟩)⟩
    exact absurd h1 (disjoint_left.mp (c3 k hk e1 e2) h2)
  have H : scalePieces S P l (fun e => s e.1 e.2) r ζ := by
    refine ⟨fun k => cl k k.property,fun e => pc e.1 e.1.property e.2,?_,pd,lreg,?_,?_,?_,?_,?_,?_⟩
    · intro k l hkl
      exact sd k k.property l l.property fun h => hkl (Subtype.ext h)
    · intro e X hX
      obtain ⟨h1,h2,h3,_⟩ := (hs e.1 e.1.property e.2).1 X hX
      exact ⟨h1,lt_of_lt_of_le (half_pos h2) h3⟩
    · intro k e
      by_cases ha : adj k e
      · rw [z1 ha]
        exact ContDiffBump.contDiff _
      · rw [z0 ha]
        exact contDiff_const
    · intro k e X
      by_cases ha : adj k e
      · rw [z1 ha]
        exact ⟨ContDiffBump.nonneg _,ContDiffBump.le_one _⟩
      · rw [z0 ha]
        exact ⟨le_rfl,zero_le_one⟩
    · intro k X _ e f he hf
      by_contra hne
      obtain ⟨a1,n1⟩ := bn k e X he
      obtain ⟨a2,n2⟩ := bn k f X hf
      have h1 := sep k k.property e.1 e.1.property f.1 f.1.property a1 a2 e.2 f.2 (by
        intro h
        apply hne
        obtain ⟨⟨i,hi⟩,x⟩ := e
        obtain ⟨⟨i',hi'⟩,y⟩ := f
        obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp h
        obtain rfl := eq_of_heq h
        rfl)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (Z e) X (Z f)
      rw [norm_sub_rev _ X] at h2
      change 4*δ < ‖Z e-Z f‖ at h1
      linarith
    · rintro k e _ ⟨q,hq,rfl⟩ h
      obtain ⟨ha,hn⟩ := bs k e _ h
      obtain ⟨h1,h2,_,h3⟩ := nr k e ha q hq (hn.trans hδ1)
      exact ⟨h3,lt_of_lt_of_le (half_pos h1) h2⟩
    · intro k e X hX hP
      obtain ⟨ha,h1,h2⟩ := con k e X hX hP
      obtain ⟨q,hq,rfl⟩ := hX
      constructor
      · have h3 : ∀ᶠ Y in 𝓝 (outerSheet (4/5) (u k) q), ‖Y-Z e‖ < δ :=
          (continuous_id.sub continuous_const).norm.continuousAt.eventually_lt_const h2
        rw [z1 ha]
        filter_upwards [h3] with Y hY using b1 e Y hY.le
      · obtain ⟨_,_,_,h3⟩ := nr k e ha q hq (by change ‖_-Z e‖ ≤ _; linarith)
        have h4 := h3.continuousAt.eventually_const_lt (show 2*ρ < r e _ by rw [h1]; linarith)
        filter_upwards [h4.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with Y a1 a2
        exact (hs e.1 e.1.property e.2).2.1 Y a2 a1.le
  obtain ⟨R,h1,h2,h3⟩ := H.glue
  have eq : (⋃ k, S k) ∪ ⋃ e, P e = stackSurface a o p ell ρ u D := by
    unfold stackSurface
    congr 1
    rw [iUnion_sigma]
  rw [eq] at h1
  refine ⟨R,h1,fun i hi j X hX => h2 ⟨⟨i,hi⟩,j⟩ X hX,?_⟩
  intro k hk q hq X dist
  let k' : Finset.Icc 1 ell := ⟨k,hk⟩
  have hX : X ∈ S k' := ⟨q,hq,rfl⟩
  have hR := h3 k' X hX
  have hl : l k' X = annulusRadius (4/5) q.1 := lval k' q hq
  have hl1 : 1/4 ≤ annulusRadius (4/5) q.1 :=
    stack_neck.trans (le_mul_of_one_le_right (by linarith [stack_neck]) (Real.one_le_cosh _))
  refine ⟨fun i hi ha j he => ?_,fun he => ?_,fun he => ?_,fun i hi ha j he => ?_⟩
  · let e : W := ⟨⟨i,hi⟩,j⟩
    have ha' : adj k' e := ha
    have hb : ζ k' e X = 1 := by rw [z1 ha']; exact b1 e X he
    have h4 : R X = r e X := by
      rw [hR,H.sheet_eq hX (e := e) (by rw [hb]; exact one_ne_zero),hb]
      ring
    obtain ⟨_,a1,a2,_⟩ := nr k' e ha' q hq (he.trans (by linarith))
    exact ⟨h4,by rw [h4]; exact a1,by rw [h4]; exact a2⟩
  · rw [hR,scalePieces.sheet_away fun e => ?_,hl]
    by_cases ha : adj k' e
    · rw [z1 ha]
      exact b0 e X (he e.1 e.1.property ha e.2)
    · rw [z0 ha]
      rfl
  · rw [hR]
    refine H.sheet_between hX (m := δ/2) ?_ ?_
    · rw [hl]
      constructor <;> linarith
    · intro e hne
      obtain ⟨ha,h4⟩ := bn k' e X hne
      have h5 : δ ≤ ‖X-Z e‖ := he e.1 e.1.property ha e.2
      obtain ⟨_,a1,a2,_⟩ := nr k' e ha q hq (by change ‖X-Z e‖ ≤ _; linarith)
      constructor
      · exact le_trans (by linarith) a1
      · exact a2.trans (by change 2*‖X-Z e‖ ≤ _; linarith)
  · let e : W := ⟨⟨i,hi⟩,j⟩
    have ha' : adj k' e := ha
    have hb : ζ k' e X = stackBump δ (X-Z e) := by rw [z1 ha',stackBump_eq hδ]
    have h0 : ζ k' e X ≠ 0 := by
      rw [z1 ha']
      exact (ContDiffBump.pos_of_mem_ball _ (by rw [mem_ball,dist_eq_norm]; exact he)).ne'
    rw [hR,H.sheet_eq hX h0,hb,hl]

/-- On the end regions `t ≥ t₀+1` the scale function is `λ(t)`; on the sheets below them and
outside the balls of radius `δ` it and its inverse are bounded by a constant. -/
def stackingScaleEnds {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ δ C : ℝ) (u : ℕ → stackCylinder → ℝ)
    (R : ExteriorAmbient → ℝ) : Prop :=
  ∀ k ∈ Finset.Icc 1 ell, ∀ q ∈ stackCut a o p ell ρ k (u k),
    let X := outerSheet (4/5) (u k) q
    (Real.artanh (4/5)+1 ≤ (q.1 : ℝ) → R X = annulusRadius (4/5) q.1) ∧
    ((q.1 : ℝ) ≤ Real.artanh (4/5)+1 → (∀ i ∈ Finset.Ioo 0 ell, (i = k-1 ∨ i = k) → ∀ j,
      δ ≤ ‖X-stackPoint (a i j) (o i j) (p i j)‖) → (R X)⁻¹ ≤ C ∧ R X ≤ C)

/-- The physical stacking has a scale function; `δ` does not depend on `τ`. -/
theorem stack_physical_scale (N : ℕ → ℕ) (M : ℕ) {q C d A : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) :
    ∃ δ C' : ℝ, 0 < δ ∧ δ ≤ 1/8 ∧ 0 < C' ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount N i) → StackHalfBridge,
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).valid ρ) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j,
          (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) ∧ ∃ sc, (D i j).hasScale ρ sc) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
            ((D i j).outer (-1)) ∧
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
            ((D i j).outer 1)) →
        ∃ (sc : (i : ℕ) → Fin (stackingHeightSourceCount N i) → ExteriorAmbient → ℝ)
          (R : ExteriorAmbient → ℝ),
          (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j,
            (D i j).placedScale ρ (a i j) (o i j) (p i j) (sc i j)) ∧
          stackingScale a o p (M+2) ρ δ u D sc R ∧
          stackingScaleEnds a o p (M+2) ρ δ C' u R := by
  classical
  let δ := min (1/16384) (d/40)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ ≤ 1/16384 := min_le_left _ _
  have hδ2 : δ ≤ d/40 := min_le_right _ _
  let l₁ := annulusRadius (4/5) (Real.artanh (4/5)+1)
  have hl₁ : 0 < l₁ := annulusRadius_pos (by norm_num) (by norm_num) _
  refine ⟨δ,2/δ+l₁+4*δ,hδ,hδ1.trans (by norm_num),by positivity,?_⟩
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stack_patch_sheets N M hq hq1 hC hd hA,stack_patches_disjoint N M hq hq1 hC hd hA,
    stackCut_geometry (E := Empty) (C := C) N M hq hq1 hd,stack_sheets_immersed N M,stack_nearCentres N M hd,
    self_mem_nhdsWithin,h.eventually_lt_const one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(max 13 C)),
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    hr.eventually_lt_const (by positivity : 0 < d/200),
    hr.eventually_lt_const (show 0 < δ/17 by positivity)]
    with τ contact disj geom imm near ht ht1 hlog hρ1 hρd hρδ
  change 0 < τ at ht
  intro w z hz sep data α a u o p ρ D V T G
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < 1/4 at hρ1
  change ρ < d/200 at hρd
  have hlog' : max 13 C ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  obtain ⟨l1,l2⟩ := max_le_iff.mp hlog'
  obtain ⟨sdisj,cont⟩ := contact w z hz sep data
  have emb := (geom w z hz sep data o p).2.1
  have sheetE (k : ℕ) (hk : k ∈ Finset.Icc 1 (M+2)) :
      IsClosedEmbedding ((stackCut a o p (M+2) ρ k (u k)).domRestrict (outerSheet (4/5) (u k))) := by
    have := Finset.mem_Icc.mp hk
    obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
    have hs : IsClosedEmbedding (Sigma.mk
        (β := fun i : Fin (M+2) => ↥(stackCut a o p (M+2) ρ (i.val+1) (u (i.val+1))))
        (⟨l,by omega⟩ : Fin (M+2))) := IsClosedEmbedding.sigmaMk
    have h1 := emb.comp hs
    exact h1
  have cen := near w q z hq hq1 (by linarith) sep data
  choose sc hsc using fun (i : ℕ) (j : Fin (stackingHeightSourceCount N i)) =>
    show ∃ s, i ∈ Finset.Ioo 0 (M+2) → (D i j).hasScale ρ s by
      by_cases hi : i ∈ Finset.Ioo 0 (M+2)
      · obtain ⟨s,hs⟩ := (T i hi j).2
        exact ⟨s,fun _ => hs⟩
      · exact ⟨0,fun h => absurd h hi⟩
  refine ⟨fun i j => sc i j ∘ (stackFrame (a i j) (o i j) (p i j)).symm,?_⟩
  have pl : ∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).placedScale ρ (a i j) (o i j) (p i j)
      (sc i j ∘ (stackFrame (a i j) (o i j) (p i j)).symm) := fun i hi j => (hsc i j hi).place _ _ _
  suffices H : ∃ R, stackingScale a o p (M+2) ρ δ u D
      (fun i j => sc i j ∘ (stackFrame (a i j) (o i j) (p i j)).symm) R by
    obtain ⟨R,hR⟩ := H
    refine ⟨R,pl,hR,?_⟩
    obtain ⟨_,_,H⟩ := hR
    intro k hk q hq X
    obtain ⟨_,h2,h3,_⟩ := H k hk q hq
    constructor
    · intro hT
      refine h2 fun i hi hik j => ?_
      by_contra! hlt
      have h4 := ((cen i (Finset.mem_Ioo.mp hi) j).2 k hk hik q hq.1
        (hlt.le.trans (by linarith))).2.2.2.2
      have h5 := ambient_chord_lower stack_neck (boundaryCylinderPoint (4/5) (a i j)) q
      have h6 : |(q.1 : ℝ)-Real.artanh (4/5)| ≤
          cylinderPoleChordSeparation (boundaryCylinderPoint (4/5) (a i j)) q :=
        le_add_of_nonneg_right (norm_nonneg _)
      change dist _ _ ≤ _ at h4
      linarith [(abs_le.mp (h6.trans h5)).2]
    · intro hT hfar
      obtain ⟨g1,g2⟩ := h3 hfar
      have h0 : 0 ≤ Real.artanh (4/5) := Real.artanh_nonneg (by norm_num)
      have hq0 : Real.artanh (4/5) ≤ (q.1 : ℝ) := q.1.property
      have h7 : annulusRadius (4/5) q.1 ≤ l₁ := by
        refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (by linarith [stack_neck])
        rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
        exact hT
      have h8 : 0 < 2/δ := by positivity
      constructor
      · refine (inv_anti₀ (by positivity) g1).trans ?_
        rw [inv_div]
        linarith
      · exact g2.trans (by linarith)
  refine stacking_scale pos hδ (by linarith) (by change ρ < δ/17 at hρδ; linarith) ?_
    (fun i hi j k hk hik x hx hX => by
      obtain ⟨b1,b2,b3,b4,_⟩ := (cen i (Finset.mem_Ioo.mp hi) j).2 k hk hik x hx hX
      exact ⟨b1,b2,b3,b4⟩) ?_ ?_ ?_ sdisj ?_
    (disj w z hz sep data D fun i hi j => (T i hi j).1) ?_ ?_ pl
  · intro k hk i hi i' hi' e e' j j' hne
    have io := Finset.mem_Ioo.mp hi
    have io' := Finset.mem_Ioo.mp hi'
    let J : stackMarks (M+2) (stackingHeightSourceCount N) k := ⟨⟨⟨i,io.2⟩,io.1,e⟩,j⟩
    let J' : stackMarks (M+2) (stackingHeightSourceCount N) k := ⟨⟨⟨i',io'.2⟩,io'.1,e'⟩,j'⟩
    have h1 := stack_marks_separated sep J J' (by
      intro h
      apply hne
      obtain ⟨h1,h2⟩ := Sigma.mk.inj_iff.mp h
      have h3 : i = i' := congrArg (fun x => x.val.val) h1
      subst h3
      obtain rfl := eq_of_heq h2
      rfl)
    have c1 := (cen i io j).1
    have c2 := (cen i' io' j').1
    let P := annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) (a i j))
    let P' := annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) (a i' j'))
    have h2 : 4/15*d ≤ ‖P-P'‖ := by
      rw [← dist_eq_norm]
      exact h1
    have t1 := norm_sub_le_norm_sub_add_norm_sub P (stackPoint (a i j) (o i j) (p i j)) P'
    have t2 := norm_sub_le_norm_sub_add_norm_sub (stackPoint (a i j) (o i j) (p i j))
      (stackPoint (a i' j') (o i' j') (p i' j')) P'
    rw [norm_sub_rev P (stackPoint (a i j) (o i j) (p i j))] at t1
    have c1' : ‖stackPoint (a i j) (o i j) (p i j)-P‖ ≤ ρ/32 := c1
    have c2' : ‖stackPoint (a i' j') (o i' j') (p i' j')-P'‖ ≤ ρ/32 := c2
    change 4*δ < ‖stackPoint (a i j) (o i j) (p i j)-stackPoint (a i' j') (o i' j') (p i' j')‖
    linarith only [c1',c2',t1,t2,h2,hρd,hδ2,hd]
  · intro k hk
    have h1 := (sheetE k hk).isClosed_range
    rwa [range_domRestrict] at h1
  · intro k hk
    exact (sheetE k hk).isEmbedding
  · intro k hk x hx
    have memr : x ∈ stackRetained (M+2) (stackingHeightSourceCount N) a τ k := by
      have hh := stackBase_retained a ht ht1 (by linarith) hx.1
      have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
        (stacking_exp_neg_abs_log τ ht ht1).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
      exact ⟨fun hi j => le.trans (hh.1 hi j),fun hi j => le.trans (hh.2 hi j)⟩
    obtain ⟨G',_,h1,h2,h3⟩ := imm w q z hq hq1 (by linarith) data k hk
      (cylinderLift x x).1 (cylinderLift x x).2 x.1.property (by
        rw [cylinderLift_coe]; exact memr)
    exact ⟨_,⟨h1,h3⟩,h2⟩
  · intro i hi j
    exact ((isCompact_range (V i hi j).2.2.2.continuous).image
      (stackFrame (a i j) (o i j) (p i j)).continuous).isClosed
  · intro i hi j
    obtain ⟨g₁,g₂,G₁,G₂⟩ := G i hi j
    exact cont i (Finset.mem_Ioo.mp hi) j (D i j) g₁ g₂ (T i hi j).1 G₁ G₂
  · intro i hi j e he y hy
    obtain ⟨g₁,g₂,G₁,G₂⟩ := G i hi j
    rcases he with rfl|rfl
    · exact G₂.height_le y hy
    · exact G₁.height_le y hy

end SteklovLean.Realization.Finite.BridgeScale
