module

public import SteklovLean.Realization.Flux.CurveCircle

@[expose] public section

/-!
# The corrected tail as a graph over its horizontal coordinates

`regraph`: let `Γ` be a corrected tail and `κ` the coordinates of space in which the original tail is the graph of `f`. Then `Γ` is
the graph of a function `g` near the circle `|y| = R`; the trace of `g` on this circle differs from the trace of `f` by `O(μ)` in the
scaled `C¹` norm; and the flux of `Γ` through the curve of the points of horizontal radius `R` is the flux of the graph of `g`
through the circle.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

/-- The third coordinate. -/
def thirdL : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)

theorem thirdL_norm (v : E3) : |thirdL v| ≤ ‖v‖ := PiLp.norm_apply_le v 2

theorem flatGraph_parts (f : Plane → ℝ) (y : Plane) : planeProjection (flatGraph f y) = y ∧ thirdL (flatGraph f y) = f y := by
  constructor
  · exact articlePregluingVerticalGraphProjection_point f y
  · simp [thirdL,flatGraph,articlePregluingVerticalGraphPoint]

theorem flatGraph_of {f : Plane → ℝ} {y : Plane} {X : E3} (h₁ : planeProjection X = y) (h₂ : thirdL X = f y) : X = flatGraph f y := by
  refine (graphPoint_ext ?_ ?_ h₂).symm
  · exact congrArg Prod.fst h₁
  · exact congrArg Prod.snd h₁

/-- The centre is full, with the whole circle, or half, with the half circle. -/
def centreKind (D : Set Plane) (I : Set ℝ) (p : ℝ) : Prop :=
  (D = univ ∧ I = univ ∧ p = Real.pi) ∨ (D = halfPlane ∧ I = halfAngles ∧ p = Real.pi/2)

/-- The angles at the two ends of the curve. -/
theorem turned_ends {D : Set Plane} {I : Set ℝ} {p : ℝ} (k : centreKind D I p) {G : Plane → Plane} {c : ℝ → ℝ} {F : ℝ → ℝ}
    (per : D = univ → c Real.pi = c (-Real.pi)) (edge : D = halfPlane → ∀ φ, φ = p ∨ φ = -p → (G (c φ • cutNormal φ)).1 = 0)
    (hF : ∀ θ, F (θ+2*Real.pi) = F θ) :
    ∫ θ in turned (G (c (-p) • cutNormal (-p))) (-p)..turned (G (c p • cutNormal p)) p, F θ = ∫ θ in (-p)..p, F θ := by
  rcases k with ⟨rfl,-,rfl⟩ | ⟨rfl,-,rfl⟩
  · have n : cutNormal Real.pi = cutNormal (-Real.pi) := by simp [cutNormal]
    rw [per rfl,n]
    set P := G (c (-Real.pi) • cutNormal (-Real.pi))
    have a : angularPart P Real.pi/radialPart P Real.pi = angularPart P (-Real.pi)/radialPart P (-Real.pi) := by
      simp [angularPart,radialPart]
    unfold turned
    rw [a]
    set δ := Real.arctan (angularPart P (-Real.pi)/radialPart P (-Real.pi))
    have h := Function.Periodic.intervalIntegral_add_eq (f := F) (T := 2*Real.pi) hF (-Real.pi+δ) (-Real.pi)
    rw [show -Real.pi+δ+2*Real.pi = Real.pi+δ by ring,show -Real.pi+2*Real.pi = Real.pi by ring] at h
    exact h
  · have e₁ : turned (G (c (Real.pi/2) • cutNormal (Real.pi/2))) (Real.pi/2) = Real.pi/2 := by
      have := edge rfl _ (.inl rfl)
      simp [turned,angularPart,this]
    have e₂ : turned (G (c (-(Real.pi/2)) • cutNormal (-(Real.pi/2)))) (-(Real.pi/2)) = -(Real.pi/2) := by
      have := edge rfl _ (.inr rfl)
      simp [turned,angularPart,this]
    rw [e₁,e₂]

theorem cutDensity_periodic (K : E3 → E3) (Φ : Plane → E3) (D : Set Plane) (R θ : ℝ) :
    cutDensity K Φ D R (θ+2*Real.pi) = cutDensity K Φ D R θ := by
  have e₁ : cutNormal (θ+2*Real.pi) = cutNormal θ := by simp [cutNormal]
  have e₂ : cutVelocity R (θ+2*Real.pi) = cutVelocity R θ := by simp [cutVelocity]
  unfold cutDensity
  rw [e₁,e₂]

theorem mem_ring_cut {r a b φ : ℝ} (hr : 0 < r) : r • cutNormal φ ∈ ring a b ↔ r ∈ Ioo a b := by
  change (_ < flatRadius _ ∧ flatRadius _ < _) ↔ _
  rw [flatRadius_cut hr]
  rfl

theorem univ_ne_half : (univ : Set Plane) ≠ halfPlane := fun h => by
  have m : ((-1,0) : Plane) ∈ halfPlane := h ▸ mem_univ _
  have : (0:ℝ) ≤ -1 := m
  norm_num at this

/-- **The corrected tail as a graph.** -/
theorem regraph {N : ℝ} (hN : 1 ≤ N) {D : Set Plane} {I : Set ℝ} {p : ℝ} (kind : centreKind D I p) (uD : UniqueDiffOn ℝ D)
    {κ S : E3 → E3} {Γ Φ : Plane → E3} {f : Plane → ℝ} {r₀ r₁ R μ : ℝ} (h₀ : 0 < r₀) (μ0 : 0 ≤ μ) (small : 26*(N*μ) ≤ r₀)
    (hr₁ : r₁ ≤ r₀) (hR : 2*r₀ < R) (hR' : R < 3*r₀)
    (reg : ContDiffOn ℝ 2 Γ (D ∩ ring r₀ (4*r₀))) (inj : ∀ x ∈ D ∩ ring r₀ (4*r₀), Injective (fderivWithin ℝ Γ D x))
    (regT : ContDiffOn ℝ 2 (κ ∘ Γ) (D ∩ ring r₀ (4*r₀))) (hS : ∀ x ∈ D ∩ ring r₀ (4*r₀), S (κ (Γ x)) = Γ x)
    (base : ∀ x ∈ D ∩ ring r₀ (4*r₀), κ (Φ x) = flatGraph f x)
    (jets : ∀ x ∈ D ∩ ring r₀ (4*r₀), ‖κ (Γ x)-κ (Φ x)‖ ≤ N*μ ∧ ∃ T' B' : Plane →L[ℝ] E3,
      HasFDerivWithinAt (κ ∘ Γ) T' (D ∩ ring r₀ (4*r₀)) x ∧ HasFDerivWithinAt (κ ∘ Φ) B' (D ∩ ring r₀ (4*r₀)) x ∧
        ‖T'-B'‖ ≤ N*(μ/r₀) ∧ ‖B'‖ ≤ N)
    (lip : ∀ x y, segment ℝ x y ⊆ D ∩ ring r₀ (4*r₀) →
      ‖fderivWithin ℝ (κ ∘ Φ) (D ∩ ring r₀ (4*r₀)) x-fderivWithin ℝ (κ ∘ Φ) (D ∩ ring r₀ (4*r₀)) y‖ ≤ N/r₀*‖x-y‖)
    (edge : D = halfPlane → ∀ x ∈ D ∩ ring r₀ (4*r₀), x.1 = 0 → (planeProjection (κ (Γ x))).1 = 0) :
    ∃ g : Plane → ℝ, nearTrace D I R (20*N^2*μ) f g ∧ ∀ {K : E3 → E3}, killing K → ∀ {c : ℝ → ℝ},
      levelCurve I (fun x => flatRadius (planeProjection (κ (Γ x)))) r₁ (4*r₀) R c →
        curveFlux K Γ D c p = cutFlux K (fun y => S (flatGraph g y)) D R (-p) p := by
  set W := D ∩ ring r₀ (4*r₀) with hW
  have hD : D = univ ∨ D = halfPlane := by rcases kind with ⟨h,-⟩ | ⟨h,-⟩ <;> simp [h]
  have cD : Convex ℝ D := by rcases hD with rfl | rfl; exacts [convex_univ,halfPlane_convex]
  have uW : UniqueDiffOn ℝ W := uD.inter (ring_open _ _)
  let G : Plane → Plane := fun x => planeProjection (κ (Γ x))
  let e := N*μ
  have e0 : 0 ≤ e := by positivity
  have R0 : 0 < R := by linarith
  have idB {x : Plane} (hx : x ∈ W) {B' : Plane →L[ℝ] E3} (h : HasFDerivWithinAt (κ ∘ Φ) B' W x) (v : Plane) : planeProjection (B' v) = v := by
    have h₁ := (planeProjection.hasFDerivAt (x := κ (Φ x))).comp_hasFDerivWithinAt x h
    have h₂ : HasFDerivWithinAt (planeProjection ∘ κ ∘ Φ) (ContinuousLinearMap.id ℝ Plane) W x := by
      refine (hasFDerivWithinAt_id x W).congr (fun z hz => ?_) ?_
      · change planeProjection (κ (Φ z)) = z
        rw [base z hz]; exact (flatGraph_parts f z).1
      · change planeProjection (κ (Φ x)) = x
        rw [base x hx]; exact (flatGraph_parts f x).1
    exact DFunLike.congr_fun ((uW x hx).eq h₁ h₂) v
  have δ0 : 0 ≤ μ/r₀ := by positivity
  have δ8 : N*(μ/r₀) ≤ 1/8 := by
    rw [← mul_div_assoc,div_le_iff₀ h₀]
    linarith
  have dG {x : Plane} (hx : x ∈ W) {T' B' : Plane →L[ℝ] E3} (h : HasFDerivWithinAt (κ ∘ Φ) B' W x) (n : ‖T'-B'‖ ≤ N*(μ/r₀)) (v : Plane) :
      ‖planeProjection (T' v)-v‖ ≤ N*(μ/r₀)*‖v‖ := by
    have : planeProjection (T' v)-v = planeProjection ((T'-B') v) := by
      rw [sub_apply,map_sub,idB hx h v]
    rw [this]
    exact (planeProjection_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right n (norm_nonneg _)))
  have near : nearId G W e := by
    refine ⟨planeProjection.contDiff.comp_contDiffOn regT,fun x hx => ?_,fun x hx => ?_⟩
    · have h : G x-x = planeProjection (κ (Γ x)-κ (Φ x)) := by
        rw [map_sub,base x hx,(flatGraph_parts f x).1]
      rw [h]
      exact (planeProjection_norm _).trans (jets x hx).1
    · obtain ⟨-,T',B',h₁,h₂,h₃,-⟩ := jets x hx
      exact ⟨planeProjection.comp T',(planeProjection.hasFDerivAt).comp_hasFDerivWithinAt x h₁,
        fun v => (dG hx h₂ h₃ v).trans (mul_le_mul_of_nonneg_right δ8 (norm_nonneg _))⟩
  obtain ⟨s,cs,inv,back⟩ := ring_inverse hD e0 near edge
  set W' := D ∩ ring (r₀+24*e) (4*r₀-24*e) with hW'
  have uW' : UniqueDiffOn ℝ W' := uD.inter (ring_open _ _)
  have sub : W' ⊆ W := fun z hz => ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have inv' : ∀ y ∈ W', s y ∈ W ∧ G (s y) = y := fun y hy => ⟨(inv y hy).1,(inv y hy).2.1⟩
  have small' : 26*e ≤ r₀ := small
  have hRI : R ∈ Ioo (r₀+24*e) (4*r₀-24*e) := ⟨by linarith,by linarith⟩
  have mI {φ : ℝ} (hφ : φ ∈ I) {r : ℝ} (hr : 0 ≤ r) : r • cutNormal φ ∈ D := by
    rcases kind with ⟨rfl,-,-⟩ | ⟨rfl,rfl,-⟩
    · exact mem_univ _
    · exact cut_mem hr hφ
  have mR {φ : ℝ} (hφ : φ ∈ I) : R • cutNormal φ ∈ W' :=
    ⟨mI hφ R0.le,by rw [flatRadius_cut R0]; exact hRI.1,by rw [flatRadius_cut R0]; exact hRI.2⟩
  let g : Plane → ℝ := fun y => thirdL (κ (Γ (s y)))
  have eg {y : Plane} (hy : y ∈ W') : S (flatGraph g y) = Γ (s y) := by
    rw [← flatGraph_of (f := g) (X := κ (Γ (s y))) (inv' y hy).2 rfl,hS _ (inv' y hy).1]
  refine ⟨g,?_,fun {K} hK {c} hc => ?_⟩
  · have sg : ContDiffOn ℝ 1 g W' :=
      thirdL.contDiff.comp_contDiffOn ((regT.of_le (by norm_num)).comp (ring_inverse_smooth uD near cs inv') fun y hy => (inv' y hy).1)
    have eD {h : Plane → ℝ} {y : Plane} (hy : y ∈ W') (dh : DifferentiableWithinAt ℝ h W' y) : fderivWithin ℝ h D y = fderivWithin ℝ h W' y :=
      fderivWithin_of_mem_nhdsWithin (by rw [← ring_nhds (D := D) hy.2]; exact self_mem_nhdsWithin) (uD y hy.1) dh
    have dg {y : Plane} (hy : y ∈ W') : DifferentiableWithinAt ℝ g W' y := (sg.differentiableOn (by norm_num)) y hy
    have wide {h : Plane → ℝ} {y : Plane} (hy : y ∈ W') (dh : DifferentiableWithinAt ℝ h W' y) : DifferentiableWithinAt ℝ h D y :=
      dh.mono_of_mem_nhdsWithin (by rw [← ring_nhds (D := D) hy.2]; exact self_mem_nhdsWithin)
    refine ⟨?_,fun θ hθ => ?_⟩
    · have cy : Continuous fun θ => R • cutNormal θ :=
        ((Real.continuous_cos.prodMk Real.continuous_sin).const_smul R : Continuous fun θ => R • ((Real.cos θ,Real.sin θ) : Plane))
      have c₁ := (sg.continuousOn_fderivWithin uW' le_rfl).comp cy.continuousOn fun θ hθ => mR hθ
      have c₂ := sg.continuousOn.comp cy.continuousOn fun θ hθ => mR hθ
      refine (c₂.prodMk ((c₁.clm_apply (continuousOn_const (c := ((1,0) : Plane)))).prodMk
        (c₁.clm_apply (continuousOn_const (c := ((0,1) : Plane)))))).congr fun θ hθ => ?_
      unfold heightJet
      rw [eD (mR hθ) (dg (mR hθ))]
      rfl
    · set y := R • cutNormal θ
      have hy : y ∈ W' := mR hθ
      obtain ⟨hx,ex,nx⟩ := inv y hy
      have seg : segment ℝ (s y) y ⊆ W := fun z hz => by
        refine ⟨cD.segment_subset hx.1 hy.1 hz,ring_shift (x := y) (t := e) ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩ ?_⟩
        rw [segment_symm] at hz
        rw [norm_sub_rev]
        exact (norm_sub_le_of_mem_segment hz).trans (by exact nx)
      obtain ⟨v₁,T',B₁,h₁,h₂,h₃,h₄⟩ := jets (s y) hx
      obtain ⟨-,-,B₂,-,h₅,-,h₆⟩ := jets y (sub hy)
      have l := lip _ _ seg
      rw [h₂.fderivWithin (uW _ hx),h₅.fderivWithin (uW _ (sub hy))] at l
      have l' : ‖B₁-B₂‖ ≤ N/r₀*e := l.trans (mul_le_mul_of_nonneg_left nx (by positivity))
      have nG := dG hx h₂ h₃
      obtain ⟨B,eB,nB,-⟩ := near_equiv (A := planeProjection.comp T') fun v =>
        (nG v).trans (mul_le_mul_of_nonneg_right δ8 (norm_nonneg _))
      have dG' : HasFDerivWithinAt G (B : Plane →L[ℝ] Plane) W (s y) := by
        rw [eB]; exact (planeProjection.hasFDerivAt).comp_hasFDerivWithinAt _ h₁
      have ds := (ring_inverse_deriv cs inv' hy dG').mono (inter_subset_left : W' ⊆ D)
      have d₁ : HasFDerivWithinAt g ((thirdL.comp T').comp (B.symm : Plane →L[ℝ] Plane)) W' y :=
        ((thirdL.hasFDerivAt).comp_hasFDerivWithinAt _ h₁).comp y ds fun z hz => (inv' z hz).1
      have d₂ : HasFDerivWithinAt f (thirdL.comp B₂) W' y := by
        refine (((thirdL.hasFDerivAt).comp_hasFDerivWithinAt y h₅).mono sub).congr (fun z hz => ?_) ?_
        · change f z = thirdL (κ (Φ z))
          rw [base z (sub hz)]; exact (flatGraph_parts f z).2.symm
        · change f y = thirdL (κ (Φ y))
          rw [base y (sub hy)]; exact (flatGraph_parts f y).2.symm
      have NN : N ≤ N^2 := by nlinarith
      refine ⟨wide hy (dg hy),?_,?_⟩
      · have q : ‖κ (Φ (s y))-κ (Φ y)‖ ≤ N*‖s y-y‖ :=
          (convex_segment (s y) y).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := κ ∘ Φ)
            (f' := fderivWithin ℝ (κ ∘ Φ) W) (fun z hz => by
              obtain ⟨-,-,B₃,-,h,-⟩ := jets z (seg hz)
              rw [h.fderivWithin (uW z (seg hz))]; exact h.mono seg) (fun z hz => by
              obtain ⟨-,-,B₃,-,h,-,n⟩ := jets z (seg hz)
              rw [h.fderivWithin (uW z (seg hz))]; exact n) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
        have ef : f y = thirdL (κ (Φ y)) := by rw [base y (sub hy)]; exact (flatGraph_parts f y).2.symm
        rw [ef]
        change |thirdL (κ (Γ (s y)))-thirdL (κ (Φ y))| ≤ _
        rw [← map_sub]
        refine (thirdL_norm _).trans ((norm_sub_le_norm_sub_add_norm_sub _ (κ (Φ (s y))) _).trans ((add_le_add v₁
          (q.trans (mul_le_mul_of_nonneg_left nx (by linarith)))).trans ?_))
        calc N*μ+N*e = (N+N^2)*μ := by simp only [e]; ring
          _ ≤ 20*N^2*μ := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg N]) μ0
      · have e₁ : fderivWithin ℝ g D y = (thirdL.comp T').comp (B.symm : Plane →L[ℝ] Plane) := by
          rw [eD hy (dg hy)]; exact d₁.fderivWithin (uW' y hy)
        have e₂ : fderivWithin ℝ f D y = thirdL.comp B₂ := by
          rw [eD hy d₂.differentiableWithinAt]; exact d₂.fderivWithin (uW' y hy)
        have key (v : Plane) (hv : ‖v‖ ≤ 1) : |fderivWithin ℝ g D y v-fderivWithin ℝ f D y v| ≤ 20*N^2*μ/R := by
          rw [e₁,e₂]
          change |thirdL (T' (B.symm v))-thirdL (B₂ v)| ≤ _
          set w := B.symm v with hw
          have wn : ‖w‖ ≤ 2 := (nB v).trans (by linarith)
          have ew : planeProjection (T' w) = v := by
            have : (B : Plane →L[ℝ] Plane) w = v := B.apply_symm_apply v
            rw [eB] at this; exact this
          have wv : ‖w-v‖ ≤ N*(μ/r₀)*2 := by
            have := nG w
            rw [ew,norm_sub_rev] at this
            exact this.trans (mul_le_mul_of_nonneg_left wn (by positivity))
          have split : T' w-B₂ v = (T'-B₁) w+B₁ (w-v)+(B₁-B₂) v := by
            simp only [sub_apply,map_sub]; abel
          have b₁ : ‖(T'-B₁) w‖ ≤ N*(μ/r₀)*2 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₃ wn (norm_nonneg _) (by positivity))
          have b₂ : ‖B₁ (w-v)‖ ≤ N*(N*(μ/r₀)*2) := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₄ wv (norm_nonneg _) (by linarith))
          have b₃ : ‖(B₁-B₂) v‖ ≤ N/r₀*e*1 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul l' hv (norm_nonneg _) (by positivity))
          rw [← map_sub]
          refine (thirdL_norm _).trans ?_
          rw [split]
          refine (norm_add₃_le.trans (add_le_add (add_le_add b₁ b₂) b₃)).trans ?_
          have r : μ/r₀ ≤ 3*μ/R := by
            rw [div_le_div_iff₀ h₀ R0]
            nlinarith
          calc N*(μ/r₀)*2+N*(N*(μ/r₀)*2)+N/r₀*e*1 = (2*N+3*N^2)*(μ/r₀) := by simp only [e]; ring
            _ ≤ 5*N^2*(3*μ/R) := mul_le_mul (by linarith) r δ0 (by positivity)
            _ ≤ 20*N^2*μ/R := by
              rw [← mul_div_assoc]
              exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sq_nonneg N) μ0]) R0.le
        exact max_le (key _ (by simp [Prod.norm_def])) (key _ (by simp [Prod.norm_def]))
  · have pp := Real.pi_pos
    have p0 : 0 < p := by rcases kind with ⟨-,-,rfl⟩ | ⟨-,-,rfl⟩ <;> linarith
    have sI : Icc (-p) p ⊆ I := by
      rcases kind with ⟨-,rfl,-⟩ | ⟨-,rfl,rfl⟩
      · exact subset_univ _
      · exact subset_rfl
    have uI : UniqueDiffOn ℝ I := by
      rcases kind with ⟨-,rfl,-⟩ | ⟨-,rfl,-⟩
      · exact uniqueDiffOn_univ
      · exact uniqueDiffOn_Icc (by linarith)
    have lev : ∀ φ ∈ I, 2*e < c φ ∧ c φ • cutNormal φ ∈ W' ∧ flatRadius (G (c φ • cutNormal φ)) = R := by
      obtain ⟨c₀,-,h⟩ := radial_level uI near (R := R) (a := r₀) (b := 4*r₀) (fun φ hφ r hr => ⟨mI hφ (h₀.trans hr.1).le,by
        rw [mem_ring_cut (h₀.trans hr.1)]; exact hr⟩) e0 (by linarith) h₀ (by linarith) (by linarith)
      intro φ hφ
      obtain ⟨b₁,b₂⟩ := h φ hφ
      have m : c₀ φ ∈ Ioo r₀ (4*r₀) := ⟨by linarith [b₁.1],by linarith [b₁.2]⟩
      have v := (b₂ _ m).mpr rfl
      have ec : c₀ φ = c φ := ((hc.2 φ hφ).2 _ ⟨by linarith [m.1],m.2⟩).mp v
      rw [← ec]
      exact ⟨by linarith [b₁.1],⟨mI hφ (h₀.trans m.1).le,by
        rw [mem_ring_cut (h₀.trans m.1)]; exact ⟨by linarith [b₁.1],by linarith [b₁.2]⟩⟩,v⟩
    have main := curve_is_circle hK uD p0 sub (reg.of_le (by norm_num)) inj near cs inv' back hRI R0 hc.1 fun φ hφ => lev φ (sI hφ)
    rw [main,turned_ends kind (fun h => ?_) (fun h φ hφ => ?_) (cutDensity_periodic K _ D R)]
    · refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le (by linarith)] at hθ
      have hy := mR (sI hθ)
      have ev : (Γ ∘ s) =ᶠ[𝓝[D] (R • cutNormal θ)] fun y => S (flatGraph g y) := by
        rw [← ring_nhds (D := D) hy.2]
        filter_upwards [self_mem_nhdsWithin] with y hy using (eg hy).symm
      simp only [cutDensity]
      rw [ev.fderivWithin_eq (eg hy).symm,show (Γ ∘ s) (R • cutNormal θ) = S (flatGraph g (R • cutNormal θ)) from (eg hy).symm]
    · rcases kind with ⟨-,rfl,-⟩ | ⟨h',-,-⟩
      · have := hc.periodic (-Real.pi)
        rwa [show -Real.pi+2*Real.pi = Real.pi by ring] at this
      · exact (univ_ne_half (h.symm.trans h')).elim
    · have pI : φ ∈ I := sI (by rcases hφ with rfl | rfl <;> constructor <;> linarith)
      refine edge h _ (sub (lev φ pI).2.1) ?_
      rcases kind with ⟨h',-,-⟩ | ⟨-,-,rfl⟩
      · exact (univ_ne_half (h'.symm.trans h)).elim
      · rcases hφ with rfl | rfl <;> simp [cutNormal]

end SteklovLean.Realization.Flux
