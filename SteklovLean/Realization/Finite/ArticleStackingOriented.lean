module

public import SteklovLean.Realization.Finite.ArticleSheetCollarSign
public import SteklovLean.Realization.Finite.ArticleStackingAttachment
public import SteklovLean.Realization.Finite.ArticleStackingBridgeNormal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The alternating normals of the sheets extend over the half bridges to one
continuous unit normal of the stacked surface. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
private abbrev Plane := ℝ × ℝ

theorem stackSurface_oriented {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
    {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ : ℝ} {u : ℕ → stackCylinder → ℝ}
    {D : (i : ℕ) → Fin (N i) → StackHalfBridge} (hρ : 0 < ρ) (hsmall : 4*ρ < 1)
    (sep : ∀ k, ∀ J l : stackMarks ell N k, l ≠ J →
      31*ρ ≤ centreDistance (stackCentre a l) (stackCentre a J))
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
    (nor : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).hasNormal ρ)
    (graphs : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a ell ρ i) g₁ ((D i j).outer (-1)) ∧
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a ell ρ (i+1)) g₂
        ((D i j).outer 1)) :
    ∃ ν, unitNormalOn (stackSurface a o p ell ρ u D) ν ∧
      ∀ k ∈ Finset.Icc 1 ell, ∀ q ∈ stackCut a o p ell ρ k (u k), ∀ (y : ℝ × ℝ)
        (Φ : ℝ × ℝ → ExteriorAmbient), y.1 = q.1 → (y.2 : AddCircle (2*Real.pi)) = q.2 →
        sheetExt (u k) y Φ →
        ν (outerSheet (4/5) (u k) q) = (-1:ℝ)^k • unitCross (fderiv ℝ Φ y) := by
  let sheet := fun k => outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k)
  let patch := fun x : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
    (D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)
  have hsheet (k : Finset.Icc 1 ell) := sheet_unitNormal (emb k k.property) (reg k k.property)
  choose νs hνs vals using hsheet
  have hsign (x : Σ i : Finset.Ioo 0 ell, Fin (N i)) :=
    unitCross_isometry (stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
  choose δ hδ sgn using hsign
  have hbr (x : Σ i : Finset.Ioo 0 ell, Fin (N i)) : ∃ β, unitNormalOn (patch x) β ∧
      ∀ e : ℝ, |e| = 1 → ∀ y ∈ halfCollar ρ,
        stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2) (chartGraph ((D x.1 x.2).collar ρ e) y) ∈
          patch x →
        β (stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2) (chartGraph ((D x.1 x.2).collar ρ e) y)) =
          e • stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)
            (upNormal ρ ((D x.1 x.2).collar ρ e) y) := by
    obtain ⟨_,μ,hμ,val⟩ := nor x.1 x.1.property x.2
    obtain ⟨β,hβ,vβ⟩ := hμ.isometry (stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
    refine ⟨β,hβ,fun e he y hy hm => ?_⟩
    obtain ⟨z,hz,ez⟩ := hm
    have ez' := (stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)).injective ez
    rw [← ez',vβ z hz,ez',val e he y hy,map_smul]
  choose β hβ vβ using hbr
  -- one contact arc
  have key (x : Σ i : Finset.Ioo 0 ell, Fin (N i)) (k : Finset.Icc 1 ell)
      (hik : x.1.val = k.val-1 ∨ x.1.val = k.val) (e : ℝ) (he : |e| = 1)
      {g : Plane → stackCylinder}
      (G : stackSheetGraph (a x.1 x.2) (o x.1 x.2) (p x.1 x.2) ρ (u k) (stackBase a ell ρ k) g
        ((D x.1 x.2).outer e)) (X : ExteriorAmbient) (hX : X ∈ patch x)
      (hm : X ∈ range ((D x.1 x.2).arc ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2) e)) :
      ∃ v : ExteriorAmbient, νs k X = δ x • v ∧ β x X = e • v := by
    obtain ⟨φ,rfl⟩ := hm
    let y := collarRay ρ φ
    have hy : y ∈ halfAnnulus ρ := collarRay_mem hρ φ
    have hr : articlePregluingRadiusSq y = (4*ρ)^2 := by
      simp only [articlePregluingRadiusSq,y,collarRay,ray]
      linear_combination (4*ρ)^2 * Real.cos_sq_add_sin_sq φ.val
    have hyc : y ∈ halfCollar ρ := by
      refine ⟨hy.1,?_,hr.le⟩
      rw [hr]
      nlinarith
    have io := Finset.mem_Ioo.mp x.1.property
    let J : stackMarks ell N k := ⟨⟨⟨x.1.val,io.2⟩,io.1,hik⟩,x.2⟩
    have hq : g y ∈ stackCut a o p ell ρ k (u k) :=
      stackSheetGraph.cut_mem (J := J) hρ G (fun l hl => sep k J l hl) hy hr.ge
    obtain ⟨Φ,hΦ,_⟩ := reg k k.property (g y) hq
    obtain ⟨m1,m2⟩ := (G.framed hsmall).normal_match (by norm_num) (by norm_num) hρ hsmall hy hr hΦ
      (tailHeight (D x.1 x.2).χ (D x.1 x.2).a (D x.1 x.2).k (D x.1 x.2).c e (D x.1 x.2).B)
      ((nor x.1 x.1.property x.2).1 e he).1 (hδ x) (sgn x)
    have ex : (D x.1 x.2).arc ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2) e φ =
        outerSheet (4/5) (u k) (g y) := G.graph y hy
    refine ⟨stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2) (upNormal ρ ((D x.1 x.2).collar ρ e) y),
      ?_,?_⟩
    · rw [ex]
      exact (vals k (g y) hq (cylinderLift (g y) (g y)) Φ rfl
        (congrArg Prod.snd (cylinderLift_coe (g y) (g y))) hΦ).trans m2
    · have h1 : stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)
          (chartGraph ((D x.1 x.2).collar ρ e) y) =
          (D x.1 x.2).arc ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2) e φ := m1.trans ex.symm
      rw [← h1]
      exact vβ x e he y hyc (by rw [h1]; exact hX)
  have pow_abs (k : ℕ) : |(-1:ℝ)^k| = 1 := by rw [abs_pow,abs_neg,abs_one,one_pow]
  have dd (x) : δ x * δ x = 1 := by nlinarith [sq_abs (δ x),hδ x]
  let P : (Finset.Icc 1 ell ⊕ Σ i : Finset.Ioo 0 ell, Fin (N i)) → Set ExteriorAmbient :=
    Sum.elim (fun k => sheet k) patch
  let n : (Finset.Icc 1 ell ⊕ Σ i : Finset.Ioo 0 ell, Fin (N i)) → ExteriorAmbient → ExteriorAmbient :=
    Sum.elim (fun k X => (-1:ℝ)^k.val • νs k X)
      (fun x X => ((-1:ℝ)^(x.1.val+1) * δ x) • β x X)
  have mixed (k : Finset.Icc 1 ell) (x : Σ i : Finset.Ioo 0 ell, Fin (N i)) (X : ExteriorAmbient)
      (h1 : X ∈ sheet k) (h2 : X ∈ patch x) :
      (-1:ℝ)^k.val • νs k X = ((-1:ℝ)^(x.1.val+1) * δ x) • β x X := by
    obtain ⟨c1,c2,c3⟩ := cont x.1 x.1.property x.2
    obtain ⟨g₁,g₂,G₁,G₂⟩ := graphs x.1 x.1.property x.2
    obtain ⟨k,hk⟩ := k
    by_cases e1 : k = x.1.val
    · subst e1
      have hm : X ∈ range ((D x.1 x.2).arc ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2) (-1)) :=
        c1 ▸ ⟨h2,h1⟩
      obtain ⟨v,v1,v2⟩ := key x ⟨x.1.val,hk⟩ (Or.inr rfl) (-1) (by simp) G₁ X h2 hm
      rw [v1,v2,smul_smul,smul_smul]
      congr 1
      ring
    by_cases e2 : k = x.1.val+1
    · subst e2
      have hm : X ∈ range ((D x.1 x.2).arc ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2) 1) :=
        c2 ▸ ⟨h2,h1⟩
      obtain ⟨v,v1,v2⟩ := key x ⟨x.1.val+1,hk⟩ (Or.inl (by simp)) 1 (by simp) G₂ X h2 hm
      rw [v1,v2,one_smul,smul_smul]
    exact absurd h1 (disjoint_left.mp (c3 k hk e1 e2) h2)
  obtain ⟨ν,hν,val⟩ := unitNormalOn_glue (P := P) (by
      rintro (k|x)
      · exact cl k k.property
      · exact pc x.1 x.1.property x.2) n (by
      rintro (k|x)
      · exact (hνs k).sign (pow_abs k)
      · exact (hβ x).sign (by rw [abs_mul,pow_abs,hδ,one_mul])) (by
      rintro (k|x) (l|y) X h1 h2
      · by_cases e : k = l
        · rw [e]
        · exact absurd h2 (disjoint_left.mp
            (sd k k.property l l.property fun h => e (Subtype.ext h)) h1)
      · exact mixed k y X h1 h2
      · exact (mixed l x X h2 h1).symm
      · by_cases e : x = y
        · rw [e]
        · exact absurd h2 (disjoint_left.mp (pd e) h1))
  have eq : ⋃ j, P j = stackSurface a o p ell ρ u D := by
    rw [iUnion_sumElim]
    unfold stackSurface
    congr 1
    rw [iUnion_sigma]
  refine ⟨ν,eq ▸ hν,fun k hk q hq y Φ h1 h2 h3 => ?_⟩
  rw [val (.inl ⟨k,hk⟩) _ ⟨q,hq,rfl⟩]
  change (-1:ℝ)^k • νs ⟨k,hk⟩ _ = _
  rw [vals ⟨k,hk⟩ q hq y Φ h1 h2 h3]

end SteklovLean.Realization.Finite.BridgeScale
