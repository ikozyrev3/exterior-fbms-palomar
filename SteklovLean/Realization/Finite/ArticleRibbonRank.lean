module

public import SteklovLean.Realization.Finite.ArticlePeriodPairing
public import SteklovLean.Realization.Finite.ArticleRibbonCover
public import SteklovLean.Realization.Finite.ArticleRibbonRelations

@[expose] public section

/-! The first Betti number of a capped three-sheet ribbon surface. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.CartesianCap
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial unitInterval

variable {X : TopCat.{0}}

theorem Represents.add {F G : ∀ {x y : X}, Path x y → ℝ} {l m : firstModule X →ₗ[ℚ] ℝ}
    (h : Represents X F l) (g : Represents X G m) :
    Represents X (fun p => F p + G p) (l+m) := by
  obtain ⟨P,hp,hl⟩ := h
  obtain ⟨Q,hq,hm⟩ := g
  refine ⟨P+Q,fun a => ?_,?_⟩
  · rw [Preadditive.comp_add,hp,hq]
    exact (map_add realEdge _ _).symm
  · rw [Preadditive.comp_add,← hl,← hm,← Preadditive.comp_add]
    rfl

/-- Multiplication by a real number on the coefficient module. -/
def realScale (t : ℝ) : liftedReal.{0} ⟶ liftedReal.{0} :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((LinearMap.lsmul ℝ ℝ t).restrictScalars ℚ |>.comp ULift.moduleEquiv.toLinearMap))

theorem realEdge_scale (t x : ℝ) : realEdge x ≫ realScale t = realEdge (t*x) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply ULift.ext
  change t * (z.down • x) = z.down • (t*x)
  exact (mul_smul_comm _ _ _)

theorem Represents.smul {F : ∀ {x y : X}, Path x y → ℝ} {l : firstModule X →ₗ[ℚ] ℝ}
    (h : Represents X F l) (t : ℝ) : Represents X (fun p => t * F p) (t • l) := by
  obtain ⟨P,hp,hl⟩ := h
  refine ⟨P ≫ realScale t,fun a => ?_,?_⟩
  · rw [← Category.assoc,hp]
    exact realEdge_scale t _
  · rw [← Category.assoc,← hl,Category.assoc]
    rfl

end SteklovLean.Realization.Finite.CartesianCap

namespace SteklovLean.Realization.Finite.BridgeScale
open CartesianCap DistinctRibbon SameGapBandDart CategoryTheory
open scoped Cardinal

/-- Sheets joined by a band of the three-sheet pattern. -/
def ribbonEnds {n m : ℕ} (x : Fin (n+m)) (up : Bool) : Fin 3 :=
  match finSumFinEquiv.symm x with
  | .inl _ => if up then 1 else 0
  | .inr _ => if up then 2 else 1

@[simp] theorem ribbonEnds_inl {n m : ℕ} (i : Fin n) (up : Bool) :
    ribbonEnds (finSumFinEquiv (.inl i) : Fin (n+m)) up = if up then 1 else 0 := by
  simp only [ribbonEnds,Equiv.symm_apply_apply]

@[simp] theorem ribbonEnds_inr {n m : ℕ} (j : Fin m) (up : Bool) :
    ribbonEnds (finSumFinEquiv (.inr j) : Fin (n+m)) up = if up then 2 else 1 := by
  simp only [ribbonEnds,Equiv.symm_apply_apply]

variable {N K : ℕ} {a : Fin (K+1) ↪ Fin (N+1)} {e : Equiv.Perm (Fin (K+1))}

/-- Integral solutions of the cycle relations are realized by periods. -/
def realizesCocycles {Y : Type} [TopologicalSpace Y] (a : Fin (K+1) ↪ Fin (N+1))
    (e : Equiv.Perm (Fin (K+1))) (U : Fin 3 → Set Y) (B : Fin (N+1+(K+1)) → Set Y) : Prop :=
  ∀ z : Fin (N+1+(K+1)) → ℤ, (∀ q, cycleSum a e (fun x => (z x : ℚ)) q = 0) →
    ∃ F : ∀ {x y : Y}, Path x y → ℝ, realPathPeriod (TopCat.of Y) F ∧
      bandJumps ribbonEnds U B F fun x => (z x : ℝ)

/-- Rational solutions span a space whose real rank is at least its rational dimension. -/
theorem real_independent {ι E : Type} [Fintype ι] {v : ι → E → ℚ} (h : LinearIndependent ℚ v) :
    LinearIndependent ℝ fun i x => (v i x : ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hne
  obtain ⟨φ,hφ⟩ : ∃ φ : ℝ →ₗ[ℚ] ℚ, φ (c i) ≠ 0 := by
    by_contra! all
    exact hne ((Module.forall_dual_apply_eq_zero_iff ℚ (c i)).mp all)
  refine hφ (Fintype.linearIndependent_iff.mp h (fun i => φ (c i)) (funext fun x => ?_) i)
  have := congrArg φ (congrFun hc x)
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,map_sum,map_zero] at this ⊢
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show c i * (v i x : ℝ) = (v i x) • c i by rw [Rat.smul_def,mul_comm],map_smul,smul_eq_mul,
    mul_comm]

theorem ribbon_rank {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [ChartedSpace (ℝ × ℝ) Y]
    [PathConnectedSpace Y] {U : Fin 3 → Set Y} {B : Fin (N+1+(K+1)) → Set Y}
    {C : Cycles a e → Set Y} {Ed A : SameGapBandDart (N+1) (K+1) → Set Y}
    (H : RibbonCover ribbonEnds (face a e) (fun d => (physicalSideLabels d).1) dartRev U B C Ed A)
    (fin : firstRationalRank Y < ℵ₀) {γ b : ℕ} (h₁ : N+1 = γ+b) (h₂ : K+1 = γ+1)
    (real : realizesCocycles a e U B) : firstRationalRank Y = ↑(2*γ) := by
  classical
  let X := TopCat.of Y
  let W := firstModule X →ₗ[ℚ] ℝ
  let _ : Module.Finite ℚ (firstModule X) := Module.rank_lt_aleph0_iff.mp fin
  obtain ⟨wf,wr⟩ := real_dual_rank X
  have bij := face_bijective a e (Nat.succ_pos N) (Nat.succ_pos K)
  let S : Submodule ℝ (Fin (N+1+(K+1)) → ℝ) := normalizedCocycles a e 0 0
  have memS (y) : y ∈ S ↔ (∀ q, cycleSum a e y q = 0) ∧ y (finSumFinEquiv (.inl 0)) = 0 ∧
      y (finSumFinEquiv (.inr 0)) = 0 := by
    change cycleMap a e 0 0 y = 0 ↔ _
    rw [Prod.ext_iff,Prod.ext_iff,funext_iff]
    rfl
  let R : Submodule ℝ (W × (Fin (N+1+(K+1)) → ℝ)) :=
    { carrier := {p | ∃ F : ∀ {x y : Y}, Path x y → ℝ, realPathPeriod X F ∧ Represents X F p.1 ∧
        bandJumps ribbonEnds U B F p.2 ∧ p.2 ∈ S}
      zero_mem' := by
        refine ⟨fun _ => 0,⟨fun _ _ => (add_zero 0).symm,fun _ _ _ => rfl⟩,
          ⟨0,fun _ => ?_,?_⟩,⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,?_,?_,?_,?_⟩,S.zero_mem⟩
        · rw [Limits.comp_zero]
          exact (map_zero realEdge).symm
        · rw [Limits.comp_zero]
          rfl
        · exact fun _ _ _ _ _ => (sub_zero 0).symm
        · exact fun _ _ _ _ _ => (sub_zero 0).symm
        · exact fun _ _ _ _ _ => (add_zero 0).symm
        · exact fun _ => (sub_zero 0).symm
      add_mem' := by
        rintro p q ⟨F,⟨f1,f2⟩,f3,f4,f5⟩ ⟨G,⟨g1,g2⟩,g3,g4,g5⟩
        refine ⟨fun p => F p + G p,⟨fun p q => ?_,fun p q h => ?_⟩,f3.add g3,f4.add g4,
          S.add_mem f5 g5⟩
        · have a : F (p.trans q) = F p + F q := f1 p q
          have b : G (p.trans q) = G p + G q := g1 p q
          change F (p.trans q) + G (p.trans q) = _
          rw [a,b]
          ring
        · have a : F p = F q := f2 p q h
          have b : G p = G q := g2 p q h
          change F p + G p = F q + G q
          rw [a,b]
      smul_mem' := by
        rintro t p ⟨F,⟨f1,f2⟩,f3,f4,f5⟩
        refine ⟨fun p => t * F p,⟨fun p q => ?_,fun p q h => ?_⟩,f3.smul t,f4.smul t,
          S.smul_mem t f5⟩
        · have a : F (p.trans q) = F p + F q := f1 p q
          change t * F (p.trans q) = _
          rw [a]
          ring
        · exact congrArg (t * ·) (show F p = F q from f2 p q h) }
  -- normalization by constants on the sheets
  have normalize {F : ∀ {x y : Y}, Path x y → ℝ} (per : realPathPeriod X F)
      {y : Fin (N+1+(K+1)) → ℝ} (h : bandJumps ribbonEnds U B F y) :
      ∃ y' ∈ S, bandJumps ribbonEnds U B F y' := by
    let k : Fin 3 → ℝ := ![0,-y (finSumFinEquiv (.inl 0)),
      -y (finSumFinEquiv (.inl 0)) - y (finSumFinEquiv (.inr 0))]
    refine ⟨_,(memS _).mpr ⟨fun q => ?_,?_,?_⟩,h.shift k⟩
    · exact H.cycle_relation bij per.1 per.2 (h.shift k) q
    · rw [ribbonEnds_inl,ribbonEnds_inl]
      change y _ + (-y _ - 0) = 0
      ring
    · rw [ribbonEnds_inr,ribbonEnds_inr]
      change y _ + (-y _ - y _ - -y _) = 0
      ring
  let p1 : R →ₗ[ℝ] W := (LinearMap.fst ℝ W _).comp R.subtype
  let p2 : R →ₗ[ℝ] S := ((LinearMap.snd ℝ W _).comp R.subtype).codRestrict S (by
    rintro ⟨p,F,_,_,_,h⟩
    exact h)
  have s1 : Function.Surjective p1 := by
    intro l
    obtain ⟨F,add,hom,rep⟩ := real_periods X l
    obtain ⟨y,hy⟩ := H.exists_jumps F add hom
    obtain ⟨y',m,hy'⟩ := normalize ⟨add,hom⟩ hy
    exact ⟨⟨(l,y'),F,⟨add,hom⟩,rep,hy',m⟩,rfl⟩
  have i1 : Function.Injective p1 := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨⟨l,y⟩,F,⟨add,hom⟩,rep,hy,m⟩ h
    change l = 0 at h
    subst l
    obtain ⟨g,hg⟩ := (real_exact X F add 0 rep).mp rfl
    obtain ⟨k,hk⟩ := H.jumps_of_exact hy hg
    obtain ⟨_,m1,m2⟩ := (memS y).mp m
    change ∀ e, y e = _ at hk
    change y _ = 0 at m1
    change y _ = 0 at m2
    rw [hk,ribbonEnds_inl,ribbonEnds_inl] at m1
    rw [hk,ribbonEnds_inr,ribbonEnds_inr] at m2
    refine Subtype.ext (Prod.ext rfl (funext fun x => ?_))
    change y x = 0
    rw [hk]
    obtain ⟨x,rfl⟩ := finSumFinEquiv.surjective x
    rcases x with i|j
    · rw [ribbonEnds_inl,ribbonEnds_inl]
      exact m1
    · rw [ribbonEnds_inr,ribbonEnds_inr]
      exact m2
  have i2 : Function.Injective p2 := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨⟨l,y⟩,F,⟨add,hom⟩,rep,hy,m⟩ h
    have h' : y = 0 := congrArg Subtype.val h
    subst y
    have hl : l = 0 := (real_exact X F add l rep).mpr (H.exact_of_zero add hom hy)
    subst l
    rfl
  let w := LinearEquiv.ofBijective p1 ⟨i1,s1⟩
  have dS : Module.finrank ℝ S = 2*γ := normalizedCocycles_finrank a e 0 0 h₁ h₂
  have rf : Module.Finite ℝ R := Module.Finite.of_injective p2 i2
  have up : Module.finrank ℝ R ≤ 2*γ := dS ▸ LinearMap.finrank_le_finrank_of_injective i2
  have low : 2*γ ≤ Module.finrank ℝ R := by
    let SQ : Submodule ℚ (Fin (N+1+(K+1)) → ℚ) := normalizedCocycles a e 0 0
    have dQ : Module.finrank ℚ SQ = 2*γ := normalizedCocycles_finrank a e 0 0 h₁ h₂
    let β := Module.finBasis ℚ SQ
    have ind : LinearIndependent ℚ fun i => (β i : Fin (N+1+(K+1)) → ℚ) :=
      β.linearIndependent.map' SQ.subtype (Submodule.ker_subtype _)
    have lift (i) : ∃ r : R, ∃ t : ℝ, t ≠ 0 ∧
        r.val.2 = t • fun x => ((β i : Fin (N+1+(K+1)) → ℚ) x : ℝ) := by
      let v := (β i : Fin (N+1+(K+1)) → ℚ)
      obtain ⟨t,ht⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
        (Finset.univ.image v)
      choose z hz using fun x => ht (v x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      have ez (x) : ((z x : ℤ) : ℚ) = (t : ℤ) * v x := by simpa using hz x
      have mem : (fun x => ((z x : ℤ) : ℚ)) ∈ SQ := by
        rw [show (fun x => ((z x : ℤ) : ℚ)) = ((t : ℤ) : ℚ) • v from funext ez]
        exact SQ.smul_mem _ (β i).property
      have mem' := (Prod.ext_iff.mp (show cycleMap a e 0 0 _ = 0 from mem))
      have rel (q) : cycleSum a e (fun x => ((z x : ℤ) : ℚ)) q = 0 := congrFun mem'.1 q
      obtain ⟨F,per,hF⟩ := real z rel
      obtain ⟨l,rep,_⟩ := real_descent X F per.1 per.2
      have q1 : ((z (finSumFinEquiv (.inl 0)) : ℤ) : ℚ) = 0 := (Prod.ext_iff.mp mem'.2).1
      have q2 : ((z (finSumFinEquiv (.inr 0)) : ℤ) : ℚ) = 0 := (Prod.ext_iff.mp mem'.2).2
      refine ⟨⟨(l,fun x => (z x : ℝ)),F,per,rep,hF,(memS _).mpr
        ⟨H.cycle_relation bij per.1 per.2 hF,show ((z _ : ℤ) : ℝ) = 0 by exact_mod_cast q1,
          show ((z _ : ℤ) : ℝ) = 0 by exact_mod_cast q2⟩⟩,
        ((t : ℤ) : ℝ),by exact_mod_cast nonZeroDivisors.coe_ne_zero t,funext fun x => ?_⟩
      change (z x : ℝ) = (t : ℤ) * ((v x : ℚ) : ℝ)
      exact_mod_cast ez x
    choose r t ht hr using lift
    have indR : LinearIndependent ℝ r := by
      apply LinearIndependent.of_comp ((LinearMap.snd ℝ W _).comp R.subtype)
      have := (real_independent ind).units_smul fun i => Units.mk0 (t i) (ht i)
      convert this using 1
      funext i
      exact hr i
    have := indR.fintype_card_le_finrank
    rwa [Fintype.card_fin,dQ] at this
  have dim : Module.finrank ℝ W = 2*γ := w.finrank_eq.symm.trans (le_antisymm up low)
  rw [← dim]
  exact wr.symm

end SteklovLean.Realization.Finite.BridgeScale
