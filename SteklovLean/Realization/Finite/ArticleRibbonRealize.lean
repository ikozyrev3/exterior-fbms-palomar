module

public import SteklovLean.Realization.Finite.ArticleAngleIncrement
public import SteklovLean.Realization.Finite.ArticleJoinedCircles
public import SteklovLean.Realization.Finite.ArticleRibbonRank

@[expose] public section

/-! Integral solutions of the cycle relations come from circle valued maps. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open DistinctRibbon CartesianCap

/-- A family of integers with zero sum on every orbit is a difference along the orbits. -/
theorem orbit_potential {D : Type} [Fintype D] [DecidableEq D] (s : D → D)
    (hs : Function.Injective s) [DecidableEq (Quotient (orbits s))] (w : D → ℤ)
    (h : ∀ q, ∑ d, (if Quotient.mk (orbits s) d = q then w d else 0) = 0) :
    ∃ m : D → ℤ, ∀ d, m (s d) = m d + w d := by
  classical
  have fwd (i : D) (k : ℕ) : Quotient.mk (orbits s) (s^[k] i) = Quotient.mk (orbits s) i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',← ih]
      exact (Quotient.sound (Relation.EqvGen.rel (s^[k] i) (s (s^[k] i)) rfl)).symm
  let r := fun d : D => (Quotient.mk (orbits s) d).out
  have per (d : D) : 0 < Function.minimalPeriod s d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hs.mem_periodicPts d)
  have ex (d) : ∃ k, k < Function.minimalPeriod s (r d) ∧ s^[k] (r d) = d := by
    obtain ⟨k,hk,e⟩ := orbits_iterate s hs (Quotient.out_eq (Quotient.mk (orbits s) d))
    exact ⟨k,hk,e.symm⟩
  choose k hk hk' using ex
  let S := fun (x : D) (n : ℕ) => ∑ i ∈ Finset.range n, w (s^[i] x)
  have full (x : D) : S x (Function.minimalPeriod s x) = 0 := by
    rw [← h (Quotient.mk _ x),← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => s^[i] x) (fun i _ => ?_) (fun i hi j hj e => ?_)
      (fun d hd => ?_) (fun _ _ => rfl)
    · simp [fwd]
    · exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp hi)
        (Finset.mem_range.mp hj) e
    · obtain ⟨n,hn,e⟩ := orbits_iterate s hs (Finset.mem_filter.mp hd).2.symm
      exact ⟨n,Finset.mem_range.mpr hn,e.symm⟩
  refine ⟨fun d => S (r d) (k d),fun d => ?_⟩
  have er : r (s d) = r d := congrArg Quotient.out (fwd d 1)
  have st : S (r d) (k d + 1) = S (r d) (k d) + w d := by
    simp only [S]
    rw [Finset.sum_range_succ,hk']
  rw [← st]
  change S (r (s d)) (k (s d)) = _
  have e1 : s^[k (s d)] (r d) = s d := by rw [← er]; exact hk' (s d)
  have e2 : s^[k d + 1] (r d) = s d := by rw [Function.iterate_succ_apply',hk']
  have b1 : k (s d) < Function.minimalPeriod s (r d) := er ▸ hk (s d)
  rw [er]
  rcases (Nat.succ_le_of_lt (hk d)).lt_or_eq with b2|b2
  · rw [Function.iterate_injOn_Iio_minimalPeriod b1 b2 (e1.trans e2.symm)]
  · have b2' : k d + 1 = Function.minimalPeriod s (r d) := b2
    rw [b2'] at e2 ⊢
    rw [Function.iterate_minimalPeriod] at e2
    have : k (s d) = 0 := Function.iterate_injOn_Iio_minimalPeriod b1 (per (r d))
      (e1.trans e2.symm)
    rw [this,full]
    rfl

/-- Continuous functions on finitely many closed sets with equal values on the overlaps. -/
theorem glue_closed {Y Z J : Type} [TopologicalSpace Y] [TopologicalSpace Z] [Nonempty Z]
    [Finite J] (S : J → Set Y) (hS : ∀ j, IsClosed (S j)) (f : J → Y → Z)
    (hf : ∀ j, ContinuousOn (f j) (S j))
    (agree : ∀ i j x, x ∈ S i → x ∈ S j → f i x = f j x) :
    ∃ g : Y → Z, ContinuousOn g (⋃ j, S j) ∧ ∀ j, ∀ x ∈ S j, g x = f j x := by
  classical
  let g := fun x => if h : ∃ j, x ∈ S j then f h.choose x else Classical.arbitrary Z
  have eq (j) (x) (hx : x ∈ S j) : g x = f j x := by
    have h : ∃ j, x ∈ S j := ⟨j,hx⟩
    rw [show g x = f h.choose x from dite_eq_left h]
    exact agree _ _ _ h.choose_spec hx
  exact ⟨g,(locallyFinite_of_finite S).continuousOn_iUnion hS fun j => (hf j).congr (eq j),eq⟩

variable {Y : Type} [TopologicalSpace Y] {V E D : Type} {st : E → Bool → V}
  {s : D → D} {band : D → E} {rev : D → Bool} {U : V → Set Y} {B : E → Set Y}
  {C : Quotient (orbits s) → Set Y} {Ed A : D → Set Y}

/-- Closed pieces covering the surface, exact incidence of edges and rim arcs, and
a height on every band which is `0` and `1` at its two ends. -/
structure RibbonHeights {Y : Type} [TopologicalSpace Y] {V E D : Type} (st : E → Bool → V)
    (s : D → D) (U : V → Set Y) (B : E → Set Y)
    (C : Quotient (orbits s) → Set Y) (Ed A : D → Set Y) : Prop where
  U_closed : ∀ v, IsClosed (U v)
  B_closed : ∀ e, IsClosed (B e)
  C_closed : ∀ q, IsClosed (C q)
  Ed_closed : ∀ d, IsClosed (Ed d)
  A_closed : ∀ d, IsClosed (A d)
  all : ∀ x, (∃ v, x ∈ U v) ∨ (∃ e, x ∈ B e) ∨ ∃ q, x ∈ C q
  Ed_disj : Pairwise fun c d => Disjoint (Ed c) (Ed d)
  A_disj : Pairwise fun c d => Disjoint (A c) (A d)
  meet : ∀ d d' x, x ∈ A d → x ∈ Ed d' → d' = d ∨ d' = s d
  height : ∃ t : E → Y → ℝ, (∀ e, ContinuousOn (t e) (B e)) ∧
    ∀ e c x, x ∈ U (st e c) → x ∈ B e → t e x = if c then 1 else 0

theorem angle_int (n : ℤ) : ((2*Real.pi*n : ℝ) : Real.Angle) = 0 := by
  rw [Real.Angle.coe_eq_zero_iff]
  exact ⟨n,by rw [zsmul_eq_mul]; ring⟩

theorem RibbonHeights.realize [Finite V] [Finite E] [Fintype D] [CompactSpace Y] [T2Space Y]
    [DecidableEq (Quotient (orbits s))]
    (T : RibbonHeights st s U B C Ed A) (H : RibbonCover st s band rev U B C Ed A)
    (hs : Function.Injective s) (z : E → ℤ)
    (hz : ∀ q, ∑ d, (if Quotient.mk (orbits s) d = q then
      (if rev d then -z (band d) else z (band d)) else 0) = 0) :
    ∃ F : ∀ {x y : Y}, Path x y → ℝ, realPathPeriod (TopCat.of Y) F ∧
      bandJumps st U B F fun e => (z e : ℝ) := by
  classical
  obtain ⟨m,hm⟩ := orbit_potential s hs _ hz
  obtain ⟨t,ht,tv⟩ := T.height
  have same {I : Type} {S : I → Set Y} (hS : Pairwise fun i j => Disjoint (S i) (S j))
      {i j x} (hi : x ∈ S i) (hj : x ∈ S j) : i = j := by
    by_contra hne
    exact disjoint_left.mp (hS hne) hi hj
  -- additive constants on the edges
  let c := fun d => m d - (if rev d then z (band d) else 0)
  have start (d) : (c d : ℝ) + z (band d) * (if rev d then 1 else 0) = m d := by
    simp only [c]
    split_ifs <;> push_cast <;> ring
  have stop (d) : (c d : ℝ) + z (band d) * (if (!rev d) then 1 else 0) = m (s d) := by
    rw [hm]
    simp only [c]
    cases rev d <;> simp [sub_eq_add_neg]
  -- the real function along the boundary cycles
  let P : D ⊕ D → Set Y := Sum.elim Ed A
  let ψ : D ⊕ D → Y → ℝ := Sum.elim (fun d x => c d + z (band d) * t (band d) x)
    fun d _ => m (s d)
  have pc : ∀ i, IsClosed (P i) := by
    rintro (d|d)
    · exact T.Ed_closed d
    · exact T.A_closed d
  have ψc : ∀ i, ContinuousOn (ψ i) (P i) := by
    rintro (d|d)
    · exact continuousOn_const.add (continuousOn_const.mul
        ((ht (band d)).mono fun x hx => ((H.edge d).2 hx).1))
    · exact continuousOn_const
  have mix (d d' x) (h : x ∈ A d) (h' : x ∈ Ed d') :
      (c d' : ℝ) + z (band d') * t (band d') x = m (s d) := by
    have hu := ((H.rim d).2 h).1
    have hb := ((H.edge d').2 h').1
    rcases T.meet d d' x h h' with rfl|rfl
    · rw [tv _ _ x hu hb,stop]
    · rw [← H.next d] at hu
      rw [tv _ _ x hu hb,start]
  obtain ⟨g,gc,hg⟩ := glue_closed P pc ψ ψc (by
    rintro (d|d) (d'|d') x h h'
    · rw [same T.Ed_disj h h']
    · exact mix d' d x h' h
    · exact (mix d d' x h h').symm
    · rw [same T.A_disj h h'])
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq (isClosed_iUnion_of_finite pc)
    (⟨_,gc.domRestrict⟩ : C(↥(⋃ i, P i),ℝ))
  have gG (i x) (hx : x ∈ P i) : G x = ψ i x :=
    (congrArg (fun f : C(↥(⋃ i, P i),ℝ) => f ⟨x,mem_iUnion.mpr ⟨i,hx⟩⟩) hG).trans (hg i x hx)
  -- the circle valued map
  let Q : V ⊕ E ⊕ Quotient (orbits s) → Set Y := Sum.elim U (Sum.elim B C)
  let φ : V ⊕ E ⊕ Quotient (orbits s) → Y → Real.Angle := Sum.elim (fun _ _ => 0)
    (Sum.elim (fun e x => ((2*Real.pi*(z e * t e x) : ℝ) : Real.Angle))
      fun _ x => ((2*Real.pi*G x : ℝ) : Real.Angle))
  have qc : ∀ i, IsClosed (Q i) := by
    rintro (v|e|q)
    · exact T.U_closed v
    · exact T.B_closed e
    · exact T.C_closed q
  have φc : ∀ i, ContinuousOn (φ i) (Q i) := by
    rintro (v|e|q)
    · exact continuousOn_const
    · exact Real.Angle.continuous_coe.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.mul (ht e)))
    · exact (Real.Angle.continuous_coe.comp (continuous_const.mul G.continuous)).continuousOn
  have ub (v e x) (h : x ∈ U v) (h' : x ∈ B e) :
      (0 : Real.Angle) = ((2*Real.pi*(z e * t e x) : ℝ) : Real.Angle) := by
    obtain ⟨b,rfl⟩ := H.only e v ⟨x,h,h'⟩
    rw [tv e b x h h']
    cases b
    · simp
    · simpa using (angle_int (z e)).symm
  have uq (v q x) (h : x ∈ U v) (h' : x ∈ C q) :
      (0 : Real.Angle) = ((2*Real.pi*G x : ℝ) : Real.Angle) := by
    obtain ⟨d,rfl,rfl,hd⟩ := H.capU q v x h' h
    rw [gG (.inr d) x hd]
    exact (angle_int (m (s d))).symm
  have bq (e q x) (h : x ∈ B e) (h' : x ∈ C q) :
      ((2*Real.pi*(z e * t e x) : ℝ) : Real.Angle) = ((2*Real.pi*G x : ℝ) : Real.Angle) := by
    obtain ⟨d,rfl,rfl,hd⟩ := H.capB q e x h' h
    rw [gG (.inl d) x hd]
    change _ = ((2*Real.pi*(c d + z (band d) * t (band d) x) : ℝ) : Real.Angle)
    rw [mul_add,Real.Angle.coe_add,angle_int,zero_add]
  obtain ⟨u,uc,hu⟩ := glue_closed Q qc φ φc (by
    rintro (v|e|q) (v'|e'|q') x h h'
    · rfl
    · exact ub _ _ x h h'
    · exact uq _ _ x h h'
    · exact (ub _ _ x h' h).symm
    · rw [same H.B_disj h h']
    · exact bq _ _ x h h'
    · exact (uq _ _ x h' h).symm
    · exact (bq _ _ x h' h).symm
    · rfl)
  have full : ⋃ i, Q i = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    rcases T.all x with ⟨v,h⟩|⟨e,h⟩|⟨q,h⟩
    · exact ⟨.inl v,h⟩
    · exact ⟨.inr (.inl e),h⟩
    · exact ⟨.inr (.inr q),h⟩
  rw [full,continuousOn_univ] at uc
  let w : C(Y,Real.Angle) := ⟨u,uc⟩
  obtain ⟨p1,p2⟩ := angularPeriod_real w
  have jump : bandJumps st U B (fun p => angularPeriod w p)
      fun e => -(2*Real.pi*z e) := by
    refine ⟨fun _ _ => 0,fun e x => 2*Real.pi*(z e * t e x),
      fun e b => if b then -(2*Real.pi*z e) else 0,?_,?_,?_,?_⟩
    · intro v x y p hp
      exact (angularPeriod_constant w p 0 fun a => hu (.inl v) _ (hp a)).trans (sub_zero 0).symm
    · intro e x y p hp
      have co : Continuous fun a => 2*Real.pi*(z e * t e (p a)) :=
        continuous_const.mul (continuous_const.mul
          ((ht e).comp_continuous p.continuous hp))
      have := angularPeriod_lift w p ⟨_,co⟩ fun a => (hu (.inr (.inl e)) _ (hp a)).symm
      change angularPeriod w p = _
      rw [this]
      simp
    · intro e b x hx hb
      dsimp only
      rw [tv e b x hx hb]
      cases b <;> simp
    · intro e
      simp
  have hp := Real.pi_pos
  refine ⟨fun p => -(1/(2*Real.pi)) * angularPeriod w p,⟨fun p q => ?_,fun p q h => ?_⟩,?_⟩
  · have a : angularPeriod w (p.trans q) = angularPeriod w p + angularPeriod w q := p1 p q
    change _ * angularPeriod w (p.trans q) = _
    rw [a]
    ring
  · exact congrArg (-(1/(2*Real.pi)) * ·) (show angularPeriod w p = angularPeriod w q from p2 p q h)
  · convert jump.smul (-(1/(2*Real.pi))) using 1
    funext e
    change _ = -(1/(2*Real.pi)) * -(2*Real.pi*z e)
    field_simp

variable {N K : ℕ} {a : Fin (K+1) ↪ Fin (N+1)} {e : Equiv.Perm (Fin (K+1))}

/-- The Betti number of a ribbon surface with band heights. -/
theorem ribbon_heights_rank {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [ChartedSpace (ℝ × ℝ) Y] [PathConnectedSpace Y] {U : Fin 3 → Set Y}
    {B : Fin (N+1+(K+1)) → Set Y} {C : Cycles a e → Set Y}
    {Ed A : SameGapBandDart (N+1) (K+1) → Set Y}
    (H : RibbonCover ribbonEnds (face a e) (fun d => (physicalSideLabels d).1) dartRev U B C Ed A)
    (T : RibbonHeights ribbonEnds (face a e) U B C Ed A)
    (fin : firstRationalRank Y < Cardinal.aleph0) {γ b : ℕ} (h₁ : N+1 = γ+b) (h₂ : K+1 = γ+1) :
    firstRationalRank Y = ↑(2*γ) := by
  refine ribbon_rank H fin h₁ h₂ fun z hz => T.realize H
    (face_bijective a e (Nat.succ_pos N) (Nat.succ_pos K)).injective z fun q => ?_
  have h := hz q
  unfold cycleSum dartWeight at h
  beta_reduce at h
  exact_mod_cast h

end SteklovLean.Realization.Finite.BridgeScale
