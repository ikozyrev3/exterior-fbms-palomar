module

public import SteklovLean.Realization.Finite.ArticleStackingSheetArcs

@[expose] public section

/-! Cycle relations of the three-sheet ribbon pattern.

A band variable is counted with opposite signs on the two sides of its band.
The variables whose sums over all boundary cycles vanish, and which vanish on
one chosen band of each interface, form a space of dimension `2γ`. -/
noncomputable section
open Set
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.DistinctRibbon
open SameGapBandDart

variable {N K : ℕ} {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The variable of a band on the side of a dart, with the sign of traversal. -/
def dartWeight {G : Type*} [AddCommGroup G] (x : Fin (N+1+(K+1)) → G)
    (d : SameGapBandDart (N+1) (K+1)) : G :=
  if dartRev d then -x (physicalSideLabels d).1 else x (physicalSideLabels d).1

/-- Sum over a dart family, sorted by bands. -/
theorem sum_dartWeight (x : Fin (N+1+(K+1)) → 𝕜) (μ : SameGapBandDart (N+1) (K+1) → 𝕜) :
    ∑ d, μ d * dartWeight x d =
      ∑ i, (μ (.lower i) - μ (.firstUpper i)) * x (finSumFinEquiv (.inl i)) +
      ∑ j, (μ (.secondUpper j) - μ (.upper j)) * x (finSumFinEquiv (.inr j)) := by
  classical
  have h : ∑ d, μ d * dartWeight x d = ∑ z : (Fin (N+1) ⊕ Fin (K+1)) × Bool,
      μ (physicalSideLabels.symm (finSumFinEquiv z.1,z.2)) *
        dartWeight x (physicalSideLabels.symm (finSumFinEquiv z.1,z.2)) := by
    refine (Fintype.sum_equiv ((Equiv.prodCongr finSumFinEquiv (Equiv.refl Bool)).trans
      physicalSideLabels.symm) _ _ fun z => rfl).symm
  have l1 (i : Fin (N+1)) : physicalSideLabels.symm (finSumFinEquiv (.inl i),false) =
      (.lower i : SameGapBandDart (N+1) (K+1)) := physicalSideLabels.symm_apply_apply (.lower i)
  have l2 (i : Fin (N+1)) : physicalSideLabels.symm (finSumFinEquiv (.inl i),true) =
      (.firstUpper i : SameGapBandDart (N+1) (K+1)) :=
    physicalSideLabels.symm_apply_apply (.firstUpper i)
  have l3 (j : Fin (K+1)) : physicalSideLabels.symm (finSumFinEquiv (.inr j),false) =
      (.upper j : SameGapBandDart (N+1) (K+1)) := physicalSideLabels.symm_apply_apply (.upper j)
  have l4 (j : Fin (K+1)) : physicalSideLabels.symm (finSumFinEquiv (.inr j),true) =
      (.secondUpper j : SameGapBandDart (N+1) (K+1)) :=
    physicalSideLabels.symm_apply_apply (.secondUpper j)
  have w1 (i) : dartWeight x (.lower i) = x (finSumFinEquiv (.inl i)) := rfl
  have w2 (i) : dartWeight x (.firstUpper i) = -x (finSumFinEquiv (.inl i)) := rfl
  have w3 (j) : dartWeight x (.upper j) = -x (finSumFinEquiv (.inr j)) := rfl
  have w4 (j) : dartWeight x (.secondUpper j) = x (finSumFinEquiv (.inr j)) := rfl
  rw [h,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_bool,l1,l2,l3,l4,w1,w2,w3,w4]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

variable (a : Fin (K+1) ↪ Fin (N+1)) (e : Equiv.Perm (Fin (K+1)))

/-- Boundary cycles. -/
abbrev Cycles := Quotient (orbits (face a e))

instance : Fintype (Cycles a e) := Fintype.ofFinite _

instance : DecidableEq (Cycles a e) := Classical.decEq _

theorem dartWeight_add (x y : Fin (N+1+(K+1)) → 𝕜) (d) :
    dartWeight (x+y) d = dartWeight x d + dartWeight y d := by
  unfold dartWeight
  split_ifs <;> simp [add_comm]

theorem dartWeight_smul (t : 𝕜) (x : Fin (N+1+(K+1)) → 𝕜) (d) :
    dartWeight (t • x) d = t * dartWeight x d := by
  unfold dartWeight
  split_ifs <;> simp

/-- Sum of the signed variables along a boundary cycle. -/
def cycleSum (x : Fin (N+1+(K+1)) → 𝕜) (q : Cycles a e) : 𝕜 :=
  ∑ d, if Quotient.mk (orbits (face a e)) d = q then dartWeight x d else 0

/-- Sums over the boundary cycles, and the values on two chosen bands. -/
def cycleMap (i0 : Fin (N+1)) (j0 : Fin (K+1)) :
    (Fin (N+1+(K+1)) → 𝕜) →ₗ[𝕜] (Cycles a e → 𝕜) × 𝕜 × 𝕜 where
  toFun x := (cycleSum a e x,x (finSumFinEquiv (.inl i0)),x (finSumFinEquiv (.inr j0)))
  map_add' x y := by
    refine Prod.ext (funext fun q => ?_) rfl
    change cycleSum a e (x+y) q = cycleSum a e x q + cycleSum a e y q
    unfold cycleSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [dartWeight_add]
    split_ifs <;> simp
  map_smul' t x := by
    refine Prod.ext (funext fun q => ?_) rfl
    change cycleSum a e (t • x) q = t * cycleSum a e x q
    unfold cycleSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [dartWeight_smul]
    split_ifs <;> simp

/-- Normalized solutions of the cycle relations. -/
def normalizedCocycles (i0 : Fin (N+1)) (j0 : Fin (K+1)) : Submodule 𝕜 (Fin (N+1+(K+1)) → 𝕜) :=
  LinearMap.ker (cycleMap a e i0 j0)

theorem mk_face (d) : Quotient.mk (orbits (face a e)) (face a e d) =
    Quotient.mk (orbits (face a e)) d :=
  (Quotient.sound (Relation.EqvGen.rel d (face a e d) rfl)).symm

theorem cycleNext_perm {n : ℕ} (hn : 0 < n) : Function.Bijective (cycleNext : Fin n → Fin n) :=
  ⟨Function.LeftInverse.injective (g := cyclePrev) fun i => cyclePrev_cycleNext hn i,
    fun i => ⟨cyclePrev i,cycleNext_cyclePrev hn i⟩⟩

theorem functional_eval (i0 : Fin (N+1)) (j0 : Fin (K+1))
    (f : ((Cycles a e → 𝕜) × 𝕜 × 𝕜) →ₗ[𝕜] 𝕜) (x : Fin (N+1+(K+1)) → 𝕜) :
    let μ := fun d => f (Pi.single (Quotient.mk (orbits (face a e)) d) 1,0,0)
    f (cycleMap a e i0 j0 x) =
      ∑ i, (μ (.lower i) - μ (.firstUpper i)) * x (finSumFinEquiv (.inl i)) +
      ∑ j, (μ (.secondUpper j) - μ (.upper j)) * x (finSumFinEquiv (.inr j)) +
      f (0,1,0) * x (finSumFinEquiv (.inl i0)) + f (0,0,1) * x (finSumFinEquiv (.inr j0)) := by
  intro μ
  rw [← sum_dartWeight]
  have e1 : cycleMap a e i0 j0 x =
      ∑ d, dartWeight x d • ((Pi.single (Quotient.mk (orbits (face a e)) d) 1,0,0) :
          (Cycles a e → 𝕜) × 𝕜 × 𝕜) +
        x (finSumFinEquiv (.inl i0)) • (0,1,0) + x (finSumFinEquiv (.inr j0)) • (0,0,1) := by
    refine Prod.ext (funext fun q => ?_) (Prod.ext ?_ ?_)
    · simp only [cycleMap,cycleSum,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.fst_sum,Prod.smul_fst,
        Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_zero,Pi.zero_apply,add_zero,Pi.single_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : Quotient.mk (orbits (face a e)) d = q
      · simp [h]
      · simp [h,Ne.symm h]
    · simp [cycleMap,Prod.snd_sum,Prod.fst_sum]
    · simp [cycleMap,Prod.snd_sum]
  rw [e1,map_add,map_add,map_sum,map_smul,map_smul]
  simp only [map_smul,smul_eq_mul]
  rw [mul_comm (x _),mul_comm (x _)]
  congr 2
  exact Finset.sum_congr rfl fun d _ => mul_comm (dartWeight x d) (μ d)

/-- The only relation among the cycle sums and the two normalizations is that
all cycle sums add up to zero. -/
theorem functional_constant (i0 : Fin (N+1)) (j0 : Fin (K+1))
    (f : ((Cycles a e → 𝕜) × 𝕜 × 𝕜) →ₗ[𝕜] 𝕜) (hf : ∀ x, f (cycleMap a e i0 j0 x) = 0) :
    f (0,1,0) = 0 ∧ f (0,0,1) = 0 ∧ ∃ c, ∀ q : Cycles a e, f (Pi.single q 1,0,0) = c := by
  let μ := fun d => f (Pi.single (Quotient.mk (orbits (face a e)) d) 1,0,0)
  have mf (d) : μ (face a e d) = μ d := by simp only [μ,mk_face]
  have off (i : Fin (N+1)) (j : Fin (K+1)) : Fin.castAdd (K+1) i ≠ Fin.natAdd (N+1) j := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd,Fin.val_natAdd] at this
    omega
  have r1 (i : Fin (N+1)) : μ (.lower i) - μ (.firstUpper i) +
      (if i = i0 then f (0,1,0) else 0) = 0 := by
    have h := hf (Pi.single (finSumFinEquiv (.inl i)) 1)
    rw [functional_eval] at h
    simpa [Pi.single_apply,eq_comm,μ,off] using h
  have r2 (j : Fin (K+1)) : μ (.secondUpper j) - μ (.upper j) +
      (if j = j0 then f (0,0,1) else 0) = 0 := by
    have h := hf (Pi.single (finSumFinEquiv (.inr j)) 1)
    rw [functional_eval] at h
    simpa [Pi.single_apply,eq_comm,μ,off] using h
  have s1 (i : Fin (N+1)) : μ (.firstUpper i) = μ (.lower (cycleNext i)) := (mf (.firstUpper i)).symm
  have s2 (j : Fin (K+1)) : μ (.secondUpper j) = μ (.upper (topNext e j)) :=
    (mf (.secondUpper j)).symm
  have z1 : f (0,1,0) = 0 := by
    have h := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => r1 i
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_congr rfl fun i _ => s1 i,
      (cycleNext_perm (Nat.succ_pos N)).sum_comp fun i => μ (.lower i)] at h
    simpa using h
  have z2 : f (0,0,1) = 0 := by
    have hb : Function.Bijective (topNext e) :=
      e.bijective.comp ((cycleNext_perm (Nat.succ_pos K)).comp e.symm.bijective)
    have h := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) => r2 j
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_congr rfl fun j _ => s2 j,
      hb.sum_comp fun j => μ (.upper j)] at h
    simpa using h
  refine ⟨z1,z2,μ (.lower 0),?_⟩
  have t1 (i : Fin (N+1)) : μ (.firstUpper i) = μ (.lower i) := by
    have := r1 i
    rw [z1] at this
    simp at this
    linarith
  have t2 (j : Fin (K+1)) : μ (.secondUpper j) = μ (.upper j) := by
    have := r2 j
    rw [z2] at this
    simp at this
    linarith
  have all (k : ℕ) (hk : k < N+1) : μ (.lower ⟨k,hk⟩) = μ (.lower 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := s1 ⟨k,by omega⟩
      have hn : cycleNext (⟨k,by omega⟩ : Fin (N+1)) = ⟨k+1,hk⟩ := by
        unfold cycleNext
        rw [dite_eq_left (show k+1 < N+1 from hk)]
      rw [hn,t1] at h
      rw [← h]
      exact ih (by omega)
  intro q
  obtain ⟨d,rfl⟩ := Quotient.exists_rep q
  change μ d = _
  have up (j : Fin (K+1)) : μ (.upper j) = μ (.lower 0) := by
    rw [← mf (.upper j)]
    change μ (.firstUpper (a j)) = _
    rw [t1]
    exact all _ _
  cases d with
  | lower i => exact all _ _
  | firstUpper i => rw [t1]; exact all _ _
  | upper j => exact up j
  | secondUpper j => rw [t2]; exact up j

/-- The normalized solutions of the cycle relations have dimension `2γ`. -/
theorem normalizedCocycles_finrank (i0 : Fin (N+1)) (j0 : Fin (K+1)) {γ b : ℕ}
    (h₁ : N+1 = γ+b) (h₂ : K+1 = γ+1) :
    Module.finrank 𝕜 (normalizedCocycles (𝕜 := 𝕜) a e i0 j0) = 2*γ := by
  have hb : Nat.card (Cycles a e) = b := by
    rw [boundary_count a e (Nat.succ_pos N) (Nat.succ_pos K)]
    omega
  let T := cycleMap (𝕜 := 𝕜) a e i0 j0
  let s : Module.Dual 𝕜 ((Cycles a e → 𝕜) × 𝕜 × 𝕜) :=
    (∑ q, LinearMap.proj q) ∘ₗ LinearMap.fst 𝕜 (Cycles a e → 𝕜) (𝕜 × 𝕜)
  have s0 (q) : s (Pi.single q 1,0,0) = 1 := by
    simp [s]
  have ann : (LinearMap.range T).dualAnnihilator = Submodule.span 𝕜 {s} := by
    ext f
    rw [Submodule.mem_dualAnnihilator,Submodule.mem_span_singleton]
    constructor
    · intro h
      obtain ⟨z1,z2,c,hc⟩ := functional_constant a e i0 j0 f fun x => h _ ⟨x,rfl⟩
      refine ⟨c,LinearMap.ext fun y => ?_⟩
      obtain ⟨y,α,β⟩ := y
      have ey : ((y,α,β) : (Cycles a e → 𝕜) × 𝕜 × 𝕜) =
          ∑ q, y q • ((Pi.single q 1,0,0) : (Cycles a e → 𝕜) × 𝕜 × 𝕜) + α • (0,1,0) +
            β • (0,0,1) := by
        refine Prod.ext (funext fun q => ?_) (Prod.ext ?_ ?_)
        · simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply]
        · simp [Prod.snd_sum]
        · simp [Prod.snd_sum]
      rw [ey]
      simp only [map_add,map_sum,map_smul,LinearMap.smul_apply,s0,hc,z1,z2]
      simp [s,Finset.mul_sum,Finset.sum_mul,mul_comm]
    · rintro ⟨c,rfl⟩ _ ⟨x,rfl⟩
      have h := functional_eval a e i0 j0 s x
      simp only [s0] at h
      rw [LinearMap.smul_apply,show s (T x) = _ from h]
      simp [s]
  have nz : s ≠ 0 := by
    intro h
    have := s0 (Quotient.mk _ (.lower 0))
    rw [h] at this
    simp at this
  have d1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range T)
  rw [ann,finrank_span_singleton nz] at d1
  have d2 := LinearMap.finrank_range_add_finrank_ker T
  have d3 : Module.finrank 𝕜 ((Cycles a e → 𝕜) × 𝕜 × 𝕜) = b+2 := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,
      Module.finrank_self,← Nat.card_eq_fintype_card,hb]
  rw [d3] at d1
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at d2
  change Module.finrank 𝕜 (LinearMap.ker T) = _
  omega

end SteklovLean.Realization.Finite.DistinctRibbon
