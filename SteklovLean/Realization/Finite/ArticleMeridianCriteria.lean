module

public import SteklovLean.CatenoidFourierSynthesis
public import SteklovLean.Realization.Finite.ArticleLongitudinalCycles

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

/-! Detect the second family of cycles by angular traces on cylinder ends. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


open CartesianCap
open scoped unitInterval
variable {X J : Type} [TopologicalSpace X] [Fintype J]

def cylinderMeridian (C : fullCylinder → X) (hc : Continuous C) :
    Path (C (0,0)) (C (0,0)) where
  toFun t := C (0,turnAngle t)
  continuous_toFun := hc.comp (continuous_const.prodMk turnAngle_continuous)
  source' := by simp [turnAngle]
  target' := by simp [turnAngle,Real.Angle.coe_two_pi]

variable {C : J → fullCylinder → X} {S : Set X}

theorem cylinderBase.rank_meridians (h : cylinderBase C S)
    (trace : ∀ j, ∃ u : C(X,Real.Angle), (∀ z, u (C j (0,z)) = z) ∧
      ∀ i, i ≠ j → ∀ z, u (C i (0,z)) = 0) :
    ↑(2 * Fintype.card J) ≤ firstRationalRank X := by
  let p := fun i => cylinderRun (C i) (h.2.1 i).continuous
  let q := fun i => (h.2.2.2.2.2 i).somePath
  let r := fun i => cylinderMeridian (C i) (h.2.1 i).continuous
  let s := fun i => Path.refl (C i (0,0))
  have zs (u : C(X,Real.Angle)) (i) : angularPeriod u (s i) = 0 :=
    angularPeriod_constant u _ (u (C i (0,0))) (fun _ => rfl)
  refine triangular_path_rank (TopCat.of X) p q r s ?_ ?_
  · intro j
    obtain ⟨u,zero,off,turn⟩ := h.period j
    have zq (i) : angularPeriod u (q i) = 0 := angularPeriod_constant u _ 0
      (fun t => zero _ ((h.2.2.2.2.2 i).somePath_mem t))
    refine ⟨fun p => angularPeriod u p,angularPeriod_real u,?_,?_,?_⟩
    · simp only [zq,angularPeriod_turn u (p j) (fun t => turn (t,0))]
      positivity
    · intro i hi
      simp only [zq,angularPeriod_constant u (p i) 0 (fun t => off i hi (t,0))]
    intro i
    simp only [zs]
    exact angularPeriod_constant u (r i) 0 (fun t => zero _
      ((h.2.2.2.2.1 i (0,turnAngle t)).mpr (.inl rfl)))
  intro j
  obtain ⟨u,onJ,off⟩ := trace j
  refine ⟨fun p => angularPeriod u p,angularPeriod_real u,?_,?_⟩
  · simp only [zs,angularPeriod_turn u (r j) (fun t => onJ (turnAngle t))]
    positivity
  intro i hi
  simp only [zs,angularPeriod_constant u (r i) 0 (fun t => off i hi (turnAngle t))]

theorem cylinderBase.extend_angles [CompactSpace X] [T2Space X] (h : cylinderBase C S)
    (u : C(↥S,Real.Angle)) (v : J → C(Real.Angle,Real.Angle))
    (matchEnds : ∀ i p (m : C i p ∈ S), u ⟨C i p,m⟩ = v i p.2) :
    ∃ w : C(X,Real.Angle), ∀ i p, w (C i p) = v i p.2 := by
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  let _ : TopologicalSpace J := ⊥
  let _ : DiscreteTopology J := ⟨rfl⟩
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp h.1.isCompact
  let f : C(↥S ⊕ (J × fullCylinder), X) :=
    ⟨Sum.elim Subtype.val (fun p => C p.1 p.2),continuous_subtype_val.sumElim
      (continuous_prod_of_discrete_left.mpr (fun i => (h.2.1 i).continuous))⟩
  have surj : Function.Surjective f := by
    intro x
    rcases h.2.2.2.1 x with m|⟨i,p,rfl⟩
    · exact ⟨.inl ⟨x,m⟩,rfl⟩
    exact ⟨.inr (i,p),rfl⟩
  let g : C(↥S ⊕ (J × fullCylinder), Real.Angle) :=
    ⟨Sum.elim u (fun p => v p.1 p.2.2),u.continuous.sumElim
      (continuous_prod_of_discrete_left.mpr (fun i => (v i).continuous.comp continuous_snd))⟩
  have agree (x : ↥S) i p (e : x.val = C i p) : u x = v i p.2 := by
    obtain ⟨x,m⟩ := x
    change x = _ at e
    subst x
    exact matchEnds i p m
  have hg : Function.FactorsThrough g f := by
    rintro (x|⟨i,p⟩) (y|⟨j,q⟩) e
    · exact congrArg u (Subtype.ext e)
    · exact agree x j q e
    · exact (agree y i p e.symm).symm
    change C i p = C j q at e
    by_cases a : i = j
    · subst j
      rw [(h.2.1 i).injective e]
    exact (disjoint_left.mp (h.2.2.1 a) (mem_range_self p) ⟨q,e.symm⟩).elim
  have hf := IsQuotientMap.of_surjective_continuous surj f.continuous
  exact ⟨hf.lift g hg,fun i p => ContinuousMap.congr_fun (hf.lift_comp g hg) (.inr (i,p))⟩

theorem cylinderBase.rank_of_end_angles [CompactSpace X] [T2Space X] (h : cylinderBase C S)
    (trace : ∀ j, ∃ u : C(↥S,Real.Angle),
      (∀ p (m : C j p ∈ S), u ⟨C j p,m⟩ = p.2) ∧
      ∀ i, i ≠ j → ∀ p (m : C i p ∈ S), u ⟨C i p,m⟩ = 0) :
    ↑(2 * Fintype.card J) ≤ firstRationalRank X := by
  classical
  apply h.rank_meridians
  intro j
  obtain ⟨u,onJ,off⟩ := trace j
  let v (i : J) : C(Real.Angle,Real.Angle) := if i = j then ContinuousMap.id _ else 0
  have ends (i) (p) (m : C i p ∈ S) : u ⟨C i p,m⟩ = v i p.2 := by
    by_cases a : i = j
    · subst i
      simp [v,onJ p m]
    simp [v,a,off i a p m]
  obtain ⟨w,hw⟩ := h.extend_angles u v ends
  exact ⟨w,fun z => by simp [hw,v],fun i a z => by simp [hw,v,a]⟩

end SteklovLean.Realization.Finite.BridgeScale
