module

public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! **The space of the pieces.** A piece `k` has a closed domain `D k ⊆ ℝ × ℝ`, `2π`-periodic in the second variable (the angle). `PieceSpace D` is the disjoint union of the pieces with the angle in the circle, `pieceMk` the point of `q ∈ D k`. The neighbourhoods are those of the plane (`pieceMk_image`,
`pieceMk_eventually`), sets with bounded first variable are relatively compact (`pieceSpace_limit`), and periodic functions on the pieces give a function on the space (`pieceSpaceMap`). -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace Steklov.Realization.Nonlinear
local notation "Pl" => ℝ × ℝ
local notation "Cir" => AddCircle (2 * Real.pi)
local instance localInstance_da99aca5_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {κ : Type*} [TopologicalSpace κ] [DiscreteTopology κ]

/-- The point with the angle in the circle. -/
def cirPoint {κ : Type*} (k : κ) (q : Pl) : κ × ℝ × Cir := (k, q.1, (q.2 : Cir))

/-- The pieces, with the angles in the circle. -/
def PieceSpace {κ : Type*} (D : κ → Set Pl) : Type _ := {x : κ × ℝ × Cir // ∃ k, ∃ q ∈ D k, cirPoint k q = x}
instance (D : κ → Set Pl) : TopologicalSpace (PieceSpace D) := inferInstanceAs (TopologicalSpace {x : κ × ℝ × Cir // ∃ k, ∃ q ∈ D k, cirPoint k q = x})
instance (D : κ → Set Pl) : T2Space (PieceSpace D) := inferInstanceAs (T2Space {x : κ × ℝ × Cir // ∃ k, ∃ q ∈ D k, cirPoint k q = x})

/-- The domains are periodic in the angle. -/
def PeriodicDomains {κ : Type*} (D : κ → Set Pl) : Prop := ∀ k, ∀ q ∈ D k, ∀ n : ℤ, ((q.1, q.2 + n * (2 * Real.pi)) : Pl) ∈ D k

theorem cirPoint_eq {κ : Type*} {k k' : κ} {q q' : Pl} : cirPoint k q = cirPoint k' q' ↔ k = k' ∧ q.1 = q'.1 ∧ ∃ n : ℤ, q'.2 = q.2 + n * (2 * Real.pi) := by
  unfold cirPoint
  rw [Prod.mk.injEq, Prod.mk.injEq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_eq_mul]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem cirPoint_open (k : κ) (q : Pl) {A : Set Pl} (hA : A ∈ 𝓝 q) : cirPoint k '' A ∈ 𝓝 (cirPoint k q) := by
  have e : 𝓝 (cirPoint k q) = map (cirPoint k) (𝓝 q) := by
    have h2 : 𝓝 ((q.2 : ℝ) : Cir) = map (fun t : ℝ => (t : Cir)) (𝓝 q.2) := (QuotientAddGroup.isOpenQuotientMap_mk.map_nhds_eq q.2).symm
    rw [cirPoint, nhds_prod_eq, nhds_prod_eq, nhds_discrete, h2]
    change pure k ×ˢ (𝓝 q.1 ×ˢ map (fun t : ℝ => (t : Cir)) (𝓝 q.2)) = _
    rw [show 𝓝 q = 𝓝 q.1 ×ˢ 𝓝 q.2 from nhds_prod_eq, pure_prod]
    nth_rw 1 [← map_id (f := 𝓝 q.1)]
    rw [prod_map_map_eq, map_map]
    rfl
  rw [e]; exact image_mem_map hA

theorem cirPoint_continuous (k : κ) : Continuous (cirPoint k) := continuous_const.prodMk (continuous_fst.prodMk ((AddCircle.continuous_mk' _).comp continuous_snd))

variable {D : κ → Set Pl}

def pieceMk {κ : Type*} {D : κ → Set Pl} {k : κ} {q : Pl} (h : q ∈ D k) : PieceSpace D := ⟨cirPoint k q, k, q, h, rfl⟩

theorem exists_pieceMk {κ : Type*} {D : κ → Set Pl} (x : PieceSpace D) : ∃ (k : κ) (q : Pl) (h : q ∈ D k), pieceMk h = x := by
  obtain ⟨_, k, q, h, rfl⟩ := x
  exact ⟨k, q, h, rfl⟩

theorem pieceMk_eq {κ : Type*} {D : κ → Set Pl} {k k' : κ} {q q' : Pl} {h : q ∈ D k} {h' : q' ∈ D k'} : pieceMk h = pieceMk h' ↔ k = k' ∧ q.1 = q'.1 ∧ ∃ n : ℤ, q'.2 = q.2 + n * (2 * Real.pi) :=
  Subtype.ext_iff.trans cirPoint_eq

/-- **Images of neighbourhoods in the plane are neighbourhoods.** -/
theorem pieceMk_image (per : PeriodicDomains D) {k : κ} {q : Pl} (h : q ∈ D k) {A : Set Pl} (hA : A ∈ 𝓝 q) : {x : PieceSpace D | ∃ q' ∈ A, ∃ h' : q' ∈ D k, pieceMk h' = x} ∈ 𝓝 (pieceMk h) := by
  refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds (cirPoint_open k q hA)) ?_
  rintro ⟨_, k', q', h', rfl⟩ ⟨a, ha, e⟩
  obtain ⟨rfl, e1, n, e2⟩ := cirPoint_eq.mp e
  have e2' : a.2 = q'.2 + ((-n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
  have m : a ∈ D k := by
    have := per k q' h' (-n)
    rwa [← e1, ← e2'] at this
  exact ⟨a, ha, m, Subtype.ext e⟩

/-- **Neighbourhoods are read in the plane.** -/
theorem pieceMk_eventually {k : κ} {q : Pl} (h : q ∈ D k) {U : Set (PieceSpace D)} (hU : U ∈ 𝓝 (pieceMk h)) : ∃ A ∈ 𝓝 q, ∀ q' ∈ A, ∀ h' : q' ∈ D k, pieceMk h' ∈ U := by
  obtain ⟨V, hV, sub⟩ := mem_nhds_subtype _ _ _ |>.mp hU
  exact ⟨_, (cirPoint_continuous k).continuousAt.preimage_mem_nhds hV, fun q' hq' h' => sub hq'⟩

theorem pieceSpace_closed (per : PeriodicDomains D) (cl : ∀ k, IsClosed (D k)) : IsClosed {x : κ × ℝ × Cir | ∃ k, ∃ q ∈ D k, cirPoint k q = x} := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
  rintro ⟨k, t, θ⟩ hx
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have n : ((t, φ) : Pl) ∉ D k := fun h => hx ⟨k, _, h, rfl⟩
  refine mem_of_superset (cirPoint_open k (t, φ) ((cl k).isOpen_compl.mem_nhds n)) ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨k', q', h', e⟩
  obtain ⟨rfl, e1, n, e2⟩ := cirPoint_eq.mp e
  have := per k' q' h' n
  rw [e1, ← e2] at this
  exact ha this

/-- **Bounded parts of the space are relatively compact.** -/
theorem pieceSpace_limit [Finite κ] (per : PeriodicDomains D) (cl : ∀ k, IsClosed (D k)) (u : Ultrafilter (PieceSpace D)) {B : ℝ} (b : ∀ᶠ x in (u : Filter (PieceSpace D)), |x.val.2.1| ≤ B) : ∃ x, (u : Filter (PieceSpace D)) ≤ 𝓝 x := by
  have cK : IsCompact ((univ : Set κ) ×ˢ (Icc (-B) B ×ˢ (univ : Set Cir))) := finite_univ.isCompact.prod (isCompact_Icc.prod isCompact_univ)
  have m : (u.map Subtype.val : Ultrafilter (κ × ℝ × Cir)) ≤ 𝓟 ((univ : Set κ) ×ˢ (Icc (-B) B ×ˢ (univ : Set Cir))) := by
    refine le_principal_iff.mpr ?_
    exact Ultrafilter.mem_map.mpr (b.mono fun x hx => ⟨mem_univ _, abs_le.mp hx, mem_univ _⟩)
  obtain ⟨x, -, hx⟩ := cK.ultrafilter_le_nhds _ m
  have xD := (pieceSpace_closed per cl).mem_of_tendsto (b := ((u.map Subtype.val : Ultrafilter (κ × ℝ × Cir)) : Filter (κ × ℝ × Cir))) (f := id) hx (Ultrafilter.mem_map.mpr (Eventually.of_forall fun y : PieceSpace D => y.2))
  exact ⟨⟨x, xD⟩, (map_le_iff_le_comap.mp hx).trans (le_of_eq (nhds_subtype_eq_comap (h := xD)).symm)⟩

/-- The function on the space of the pieces given by functions on the pieces. -/
def pieceSpaceMap {κ E : Type*} (D : κ → Set Pl) (Y : κ → Pl → E) (x : PieceSpace D) : E := Y x.2.choose x.2.choose_spec.choose

theorem pieceMap_mk {κ E : Type*} {D : κ → Set Pl} {Y : κ → Pl → E} (hY : ∀ k, ∀ q ∈ D k, ∀ n : ℤ, Y k (q.1, q.2 + n * (2 * Real.pi)) = Y k q) {k : κ} {q : Pl} (h : q ∈ D k) : pieceSpaceMap D Y (pieceMk h) = Y k q := by
  have a := (pieceMk (D := D) h).2.choose_spec.choose_spec
  obtain ⟨e, e1, n, e2⟩ := cirPoint_eq.mp a.2
  have k1 := hY _ _ a.1 n
  unfold pieceSpaceMap
  rw [← k1, ← e2, e1]
  exact congrArg (fun k => Y k q) e

theorem pieceMap_continuous {E : Type*} [TopologicalSpace E] {Y : κ → Pl → E} (per : PeriodicDomains D) (hY : ∀ k, ∀ q ∈ D k, ∀ n : ℤ, Y k (q.1, q.2 + n * (2 * Real.pi)) = Y k q) (cY : ∀ k, ContinuousOn (Y k) (D k)) : Continuous (pieceSpaceMap D Y) := by
  refine continuous_iff_continuousAt.mpr fun x V hV => ?_
  obtain ⟨k, q, h, rfl⟩ := exists_pieceMk x
  rw [pieceMap_mk hY h] at hV
  refine mem_map.mpr (mem_of_superset (pieceMk_image per h (mem_nhdsWithin_iff_eventually.mp (cY k q h hV))) ?_)
  rintro _ ⟨q', a, h', rfl⟩
  change pieceSpaceMap D Y _ ∈ V
  rw [pieceMap_mk hY h']
  exact a h'


end Steklov.Realization.Nonlinear
