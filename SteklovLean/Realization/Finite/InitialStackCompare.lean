module

public import SteklovLean.Realization.Finite.InitialStackBase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The two frames at a half centre of the stacking

The middle graph of two adjacent sheets is the critical annulus with the midpoint height added, seen
in the recentered frame. This file compares it with the annulus itself in the same frame.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder Recenter AuxGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- Jets of a function of the two coordinates, read on the Euclidean plane. -/
theorem pull_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F} {n : ℕ}
    {x : EPlane} (h : ContDiffAt ℝ n f (planeCoords x)) :
    ContDiffAt ℝ n (fun x : EPlane => f (planeCoords x)) x ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun x : EPlane => f (planeCoords x)) x‖ ≤
        ‖iteratedFDeriv ℝ j f (planeCoords x)‖ := by
  refine ⟨ContDiffAt.comp (g := f) (f := planeCoords) x h planeCoords.contDiff.contDiffAt,
    fun j hj => ?_⟩
  obtain ⟨V,hV,sV⟩ := (h.of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ n)).contDiffOn
    (m := j) le_rfl (by simp)
  obtain ⟨U,hUV,hU,hxU⟩ := _root_.mem_nhds_iff.mp hV
  have hn : ‖planeCoords‖ ≤ 1 := planeCoords.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]; exact planeCoords_norm x
  have hp := hU.preimage planeCoords.continuous
  have e := planeCoords.iteratedFDerivWithin_comp_right (sV.mono hUV) hU.uniqueDiffOn
    hp.uniqueDiffOn hxU (le_rfl : (j : WithTop ℕ∞) ≤ j)
  rw [iteratedFDerivWithin_of_isOpen j hp hxU,iteratedFDerivWithin_of_isOpen j hU hxU] at e
  change ‖iteratedFDeriv ℝ j (f ∘ planeCoords) x‖ ≤ _
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) hn

/-- Bounded jets give a scaled Hölder bound on a set of the size of the scale. -/
theorem jets_on {U : Set EPlane} (hU : UniqueDiffOn ℝ U) {f : EPlane → ℝ} {α r ρ A : ℝ} (ha : 0 < α)
    (ha1 : α < 1) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hA : 0 ≤ A) (sub : ∀ x ∈ U, ‖x‖+ρ/4 ≤ r)
    (h : ∀ y ∈ ball (0:EPlane) r, ContDiffAt ℝ 5 f y ∧ ∀ j ≤ 5, ‖iteratedFDeriv ℝ j f y‖ ≤ A) :
    MemScaledHolder U 4 α ρ f ∧ scaledHolderNorm U 4 α ρ f ≤ 91*A := by
  have pow2 : (2:ℝ)^(1-α) ≤ 2 := by
    calc _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := Real.rpow_one _
  obtain ⟨a,b⟩ := scaledHolder_local_to_global hU (u := f) (k := 4) ha ha1 hρ
    (by positivity : 0 ≤ 7*A) (fun x hx => by
      have ins (z : EPlane) (hz : z ∈ ball x (ρ/4)) : z ∈ ball (0:EPlane) r := by
        rw [mem_ball,dist_eq_norm] at hz
        rw [mem_ball_zero_iff]
        linarith [norm_sub_norm_le z x,sub x hx]
      obtain ⟨p,q⟩ := scaled_holder_from_jets_uniform (k := 4) (a := α) (r := ρ) (B := A)
        (convex_ball x (ρ/4)) isOpen_ball ha ha1 hρ hA (fun y hy z hz => by
          have := dist_triangle_right y z x
          rw [mem_ball] at hy hz; linarith)
        (fun z hz => (h z (ins z hz)).1.contDiffWithinAt) (fun j hj z hz => by
          rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hz]
          exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ.le hρ1)).trans
            ((h z (ins z hz)).2 j hj))
      refine ⟨p,q.trans (mul_le_mul_of_nonneg_right ?_ hA)⟩
      push_cast; linarith)
  refine ⟨a,b.trans (le_of_eq ?_)⟩
  push_cast; ring

/-- The surface moved by the recentering, in the notation of the recentering lemma. -/
theorem stackMoved_iff (b p : ℝ) (q : Shift) (h₁ : q.1 = b) (h₂ : q.2.ofLp 1 = p) (B H : Plane → ℝ)
    (x y : EPlane) (c : ℝ) :
    stackMoved b p B H (planeCoords x) = (planeCoords y,c) ↔
      recenter true q (emb x (B (planeCoords x)+H (planeCoords x))) = emb y c := by
  have e : articleVerticalGraphLift (fun x => B x+H x) (planeCoords x) =
      emb x (B (planeCoords x)+H (planeCoords x)) := by
    ext i
    fin_cases i <;> simp [articleVerticalGraphLift,articleVerticalProductCLM,emb,planeCoords,
      sphereChartHorizontalInclusion,sphereChartVertical]
  have r : recenter true q = articleHalfRecenteringMap b p := by
    funext X; simp [recenter,h₁,h₂]
  rw [r]
  simp only [stackMoved,articleHalfRecenteringProductSurface]
  rw [e]
  set Z := articleHalfRecenteringMap b p (emb x (B (planeCoords x)+H (planeCoords x)))
  constructor
  · intro h
    have a0 : Z 0 = y 0 := congrArg (fun a => a.1.1) h
    have a1 : Z 1 = y 1 := congrArg (fun a => a.1.2) h
    have a2 : Z 2 = c := congrArg (fun a => a.2) h
    ext i
    fin_cases i <;> simp [emb,sphereChartHorizontalInclusion,sphereChartVertical] <;> assumption
  · intro h
    rw [h]
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
      simp [emb,planeCoords,sphereChartHorizontalInclusion,sphereChartVertical]

/-- The Euclidean point with given coordinates. -/
def planeLift : Plane →L[ℝ] EPlane :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EPlane).comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,ContinuousLinearMap.snd ℝ ℝ ℝ])

theorem planeCoords_lift (x : Plane) : planeCoords (planeLift x) = x := by
  refine Prod.ext ?_ ?_ <;> simp [planeCoords,planeLift]

theorem planeLift_coords (x : EPlane) : planeLift (planeCoords x) = x := by
  ext i; fin_cases i <;> simp [planeCoords,planeLift]

theorem planeLift_norm (x : Plane) : ‖planeLift x‖ ≤ 2*‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have a : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have b : ‖x.2‖ ≤ ‖x‖ := norm_snd_le x
  have e : ∑ i, ‖(planeLift x) i‖^2 = ‖x.1‖^2+‖x.2‖^2 := by simp [planeLift,Fin.sum_univ_two]
  rw [e]
  nlinarith [norm_nonneg x.1,norm_nonneg x.2,pow_le_pow_left₀ (norm_nonneg _) a 2,
    pow_le_pow_left₀ (norm_nonneg _) b 2]

/-- Jets of a plane map, read on the Euclidean plane on both sides. -/
theorem lift_jets {f : Plane → Plane} {n : ℕ} {x : EPlane} (h : ContDiffAt ℝ n f (planeCoords x)) :
    ContDiffAt ℝ n (fun x : EPlane => planeLift (f (planeCoords x))) x ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun x : EPlane => planeLift (f (planeCoords x))) x‖ ≤
        2*‖iteratedFDeriv ℝ j f (planeCoords x)‖ := by
  obtain ⟨a,b⟩ := pull_jets h
  refine ⟨ContDiffAt.comp (g := planeLift) (f := fun x : EPlane => f (planeCoords x)) x
    planeLift.contDiff.contDiffAt a,fun j hj => ?_⟩
  have e := planeLift.iteratedFDeriv_comp_left a (i := j) (by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (planeLift ∘ fun x : EPlane => f (planeCoords x)) x‖ ≤ _
  rw [e]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  exact mul_le_mul (planeLift.opNorm_le_bound (by norm_num) planeLift_norm) (b j hj) (norm_nonneg _)
    (by norm_num)

/-- The critical annulus over the horizontal plane at a mark has bounded jets. -/
theorem markBase_jets {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ BaseJets 6 K r fun x : EPlane => markBase W (planeCoords x) := by
  obtain ⟨sB,B0,B1⟩ := markBase_jet hW
  obtain ⟨η,hη,sm⟩ := middleSurface_uniform_smooth (J := Fin 0) hW one_pos
    (show (1:ℝ) < 2*Real.pi by linarith [Real.pi_gt_three])
  obtain ⟨K,hK,jet⟩ := jets_near_point sB 6
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_eventually_nhds.mpr (middleSurface_trivial (J := Fin 0) hW 0)).and jet)
  let r' := min r η
  have hr' : 0 < r' := lt_min hr hη
  have top (y : Plane) (hy : y ∈ ball (0:Plane) r') : ContDiffAt ℝ ∞ (markBase W) y := by
    have hy₁ := ball_subset_ball (min_le_left r η) hy
    have s := sm 0 0 0 0 0 (by simpa) (by simpa) (by simpa) (fun j => j.elim0) (fun j => j.elim0) y
      ((mem_ball_zero_iff.mp hy).trans_le (min_le_right _ _))
    have s' : ContDiffAt ℝ ∞ (fun x : Plane =>
        (middleSurface (J := Fin 0) W (((0,0),(0,(0,0))),x)).2) y :=
      (ContDiffAt.comp (g := middleSurface (J := Fin 0) W)
        (f := fun x : Plane => (((0,0),(0,(0,0))),x)) y s (by fun_prop)).snd
    refine s'.congr_of_eventuallyEq ?_
    filter_upwards [(H y hy₁).1] with x hx
    exact (congrArg Prod.snd hx).symm
  have N := near_jets (n := 6) (K := K) (σ := 0) hr' top
    (fun y hy l hl => (H y (ball_subset_ball (min_le_left r η) hy)).2.2 l hl)
    (by rw [B0,abs_zero]) (by rw [B1,norm_zero])
  refine ⟨r',K,hr',hK.le,N.smooth,N.bound,?_,norm_le_zero_iff.mp N.slope⟩
  change markBase W (planeCoords 0) = 0
  rw [map_zero]; exact B0
/-- In a moved frame the horizontal coordinate determines the point of a small surface. -/
theorem moved_injective {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) {J : Type} [Fintype J]
    {l u : ℝ} (hl : 0 < l) (hu : u < 2*Real.pi) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (b p β : ℝ) (w ψ : J → ℝ), |b| < ε → |p| < ε → |β| < ε → (∀ j, |w j| < ε) →
      (∀ j, ψ j ∈ Icc l u) → ∀ x x' : Plane, ‖x‖ < ε → ‖x'‖ < ε →
        (middleSurface W (((b,p),(β,(w,ψ))),x)).1 = (middleSurface W (((b,p),(β,(w,ψ))),x')).1 →
          x = x' := by
  obtain ⟨ε,C,hε,_,H⟩ := middleGraph_uniform (J := J) hW hl hu 1 one_pos
  refine ⟨ε,hε,fun b p β w ψ hb hp hβ hw hψ x x' hx hx' e => ?_⟩
  obtain ⟨X,G,g⟩ := H b p β w ψ hb hp hβ hw hψ
  rw [← g.inverse x (mem_ball_zero_iff.mpr hx),e,g.inverse x' (mem_ball_zero_iff.mpr hx')]

end SteklovLean.Realization.Finite.InitialError
