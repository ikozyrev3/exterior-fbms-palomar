module

public import SteklovLean.Realization.Finite.BoundaryHorizontalRadiusQuartic
public import SteklovLean.Realization.Finite.QuarticDifferenceBound

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

def jointHorizontalRadiusDefect (p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) : ℝ :=
  let X := articleJointHorizontalProjection (p.1.1,p.1.2+p.2)
  X.1^2+X.2^2-p.1.1.1^2*(p.2.1^2+p.2.2^2)

theorem criticalBranch_horizontalRadiusDefect_jets (n : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
        let F := horizontalRadiusDefect (realizationCriticalParameter d) φ.toReal
        ContDiffAt ℝ (n+1) F w ∧ ‖iteratedFDeriv ℝ n F w‖ ≤ C := by
  let Z := (ℝ × ℝ) × (ℝ × ℝ)
  let K : Set (Z × (ℝ × ℝ)) := (fun z : Z => (z,(0:ℝ × ℝ))) '' criticalBoundaryMarks
  have hK : IsCompact K := criticalBoundaryMarks_compact.image (continuous_id.prodMk continuous_const)
  obtain ⟨ε,C,hε,hC,hjets⟩ := compact_chart_jet_bound jointHorizontalRadiusDefect
    K hK n (fun p hp => by
      obtain ⟨z,hz,rfl⟩ := hp
      obtain ⟨hc,hc1,hq,_⟩ := criticalBoundaryMarks_valid hz
      rcases z with ⟨⟨c,θ⟩,q⟩
      dsimp at hq
      subst q
      let T := fun p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (p.1.1,p.1.2+p.2)
      let p : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) := (((c,θ),(Real.artanh c,θ)),0)
      have h : ContDiffAt ℝ ∞ articleJointHorizontalProjection (T p) := by
        simpa [T,p] using articleJointHorizontalProjection_contDiffAt (θ := θ) hc hc1
      have hX := h.comp p (show ContDiffAt ℝ ∞ T p by unfold T; fun_prop)
      exact ((hX.fst.pow 2).add (hX.snd.pow 2)).sub (by fun_prop))
  refine ⟨ε,C,hε,hC,?_⟩
  intro d hd hdhalf φ w hw
  dsimp only
  let c := realizationCriticalParameter d
  let θ := φ.toReal
  let z : Z := ((c,θ),(Real.artanh c,θ))
  have hc : (1/2:ℝ) ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hcsq : c^2 = (1-d)/2 := by
    dsimp [c,realizationCriticalParameter]
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  have hchi : c ≤ (3/4:ℝ) := by nlinarith
  have hθ : θ ∈ Icc (-Real.pi) Real.pi := by
    have hh := Real.Angle.abs_toReal_le_pi φ
    exact ⟨(abs_le.mp hh).1,(abs_le.mp hh).2⟩
  have hz : z ∈ criticalBoundaryMarks := ⟨(c,θ),⟨⟨hc,hchi⟩,hθ⟩,rfl⟩
  have hnear : (z,w) ∈ Metric.thickening ε K := by
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(z,0),⟨z,hz,rfl⟩,?_⟩
    rw [Prod.dist_eq]
    simpa [Metric.mem_ball,dist_zero_right] using hw
  obtain ⟨hsmooth,hjet⟩ := hjets _ hnear
  let G : ℝ × ℝ → ℝ := fun v => jointHorizontalRadiusDefect (z,v)
  have hs : ContDiffAt ℝ (n+1) G w := hsmooth.comp w (by fun_prop)
  have hj := BridgeScale.finite_slice_norm_le z w n (hsmooth.of_le (by exact_mod_cast Nat.le_succ n))
  change ‖iteratedFDeriv ℝ n G w‖ ≤ _ at hj
  exact ⟨hs,hj.trans hjet⟩

theorem criticalBranch_horizontalRadiusDefect_through (n : ℕ) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ w ∈ Metric.ball (0:ℝ × ℝ) ε,
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let F := horizontalRadiusDefect (realizationCriticalParameter d) φ.toReal
      ContDiffAt ℝ (n+1) F w ∧ ∀ j ≤ n, ‖iteratedFDeriv ℝ j F w‖ ≤ A := by
  classical
  have hn := fun i : Fin (n+1) => criticalBranch_horizontalRadiusDefect_jets i
  choose ε B hε hB hnative using hn
  let ε₀ := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n+1))).Nonempty) ε
  let A := (∑ j : Fin (n+1), B j)+1
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    exact (Finset.lt_inf'_iff _).2 (fun j hj => hε j)
  have hεle (j : Fin (n+1)) : ε₀ ≤ ε j := Finset.inf'_le _ (Finset.mem_univ j)
  have hA : 0 < A := by
    dsimp [A]
    have hh : 0 ≤ ∑ j : Fin (n+1), B j := Finset.sum_nonneg (fun j _ => (hB j).le)
    linarith

  refine ⟨ε₀,A,hε₀,hA,?_⟩
  intro w hw d hd hdhalf φ
  have hh (i : Fin (n+1)) := hnative i d hd hdhalf φ w (Metric.ball_subset_ball (hεle i) hw)
  refine ⟨(hh ⟨n,by omega⟩).1,?_⟩
  intro j hj
  let i : Fin (n+1) := ⟨j,by omega⟩
  have hi : B i ≤ ∑ l : Fin (n+1), B l :=
    Finset.single_le_sum (fun l _ => (hB l).le) (Finset.mem_univ i)
  exact (hh i).2.trans (hi.trans (by dsimp [A]; linarith))


/-- Uniform differentiated quartic gain for the literal squared-radius
defect of the horizontal projection at every critical mark. -/
theorem criticalBranch_horizontalRadiusDefect_weighted (n : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ w : ℝ × ℝ, 0 < ‖w‖ → ‖w‖ ≤ ε →
        let F := horizontalRadiusDefect (realizationCriticalParameter d) φ.toReal
        ContDiffAt ℝ (n+1) F w ∧ ∀ j ≤ n,
          ‖w‖^j*‖iteratedFDeriv ℝ j F w‖ ≤ C*‖w‖^4 := by
  obtain ⟨b,A,hb,hA,hq⟩ := criticalBranch_horizontalRadiusDefect_quartic
  obtain ⟨t,B,ht,hB,hj⟩ := criticalBranch_horizontalRadiusDefect_through (n+4)
  let ε := min 1 (min b t / (2*4^n))
  let M := max A B
  have hM : 0 < M := by dsimp [M]; positivity
  have hK := fun i : Fin (n+1) => quartic_weighted_jet_bound i
  choose K hk hbound using hK
  let C := ∑ i : Fin (n+1), K i
  have hC : 0 < C := Finset.sum_pos (fun i _ => hk i) Finset.univ_nonempty
  refine ⟨ε,C*M,by dsimp [ε]; positivity,by positivity,?_⟩
  intro d hd hdhalf φ w hw hwe F
  have hsmall : 4^n*‖w‖ < min b t := by
    have hh := (le_div_iff₀ (by positivity : (0:ℝ) < 2*4^n)).mp
      (hwe.trans (min_le_right _ _))
    nlinarith [show 0 < (4:ℝ)^n*‖w‖ by positivity]
  have hsub (j : ℕ) (hjn : j ≤ n) (y : ℝ × ℝ) (hy : ‖y‖ ≤ 4^j*‖w‖) :
      y ∈ Metric.ball 0 b ∩ Metric.ball 0 t := by
    have hh := (hy.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hjn) hw.le)).trans_lt hsmall
    simpa [mem_ball,dist_zero_right,lt_min_iff] using hh
  have hwt := (hsub 0 (by omega) w (by simp)).2
  refine ⟨(hj w hwt d hd hdhalf φ).1.of_le (by norm_cast; omega),?_⟩
  intro j hjn
  let i : Fin (n+1) := ⟨j,by omega⟩
  have hi : K i ≤ C := Finset.single_le_sum (fun l _ => (hk l).le) (Finset.mem_univ i)
  have hh := hbound i F hw (hwe.trans (min_le_left _ _)) hM
  have hloc : ∀ y ∈ Metric.closedBall (0:ℝ × ℝ) (4^j*‖w‖),
      ContDiffAt ℝ (j+4) F y ∧ ‖F y‖ ≤ M*‖y‖^4 ∧
      ∀ l ≤ j+4, ‖iteratedFDeriv ℝ l F y‖ ≤ M := by
    intro y hy
    obtain ⟨hyb,hyt⟩ := hsub j hjn y (by simpa [mem_closedBall] using hy)
    have h := hj y hyt d hd hdhalf φ
    refine ⟨h.1.of_le (by norm_cast; omega),?_,fun l hl =>
      (h.2 l (by omega)).trans (le_max_right _ _)⟩
    rw [Real.norm_eq_abs]
    exact (hq d hd hdhalf φ y hyb).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact (hh hloc w le_rfl).trans (by gcongr)


end SteklovLean.Realization.Finite
