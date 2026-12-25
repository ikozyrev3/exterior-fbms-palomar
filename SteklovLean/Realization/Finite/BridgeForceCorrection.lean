module

public import SteklovLean.Realization.Finite.BridgeForceRing
public import SteklovLean.Realization.Finite.BridgeSliceDifference

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1800000

/-- Suppress the graph and force terms while retaining the scale and logarithm. -/
def passive (p : ForceParams) : ForceParams := ((p.1.1,0,0,0),0,p.2.2)

theorem passive_bounds (p : ForceParams) :
    ‖passive p‖ ≤ ‖p‖ ∧ ‖p-passive p‖ =
      max (max |p.1.2.1| (max |p.1.2.2.1| |p.1.2.2.2|)) |p.2.1| := by
  rcases p with ⟨⟨q,a,k,b⟩,c,t⟩
  simp [passive,Prod.norm_def,Real.norm_eq_abs]
  grind

theorem matching_comparison {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (base : P → P) (hb : ∀ p, ‖base p‖ ≤ ‖p‖)
    (half : Bool) {δ α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    {f : P × ℂ → ℝ}
    (hf : ∀ p ∈ Metric.closedBall (0:P) δ, ∀ x ∈ matchingRing half 1,
      ContDiffAt ℝ 6 f (p,x))
    (hz : ∀ p x, f (base p,x) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Metric.closedBall (0:P) δ,
      MemScaledHolder (matchingRing half 1) 4 α 1 (fun x => f (p,x)) ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 (fun x => f (p,x)) ≤ C*‖p-base p‖ := by
  let K := Metric.closedBall (0:P) δ
  let S := matchingRing half 1
  let J := fun w => ∑ i ∈ Finset.range 7, ‖iteratedFDeriv ℝ i f w‖
  have hJ : ContinuousOn J (K ×ˢ S) := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    apply ContinuousAt.continuousWithinAt
    unfold J ContinuousAt
    apply tendsto_finsetSum
    intro i hi
    exact ((hf p hp x hx).continuousAt_iteratedFDeriv (by
      exact_mod_cast (show i ≤ 6 from Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).norm
  obtain ⟨M,hM⟩ := ((isCompact_closedBall _ _).prod (matching_compact half)).exists_bound_of_continuousOn hJ
  refine ⟨(5+(1+Real.pi)*(2*4:ℝ)^(1-α))*(|M|+1),by positivity,?_⟩
  intro p hp
  have hq : base p ∈ K := by
    simpa [K,Metric.mem_closedBall] using (hb p).trans
      (show ‖p‖ ≤ δ by simpa [Metric.mem_closedBall] using hp)
  have hS : S = complexHalfAnnulus 1 4 ∨ S = closedAnnulus 1 4 := by
    cases half <;> simp [S,matchingRing]
  have hh := annulus_difference_on (p := p) (q := base p) (f := f)
    (by positivity : 0 < |M|+1) ha ha1 hS (by
      intro x hx z hseg
      have hK := ((convex_closedBall (0:P) δ).prod (convex_singleton x)).segment_subset
        (show (base p,x) ∈ K ×ˢ {x} from ⟨hq,rfl⟩)
        (show (p,x) ∈ K ×ˢ {x} from ⟨hp,rfl⟩) hseg
      have hx' : z.2 ∈ S := (show z.2 = x from hK.2).symm ▸ hx
      refine ⟨hf _ hK.1 _ hx',?_⟩
      intro i hi
      have hle : ‖iteratedFDeriv ℝ (i+1) f z‖ ≤ J z :=
        Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f z‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
      exact hle.trans ((le_abs_self _).trans ((hM z ⟨hK.1,hx'⟩).trans
        (by linarith [le_abs_self M]))))
  simpa only [hz,sub_zero] using hh

theorem matching_difference (half : Bool) {δ α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    {f : ForceParams × ℂ → ℝ}
    (hf : ∀ p ∈ Metric.closedBall (0:ForceParams) δ, ∀ x ∈ matchingRing half 1,
      ContDiffAt ℝ 6 f (p,x))
    (hz : ∀ p x, f (passive p,x) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Metric.closedBall (0:ForceParams) δ,
      MemScaledHolder (matchingRing half 1) 4 α 1 (fun x => f (p,x)) ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 (fun x => f (p,x)) ≤ C*‖p-passive p‖ := by
  exact matching_comparison passive (fun p => (passive_bounds p).1) half ha ha1 hf hz

def forceCorrection (Y : ForceParams → ℝ) (p : ForceParams) : ℝ :=
  let q := p.1.1
  let y := Y p
  let T := Real.sqrt (y^2-q^2)
  p.1.2.1 + p.1.2.2.1*q^2/y^2 + p.1.2.2.2*q*T/y^2 +
    p.2.1*(T/y + (q^2*Real.log (y+T)+p.2.2)/y^2)

theorem force_correction_eq {Y : ForceParams → ℝ} {p : ForceParams}
    (h : forceRadial (p,Y p) = 1) : Y p - 1 = p.1.1 * forceCorrection Y p := by
  unfold forceRadial halfRadial at h
  unfold forceCorrection
  dsimp only at h ⊢
  linarith

theorem force_correction_bound {Y : ForceParams → ℝ} {ε α : ℝ} (half : Bool)
    (he : 0 < ε) (hu : ε ≤ 1/4) (ha : 0 < α) (ha1 : α < 1)
    (hY : ∀ p : ForceParams, ‖p‖ < ε → ContDiffAt ℝ 6 Y p ∧ 1/2 < Y p) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p ∈ Metric.closedBall (0:ForceParams) δ,
      let f := fun x => forceCorrection Y (ringForceArgs half (p,x))
      MemScaledHolder (matchingRing half 1) 4 α 1 f ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 f ≤ C*‖p-passive p‖ := by
  obtain ⟨δ,hd,h⟩ := ring_args_small half he
  let f := fun z => forceCorrection Y (ringForceArgs half z)
  have hf (p) (hp : p ∈ Metric.closedBall (0:ForceParams) δ) (x) (hx : x ∈ matchingRing half 1) :
      ContDiffAt ℝ 6 f (p,x) := by
    let w := ringForceArgs half (p,x)
    have hw : ‖w‖ < ε := h p hp x hx
    obtain ⟨hy,hy'⟩ := hY w hw
    have hq : |w.1.1| < ε := by
      simp only [Prod.norm_def,max_lt_iff,Real.norm_eq_abs] at hw
      exact hw.1.1
    have hs : 0 < (Y w)^2-w.1.1^2 := by nlinarith [sq_abs w.1.1,abs_nonneg w.1.1]
    have hl : 0 < Y w+Real.sqrt ((Y w)^2-w.1.1^2) := by linarith [Real.sqrt_nonneg ((Y w)^2-w.1.1^2)]
    have hcy : ContDiffAt ℝ 6 (forceCorrection Y) w := by
      have hy0 : Y w ≠ 0 := by linarith
      unfold forceCorrection
      dsimp only
      fun_prop (disch := first | exact hs.ne' | exact hl.ne' | exact hy0 | exact pow_ne_zero _ hy0)
    exact hcy.comp (p,x) ((ring_args_smooth p hx).of_le (by simp))
  have hz (p x) : f (passive p,x) = 0 := by
    cases half <;> simp [f,forceCorrection,ringForceArgs,passive]
  obtain ⟨C,hC,hb⟩ := matching_difference half ha ha1 hf hz
  exact ⟨δ,C,hd,hC,hb⟩

end SteklovLean.Realization.Finite.BridgeScale


