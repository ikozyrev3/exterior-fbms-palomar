module

public import SteklovLean.Realization.Finite.DoublingFreeBoundary
public import SteklovLean.Realization.Finite.StackSheetNeumann

@[expose] public section

/-!
# The free boundary of a stacking

The constructed surface of a stacking meets the unit sphere orthogonally along its whole boundary
(`stacking_free_boundary`): on the sheets by the Robin condition of their fields, on the half bridges by the Neumann
condition of the middle graph, of the gap and of the outer graphs.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- **The collars of a half bridge satisfy the Neumann condition**, from the middle graph, the gap and the outer graphs. -/
theorem bridge_collar_neumann {D : StackHalfBridge} {ρ d : ℝ} (hv : D.valid ρ) (hd : |d| = 1) (reg : heightsRegular D ρ)
    (nB : ∀ y, |y| < 4*ρ → ContDiffAt ℝ 2 (uncurry D.B) (0,y) ∧ fderiv ℝ (uncurry D.B) (0,y) (1,0) = 0)
    (nG : ∀ y, y ≠ 0 → |y| < 4*ρ → edgeNeumann D.gap y)
    (nO : ∀ y, 3*ρ < |y| → |y| < 4*ρ → edgeNeumann (D.outer d) y) {y : ℝ}
    (h₁ : D.a*(Real.cosh 1+1) < |y|) (h₂ : |y| < 4*ρ) : edgeNeumann (D.collar ρ d) y := by
  have hρ : 0 < ρ := lt_of_lt_of_le (mul_pos hv.2.1.1 (by positivity)) hv.2.1.2.2.2
  obtain ⟨⟨r,α,hr,hB⟩,_⟩ := id reg
  have mem := (hB.restrict_open isOpen_ball isOpen_ball (ball_subset_ball hr)).change_radius (show 0 < 5/2*ρ by positivity)
  refine collar_neumann hv hd reg (fun z z₁ z₂ => ?_) (fun z z₁ z₂ => ?_) nO h₁ h₂
  · exact tail_neumann hv hd le_rfl mem (fun y hy => (nB y (by linarith)).1.differentiableAt (by norm_num))
      (fun y hy => (nB y (by linarith)).2) z₁ z₂
  · obtain ⟨s,n⟩ := nB z z₂
    have m : edgeNeumann (uncurry D.B) z := ⟨_,s,EventuallyEq.rfl,n⟩
    exact m.add ((edgeNeumann.const d).mul (nG z (abs_pos.mp (hρ.trans z₁)) z₂))

/-- **The free boundary of the constructed stacking**: the unit normal of the surface is orthogonal to the position vector at
all points on the unit sphere. -/
theorem stacking_free_boundary (N : ℕ → ℕ) (M : ℕ) {q C d A α S ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) β
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount N i) → StackHalfBridge,
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).valid ρ) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j,
          (D i j).patchHeights ρ (stackingHalfGapHeight β i + A*τ)) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
            ((D i j).outer (-1)) ∧
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
            ((D i j).outer 1)) →
        ∀ E : ℝ, (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, heightsRegular (D i j) ρ ∧ (D i j).a ≤ A*τ ∧
          bridgeError true (D i j).χ (D i j).a (D i j).k 0 (D i j).c α τ S ε E (uncurry (D i j).B)) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∀ y : ℝ, |y| < 4*ρ →
          ContDiffAt ℝ 2 (uncurry (D i j).B) (0,y) ∧ fderiv ℝ (uncurry (D i j).B) (0,y) (1,0) = 0) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∀ y : ℝ, y ≠ 0 → |y| < 4*ρ → edgeNeumann (D i j).gap y) →
        freeBoundary (stackSurface a o p (M+2) ρ u D) := by
  obtain ⟨ε₁,hε₁,position⟩ := stack_sheet_position
  obtain ⟨ε₂,hε₂,outer⟩ := stack_outer_neumann
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    stack_sheet_setting N M hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),stack_patches_disjoint N M hq hq1 hC hd hA,
    stacking_base_extends N M (C := C) (d := d) hq hq1,hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/(21*8192)),
    stacking_waist_small (S := S) hA hε,stack_sheet_size N M (show 0 < min ε₁ ε₂/2 by positivity),
    stack_physical_exterior N M,Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C)]
    with τ ht set disj ext hρ1 waist size sphere hlog
  change 0 < τ at ht
  intro w z hz sep data β a u o p ρ D V T G E err nB nG X hX n M' hM
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < _ at hρ1
  have hz' : ‖z.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have sets := set w z hz sep data D V T G
  have pd := disj w z hz sep data D T
  have small {k : ℕ} (hk : k ∈ Finset.Icc 1 (M+2)) {x : stackCylinder} (hx : x ∈ stackBase a (M+2) ρ k)
      (rim : (x.1 : ℝ) = T₀) : |u k x| < min ε₁ ε₂ := by
    have h := size w q z hq hq1 hz' data k hk x hx
    rw [(annulusCylinderPosition_sphere_iff (by norm_num) (by norm_num) x).mpr rim,mul_one] at h
    exact h.trans_lt (half_lt_self (by positivity))
  rcases stack_cases ρ0 (by linarith) sets pd V G hX with ⟨k,hk,x,hx,rfl,n₁,n₂⟩ | ⟨i,hi,j,hX⟩
  · -- a sheet
    have rim : (x.1 : ℝ) = T₀ := (sphere w q z hq hq1 hz' data k hk x hx.1).2.mp n
    obtain ⟨Φ,hΦ,inj⟩ := ext w z hz sep data k hk x hx.1
    obtain ⟨ch,eΦ⟩ := sheet_chart (sets k hk) hΦ inj n₁ n₂
    obtain ⟨l,l0,hl⟩ := position _ β ρ0 hx.1 rim ((small hk hx.1 rim).trans_le (min_le_left _ _)) hΦ
    rw [← eΦ] at hM ⊢
    have o := ch.orthogonal hM (1,0)
    rw [hl,real_inner_smul_right] at o
    rw [real_inner_comm]
    exact (mul_eq_zero.mp o).resolve_left (show 0 < l by linarith).ne'
  · -- a half bridge
    obtain ⟨Y,hY,rfl⟩ := id hX
    obtain ⟨reg,hat,er⟩ := err i hi j
    have hv := V i hi j
    have i' := Finset.mem_Ioo.mp hi
    obtain ⟨w₁,w₂⟩ := waist _ hat
    obtain ⟨g₁,g₂,G₁,G₂⟩ := G i hi j
    have base (k : ℕ) (hk : k ∈ Finset.Icc 1 (M+2)) : ∀ x ∈ stackBase a (M+2) ρ k, (x.1 : ℝ) = T₀ →
        |u k x| < ε₂ ∧ ∃ Φ, sheetExt (u k) (cylinderLift x x) Φ := fun x hx rim =>
      ⟨(small hk hx rim).trans_le (min_le_right _ _),(ext w z hz sep data k hk x hx).imp fun _ h => h.1⟩
    have nO (e : ℝ) (he : |e| = 1) (y : ℝ) (y₁ : 3*ρ < |y|) (y₂ : |y| < 4*ρ) : edgeNeumann ((D i j).outer e) y := by
      rcases (abs_eq zero_le_one).mp he with rfl | rfl
      · exact outer _ β G₂ ρ0 (by linarith) (base _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)) y y₁ y₂
      · exact outer _ β G₁ ρ0 (by linarith) (base _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)) y y₁ y₂
    have pos := half_bridge_position hv w₁ w₂ (waist_radius hv.2.1.1 hε hε1) er ρ0 (by linarith) hS hε hε1 reg
      (fun y hy => ⟨(nB i hi j y hy).1.differentiableAt (by norm_num),(nB i hi j y hy).2⟩)
      (fun e y y₁ y₂ => bridge_collar_neumann hv (sheetSign_abs e) reg (nB i hi j) (nG i hi j) (nO _ (sheetSign_abs e)) y₁ y₂)
      hY (((stackFrame (a i j) (o i j) (p i j)).norm_map Y).symm.trans n)
    refine ((pos.image (stackFrame (a i j) (o i j) (p i j))).mono ?_).orthogonal hM
    exact fun Z hZ => .inr (mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨j,hZ⟩⟩)

end SteklovLean.Realization.Finite.StackOuter
