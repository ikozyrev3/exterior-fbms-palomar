module

public import SteklovLean.Realization.Flux.ActualForce
public import SteklovLean.Realization.Flux.CaseTails

@[expose] public section

/-!
# The force map is close to the identity

The estimate of prop:forcemap: `|𝒫(F)-F| ≤ C Λ^m √τ` for the doublings with `γ ≥ 1`, the doublings of genus zero (where `F = 0`), and the
stackings. The corrected surface is the auxiliary normal graph of an arbitrary height with `|w| ≤ C₀ Λ^N τ²` in the scaled `C¹` norm,
which is the estimate of prop:projected; `C₀` and `N` are given, and the constant is chosen before the parameter. The continuity
of the force map is not treated here.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.AnnulusGraph
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- The correction is small compared with the matching radius. -/
theorem correction_small {c C₀ : ℝ} (hc : 0 < c) (hC₀ : 0 < C₀) : ∃ κ : ℝ, 0 < κ ∧ ∀ {Λ τ : ℝ} (N : ℕ), 0 < τ → τ ≤ 1 →
    Λ^N*τ ≤ κ → C₀*Λ^N*τ^2 ≤ c*Real.sqrt τ := by
  refine ⟨c/C₀,by positivity,fun {Λ τ} N ht ht1 h => ?_⟩
  have s0 := Real.sqrt_nonneg τ
  have s1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr ht1
  have le : τ ≤ Real.sqrt τ := by nlinarith [Real.sq_sqrt ht.le]
  calc C₀*Λ^N*τ^2 = C₀*(Λ^N*τ)*τ := by ring
    _ ≤ C₀*(c/C₀)*τ := by gcongr
    _ = c*τ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left le hc.le

theorem prefactor {lam X a k : ℝ} (hl : 0 < lam) (h : lam ≤ X) (ha : 0 < a) (hk : 1 ≤ k) :
    0 ≤ lam/(k*a^2) ∧ lam/(k*a^2) ≤ X/a^2 := by
  refine ⟨by positivity,div_le_div₀ (hl.le.trans h) h (by positivity) (le_mul_of_one_le_left (by positivity) hk)⟩

theorem four_pi : (1:ℝ) ≤ 4*Real.pi ∧ (1:ℝ) ≤ 2*Real.pi := by
  constructor <;> linarith [Real.pi_gt_three]

theorem error_mono {C C' x Λ S S' : ℝ} {k : ℕ} (hk : k ≤ 12) (hC : 0 ≤ C) (CC : C ≤ C') (hx : 0 ≤ x) (xΛ : x ≤ Λ) (hΛ : 1 ≤ Λ)
    (hS : 0 ≤ S) (SS : S ≤ S') : C*x^k*S ≤ C'*Λ^12*S' := by
  have p : x^k ≤ Λ^12 := (pow_le_pow_left₀ hx xΛ k).trans (pow_le_pow_right₀ hΛ hk)
  have p0 : 0 ≤ x^k := pow_nonneg hx k
  have L0 : 0 ≤ Λ^12 := pow_nonneg (by linarith) 12
  exact mul_le_mul (mul_le_mul CC p p0 (hC.trans CC)) SS hS (mul_nonneg (hC.trans CC) L0)

/-- The forces of the normalized data are the prescribed ones. -/
theorem reference_forces {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} {F : IndependentDoublingForces γ b}
    {z : AdmissibleCriticalDoublingCoordinates γ b d} (h : criticalDoublingResidualMap d z = (0,0,F)) :
    independentFiniteDoublingForces d (ForceBallField.referenceData γ b d z) = F := by
  have e : independentFiniteDoublingForces d (criticalFiniteDoublingData d z.val z.property.2.2) = F := congrArg (fun x => x.2.2) h
  rw [← e]
  exact Prod.ext (funext fun r => (reference_radialForce z r.1).symm)
    (Prod.ext (funext fun r => (reference_angularForce z r.1).symm) (funext fun r => (reference_boundaryForce z r.1).symm))


/-- The estimate of prop:forcemap for one family of stackings. -/
theorem stacking_force_family {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle} {χ : ℝ → ℝ}
    {W : Plane → Plane} {q C d A A₁ r₀ β δ K δ₀ : ℝ} (hW : marksInverse W δ₀)
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr₀ : 0 < r₀) (hβ : 0 < β) (hβ1 : β < 1) :
    let n := stackingPhaseCountExcess gamma B
    ∀ (C₀ : ℝ) (N : ℕ), 0 < C₀ → ∃ C' : ℝ, 0 < C' ∧
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y E O sc R, stackCase gamma B m v χ W q C d A A₁ r₀ β δ K τ y E O sc R →
        let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
        let a := stackingPhysicalAngle n m v y
        let s := stackingPhysicalWaist n m v q τ y
        let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
        let o := stackMiddle a u
        let p := stackMiddleSlope a u
        let ρ := Real.sqrt τ
        let D := stackBridge n m v q τ y W χ E O
        let M := stackSurface a o p (m+2) ρ u D
        let Λ := |Real.log τ|
        ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {Z : Set Phase} {b : Phase × ℝ → Phase}, normalPhases M Z →
          auxiliaryFlow η Z b → ContDiffOn ℝ ∞ b (Z ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
        ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w → ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
        ∀ ϱ : ℝ, 2*ρ < ϱ → ϱ ≤ articleInitialErrorMatchingRadius τ →
          halfActualNear (4/5) b ν w (D i j) (stackFrame (a i j) (o i j) (p i j)) ρ ϱ
            (stackingForce (m+2) (stackingHeightSourceCount n) a s α i j) (C'*(Λ^(0+12+2*N)*ρ)) := by
  intro n C₀ N hC₀
  obtain ⟨N₀,hN₀,tails⟩ := stacking_tails gamma B m v (δ := δ) (A₁ := A₁) (C₀ := K) hq hq1 hC hd hA hr₀ hβ hβ1 hW hc he hs hn hm
  obtain ⟨Cf,hCf,flux⟩ := stacking_cap_fluxes n m (C := C) (W := W) (χ := χ) hq hq1 hd hA hr₀ hβ hβ1
  obtain ⟨c₂,E₂,hc₂,hE₂,half⟩ := half_actual hN₀
  obtain ⟨C',hC',table⟩ := force_table (show 0 < A+1 by linarith) hCf (show 0 < E₂*C₀ by positivity) 0 N
  obtain ⟨κ,hκ,num⟩ := correction_small hc₂ hC₀
  refine ⟨C',hC',?_⟩
  filter_upwards [tails,flux,stack_small hκ N,self_mem_nhdsWithin]
    with τ tails flux sm ht y E O sc R hcase α a s u o p ρ D M Λ ν hν η Z b hZ fl hb hη w hw i hi j ϱ hϱ hϱ'
  obtain ⟨sf,th⟩ := tails y E O sc R hcase
  obtain ⟨⟨hY,sep,data⟩,V,T,P,-⟩ := hcase
  obtain ⟨Λ1,small⟩ := sm
  have t0 : 0 < τ := ht
  have s0 : 0 < ρ := Real.sqrt_pos.mpr t0
  have t1 : τ ≤ 1 := by
    have : Real.sqrt τ ≤ 1/400 := sf.small
    nlinarith [Real.sq_sqrt t0.le,Real.sqrt_nonneg τ]
  have inner := (T i hi j).1.2.1
  have a0 : 0 < s i j := inner.2.1
  have Λ0 : 0 ≤ Λ^N := pow_nonneg (by linarith) N
  have μ0 : 0 ≤ C₀*Λ^N*τ^2 := by positivity
  have hϱ'' : ϱ ≤ 5/2*ρ := hϱ'
  have R3 : ϱ < 3*ρ := by linarith
  have R0 : 0 < ϱ := by linarith
  have cs : Cf*|Real.log τ|^2 ≤ Cf*Λ^12 := by
    have := error_mono (S := 1) (S' := 1) (by norm_num : 2 ≤ 12) hCf.le le_rfl (abs_nonneg (Real.log τ)) (le_refl Λ) Λ1
      zero_le_one le_rfl
    simpa using this
  obtain ⟨b₁,b₂⟩ := flux v y hY sep data E O (fun i hi j => ⟨(T i hi j).1.1,(T i hi j).1.2.1⟩) i hi j ϱ hϱ hϱ'
  have t := th i hi j
  have out := half t.valid sf.small t.low s0 hν sf.out hZ fl hb hw hη μ0 (num N t0 t1 small) sf.free sf.curve t.side t.edge hϱ R3
    (F := stackingForce (m+2) (stackingHeightSourceCount n) a s α i j) (c₀ := 4/5) (by norm_num) rfl b₁ b₂
  obtain ⟨P₁,P₂⟩ := prefactor (lam := 4/5) (X := (A+1)*Λ^0) (by norm_num) (by rw [pow_zero]; linarith) a0 four_pi.2
  refine ⟨out.1,fun r₁ hr₁ g₁ g₂ l₁ l₂ => (out.2 r₁ hr₁ g₁ g₂ l₁ l₂).trans ?_⟩
  exact table Λ1 t0 t1 a0 (inner.2.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) a0.le))
    (inner.2.2.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) t0.le)) hϱ hϱ'' P₁ P₂
    (error_mono (by norm_num) hCf.le le_rfl (abs_nonneg _) (le_refl Λ) Λ1 (by positivity) le_rfl) (by positivity) cs (by positivity)
    (by rw [← mul_assoc,← mul_assoc])


end SteklovLean.Realization.Flux
