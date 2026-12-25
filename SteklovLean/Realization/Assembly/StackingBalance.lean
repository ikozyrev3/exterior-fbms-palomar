module

public import SteklovLean.Realization.Analytic.PairingAmplitudes
public import SteklovLean.Realization.Assembly.StackingBridges
public import SteklovLean.Realization.Assembly.StackingContinuous
public import SteklovLean.Realization.Assembly.StackingSmallAnnulus

@[expose] public section

/-! # The fixed point of thm:existence for the stackings

The independent forces are the forces at all half bridges except the first one. By lem:pairing the actual force at a bridge is `-c P z` with `c > 0` and `P` close to `-1`; by prop:forcemap it is close to the prescribed force. So the rescaled amplitudes `c z(f)` at these bridges
are close to `f` and continuous in `f`, and Brouwer's theorem gives a force at which they all vanish. No symmetry is used. The amplitude at the first bridge vanishes by the balance of the axial flux (`stacking_balanced_force`). -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
  SteklovLean.Realization.Embedding SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
open Steklov.Realization.Analytic (StackBridge IsHalfPairing halfPairing_amplitude stackingPhysicalWaist_continuous)
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- **Brouwer's theorem for the amplitudes of a stacking.** `z` are continuous amplitudes on the ball of radius `r` of the forces with vanishing first component, `c` positive continuous factors. At every bridge except the first one the actual force satisfies the pairing and is `r / 2`-close to the
prescribed one. Then there is a force at which the amplitudes at all these bridges vanish. -/
theorem exists_balanced_stacking {n : ℕ → ℕ} {m : ℕ} {r : ℝ} (hr : 0 ≤ r) {z c : closedBall (0 : StackingFinitePhases n m) r → StackBridge n m → ℝ} (hz : Continuous z) (hc : Continuous c) (pc : ∀ f e, 0 < c f e)
    (near : ∀ f (e : StackBridge n m), ¬(e.1 = 0 ∧ e.2 = 0) → ∃ g, IsHalfPairing (c f e) (z f e) g ∧ |g - f.1.1 e.1 e.2| ≤ r / 2) : ∃ f, ∀ e : StackBridge n m, ¬(e.1 = 0 ∧ e.2 = 0) → z f e = 0 := by
  classical
  -- the rescaled amplitudes with the first component replaced by zero
  let A : closedBall (0 : StackingFinitePhases n m) r → (i : Fin (m + 1)) → Fin (n i.val + 1) → ℝ := fun f i j => if i = 0 ∧ j = 0 then 0 else c f ⟨i, j⟩ * z f ⟨i, j⟩
  have hA : Continuous A := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [A]
    split_ifs
    · exact continuous_const
    · exact ((continuous_apply _).comp hc).mul ((continuous_apply _).comp hz)
  let Q : closedBall (0 : StackingFinitePhases n m) r → StackingFinitePhases n m := fun f => ⟨A f, by change A f 0 0 = 0; simp [A]⟩
  have hQ : Continuous Q := hA.subtype_mk _
  let P : StackingFinitePhases n m → StackingFinitePhases n m := fun f => if h : f ∈ closedBall 0 r then Q ⟨f, h⟩ else 0
  have eP (f : closedBall (0 : StackingFinitePhases n m) r) : P f.1 = Q f := dite_eq_left f.2
  have hP : ContinuousOn P (closedBall 0 r) := continuousOn_iff_continuous_domRestrict.mpr (hQ.congr fun f => (eP f).symm)
  have b (f : closedBall (0 : StackingFinitePhases n m) r) (i j) : |f.1.1 i j| ≤ r := by
    have h1 : ‖f.1.1‖ ≤ r := mem_closedBall_zero_iff.mp f.2
    exact (norm_le_pi_norm (f.1.1 i) j).trans ((norm_le_pi_norm f.1.1 i).trans h1)
  obtain ⟨f, hf, e, -⟩ := Steklov.Realization.Nonlinear.Brouwer.exists_zero_of_near_id hr hP fun f h => by
    rw [show P f = Q ⟨f, h⟩ from eP ⟨f, h⟩]
    change ‖A ⟨f, h⟩ - f.1‖ ≤ r
    refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => (pi_norm_le_iff_of_nonneg hr).mpr fun j => ?_
    change |A ⟨f, h⟩ i j - f.1 i j| ≤ r
    by_cases h0 : i = 0 ∧ j = 0
    · have e : A ⟨f, h⟩ i j = 0 := ite_eq_left h0
      obtain ⟨rfl, rfl⟩ := h0
      have e2 : f.1 0 0 = 0 := f.2
      rw [e, e2]; simpa using hr
    · have e : A ⟨f, h⟩ i j = c ⟨f, h⟩ ⟨i, j⟩ * z ⟨f, h⟩ ⟨i, j⟩ := ite_eq_right h0
      rw [e]
      obtain ⟨g, k1, k2⟩ := near ⟨f, h⟩ ⟨i, j⟩ h0
      exact k1.near k2 (b ⟨f, h⟩ i j)
  rw [show P f = Q ⟨f, hf⟩ from eP ⟨f, hf⟩] at e
  refine ⟨⟨f, hf⟩, fun ⟨i, j⟩ h0 => ?_⟩
  have k : A ⟨f, hf⟩ i j = 0 := congrFun (congrFun (congrArg Subtype.val e) i) j
  have k' : A ⟨f, hf⟩ i j = c ⟨f, hf⟩ ⟨i, j⟩ * z ⟨f, hf⟩ ⟨i, j⟩ := ite_eq_right h0
  rw [k'] at k
  exact (mul_eq_zero.mp k).resolve_left (pc _ _).ne'

/-- **The height on one stacking with the source `Ψ z` on the bridges**: `w` has size `μ` and limits at the ends, its curvature equation has the source `Q`, and `Q` is `Ψ z` on the cores of the bridges and zero on their tails and on the sheets outside the bridges. -/
def HasStackAmplitudes (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (χ : ℝ → ℝ) (W : Plane → Plane) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ) (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ) (R : E3 → ℝ)
    (α' δ' S ε μ : ℝ) (z : StackBridge (stackingPhaseCountExcess gamma B) m → ℝ) : Prop :=
  let n := stackingPhaseCountExcess gamma B
  let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
  let a := stackingPhysicalAngle n m v y
  let s := stackingPhysicalWaist n m v q τ y
  let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
  let o := stackMiddle a u
  let p := stackMiddleSlope a u
  let ρ := Real.sqrt τ
  let D := stackBridge n m v q τ y W χ E O
  let M := stackSurface a o p (m+2) ρ u D
  ∃ (ν : E3 → E3) (η : ℝ) (V : Set Phase) (b : Phase × ℝ → Phase) (w Q : E3 → ℝ), unitNormalOn M ν ∧ normalPhases M V ∧ auxiliaryFlow η V b ∧ ContDiffOn ℝ ∞ b (V ×ˢ ball (0 : ℝ) η) ∧ μ < η ∧ heightOn M R μ w ∧
    (∀ k ∈ Finset.Icc 1 (m+2), ∃ w₀ B' T, endHeight α' δ' B' T w₀ (fun x => w (outerSheet (4/5) (u k) (cylinderPoint (Real.artanh (4/5)) x)))) ∧ sourceEq M b ν R w Q ∧
    (∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackCut a o p (m+2) ρ k (u k), Q (outerSheet (4/5) (u k) x) = 0) ∧
    ∀ e : StackBridge n m, halfSource ν Q (D (e.1.val+1) e.2) ρ (stackFrame (a (e.1.val+1) e.2) (o (e.1.val+1) e.2) (p (e.1.val+1) e.2)) S (2*(s (e.1.val+1) e.2/ε)) (4*ρ) (z e)

section member
variable {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle} {β : ℝ} {P : StackingParameters (stackingPhaseCountExcess gamma B) m}

/-- The factor between the amplitude and the force at a half bridge. -/
def stackForceFactor (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m) (e : StackBridge (stackingPhaseCountExcess gamma B) m) : ℝ :=
  (4/5) / (2 * Real.pi * stackingPhysicalWaist (stackingPhaseCountExcess gamma B) m v q τ y (e.1.val+1) e.2 ^ 2)

/-- **The amplitudes and the prescribed forces** at the members of the family: at every bridge except the first one the pairing holds with a force which is `r / 2`-close to the prescribed force, and the first amplitude vanishes if all others vanish. `S` and `ε` do not depend on the size of the height. -/
theorem stacking_amplitude_pairing (hP : P.Admissible) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ S ε : ℝ, (1 < S ∧ 0 < ε ∧ ε ≤ 1/16) ∧ ∀ {α' δ' : ℝ}, 0 < α' → α' < 1 → 0 < δ' → δ' < 1 → ∀ (C₀ : ℝ) (N : ℕ), 0 < C₀ → ∀ r : ℝ, 0 < r →
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y E O sc R, StackingMember gamma B m v β P τ f y E O sc R → ∀ z, HasStackAmplitudes gamma B m v P.χ P.W P.q τ y E O R α' δ' S ε (C₀*|Real.log τ|^N*τ^2) z →
        (∀ e, 0 < stackForceFactor gamma B m v P.q τ y e) ∧
        (∀ e : StackBridge (stackingPhaseCountExcess gamma B) m, ¬(e.1 = 0 ∧ e.2 = 0) → ∃ g, IsHalfPairing (stackForceFactor gamma B m v P.q τ y e) (z e) g ∧ |g - f.1 e.1 e.2| ≤ r / 2) ∧
        ((∀ e : StackBridge (stackingPhaseCountExcess gamma B) m, ¬(e.1 = 0 ∧ e.2 = 0) → z e = 0) → z = 0) := by
  obtain ⟨S,ε,hS,pair⟩ := stacking_member_pairing_small (gamma := gamma) (B := B) (m := m) (v := v) hP hβ hβ1
  refine ⟨S,ε,hS,fun {α' δ'} hα hα1 hδ hδ1 C₀ N hC₀ r hr => ?_⟩
  have hε := hS.2.1
  obtain ⟨C₁,hC₁,pair⟩ := pair hα hα1 hδ hδ1 C₀ N hC₀
  obtain ⟨C,hC,force⟩ := stacking_member_force (gamma := gamma) (B := B) (m := m) (v := v) hP hβ hβ1 C₀ N hC₀
  obtain ⟨c,K,hc,hK,waist⟩ := stacking_waists (gamma := gamma) (B := B) (m := m) (v := v) (β := β) hP
  have sq : Tendsto (fun τ : ℝ => Real.sqrt τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using Real.continuous_sqrt.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))
  filter_upwards [pair,force,waist,self_mem_nhdsWithin,sq.eventually_lt_const (show 0 < min (3/2) (ε/2)/K by positivity),
    ((PolyLog.const hC₁.le).mul (PolyLog.log.pow (N+1))).small (show (0:ℝ) < 1/8 by norm_num),Steklov.Realization.Analytic.eventually_root_log_power (C/(r/2)) (0+12+2*N)]
    with τ pair force waist ht small e1 e2 f y E O sc R mem z amp
  change 0 < τ at ht
  have r0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have rr : Real.sqrt τ*Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  rw [lt_div_iff₀ hK] at small
  have s₁ := small.trans_le (min_le_left _ _)
  have s₂ := small.trans_le (min_le_right _ _)
  obtain ⟨ν,η,V,b,w,Q,hν,hV,fl,hb,hη,hw,ends,eq,q0,src⟩ := amp
  obtain ⟨pa,last⟩ := pair f y E O sc R mem hν hV fl hb hη hw ends
  have fo := force f y E O sc R mem hν hV fl hb hη hw
  have E1 : C₁*(|Real.log τ|^(N+1)*τ) ≤ 1/8 := by
    have := e1; rwa [mul_assoc] at this
  have E2 : C*(|Real.log τ|^(0+12+2*N)*Real.sqrt τ) ≤ r/2 := by
    rw [div_mul_eq_mul_div,div_le_one (by positivity)] at e2
    linarith
  have hi (e : StackBridge (stackingPhaseCountExcess gamma B) m) : e.1.val+1 ∈ Finset.Ioo 0 (m+2) := Finset.mem_Ioo.mpr ⟨Nat.succ_pos _,Nat.succ_lt_succ e.1.isLt⟩
  have e₁ : articleInitialErrorMatchingRadius τ = 5/2*Real.sqrt τ := rfl
  refine ⟨fun e => ?_,fun e he => ?_,fun others => ?_⟩
  · obtain ⟨-,w₁,-⟩ := waist f y E O sc R mem _ (hi e) e.2
    have : 0 < stackingPhysicalWaist (stackingPhaseCountExcess gamma B) m v P.q τ y (e.1.val+1) e.2 := lt_of_lt_of_le (by positivity) w₁
    unfold stackForceFactor
    positivity
  · obtain ⟨e',-,w₂⟩ := waist f y E O sc R mem _ (hi e) e.2
    have a₁ : (stackBridge (stackingPhaseCountExcess gamma B) m v P.q τ y P.W P.χ E O (e.1.val+1) e.2).a ≤ K*τ := e'.le.trans w₂
    obtain ⟨g,g1,g2⟩ := halfPairing_amplitude (pa _ (hi e) e.2) E1 (fo _ (hi e) e.2 (articleInitialErrorMatchingRadius τ) (by rw [e₁]; linarith) le_rfl) (by rw [e₁]; linarith)
      (by rw [e₁]; linarith) (by rw [← mul_div_assoc,div_le_iff₀ hε]; nlinarith) (by rw [e₁]; nlinarith) eq (src e)
    refine ⟨g,g1,?_⟩
    rw [← mem.2.1.2.1 e.1 e.2 he]
    exact g2.trans E2
  · -- the amplitudes with the indices of the finite problem
    let z' : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ := fun i => match i with
      | 0 => fun _ => 0
      | k+1 => fun j => if h : k < m+1 then z ⟨⟨k,h⟩,j⟩ else 0
    have ez (e : StackBridge (stackingPhaseCountExcess gamma B) m) : z' (e.1.val+1) e.2 = z e := dite_eq_left e.1.isLt
    have z0 := last Q eq q0 z' (fun i h j => by
      obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by have := (Finset.mem_Ioo.mp h).1; omega⟩
      have hk : k < m+1 := by have := (Finset.mem_Ioo.mp h).2; omega
      have := src ⟨⟨k,hk⟩,j⟩
      rwa [← ez] at this) 1 (Finset.mem_Ioo.mpr ⟨one_pos,by omega⟩) (0 : Fin (stackingPhaseCountExcess gamma B 0+1)) fun i h j ne => by
      obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by have := (Finset.mem_Ioo.mp h).1; omega⟩
      have hk : k < m+1 := by have := (Finset.mem_Ioo.mp h).2; omega
      refine (ez ⟨⟨k,hk⟩,j⟩).trans (others ⟨⟨k,hk⟩,j⟩ fun ⟨h1,h2⟩ => ne ?_)
      obtain rfl : k = 0 := congrArg Fin.val h1
      have h2' : j = (0 : Fin (stackingPhaseCountExcess gamma B 0+1)) := h2
      rw [h2']
    funext e
    by_cases he : e.1 = 0 ∧ e.2 = 0
    · obtain ⟨⟨k,hk⟩,j⟩ := e
      obtain ⟨h1,h2⟩ := he
      obtain rfl : k = 0 := congrArg Fin.val h1
      have h2' : j = (0 : Fin (stackingPhaseCountExcess gamma B 0+1)) := h2
      subst h2'
      exact (ez ⟨⟨0,hk⟩,_⟩).symm.trans z0
    · exact others e he

/-- **A force without sources.** For a family of stackings over the ball of radius `r` of the forces with continuous data `y` and continuous amplitudes `z` there is a force at which all amplitudes vanish. -/
theorem stacking_balanced_force (hP : P.Admissible) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ S ε : ℝ, (1 < S ∧ 0 < ε ∧ ε ≤ 1/16) ∧ ∀ {α' δ' : ℝ}, 0 < α' → α' < 1 → 0 < δ' → δ' < 1 → ∀ (C₀ : ℝ) (N : ℕ), 0 < C₀ → ∀ r : ℝ, 0 < r → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (y : closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r → StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
        (E : closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r → (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ) (O : closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r → (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ)
        (sc : closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r → (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → E3 → ℝ) (R : closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r → E3 → ℝ), Continuous y → (∀ f, StackingMember gamma B m v β P τ f.1 (y f) (E f) (O f) (sc f) (R f)) →
        ∀ z : closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r → StackBridge (stackingPhaseCountExcess gamma B) m → ℝ, Continuous z →
          (∀ f, HasStackAmplitudes gamma B m v P.χ P.W P.q τ (y f) (E f) (O f) (R f) α' δ' S ε (C₀*|Real.log τ|^N*τ^2) (z f)) → ∃ f, z f = 0 := by
  obtain ⟨S,ε,hS,main⟩ := stacking_amplitude_pairing (gamma := gamma) (B := B) (m := m) (v := v) hP hβ hβ1
  refine ⟨S,ε,hS,fun {α' δ'} hα hα1 hδ hδ1 C₀ N hC₀ r hr => ?_⟩
  filter_upwards [main hα hα1 hδ hδ1 C₀ N hC₀ r hr] with τ main y E O sc R hy mem z hz amp
  have key (f) := main f.1 _ _ _ _ _ (mem f) _ (amp f)
  have w0 (f) (e : StackBridge (stackingPhaseCountExcess gamma B) m) : 2 * Real.pi * stackingPhysicalWaist (stackingPhaseCountExcess gamma B) m v P.q τ (y f) (e.1.val+1) e.2 ^ 2 ≠ 0 := fun h => by
    have := (key f).1 e
    rw [stackForceFactor,h,div_zero] at this
    exact lt_irrefl _ this
  obtain ⟨f,hf⟩ := exists_balanced_stacking hr.le hz (c := fun f e => stackForceFactor gamma B m v P.q τ (y f) e)
    (continuous_pi fun e => continuous_const.div (continuous_const.mul (((stackingPhysicalWaist_continuous v P.q τ (e.1.val+1) e.2).comp hy).pow 2)) fun f => w0 f e) (fun f => (key f).1) fun f => (key f).2.1
  exact ⟨f,(key f).2.2 hf⟩
end member


end SteklovLean.Realization.Assembly
