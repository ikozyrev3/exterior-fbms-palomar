module

public import SteklovLean.Realization.Assembly.StackCase
public import SteklovLean.Realization.Flux.CurvatureCases
public import SteklovLean.Realization.Flux.ForceMap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The common family of stackings: construction, embedding and flux

`StackingParameters` lists the constants of the construction, `StackingMember` says that given data are a stacking of the family
for the parameter `τ` and the forces `f`. `stacking_members_exist` constructs a member for every small `τ` and every force of a fixed
ball. All other theorems hold for every member, with constants chosen before `τ`. The operator is added in `StackCommon`. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Embedding SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
private abbrev Plane := ℝ × ℝ
private abbrev E3 := ExteriorAmbient
private abbrev Phase := ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- Free boundary, tube, auxiliary graphs, existence of the mean curvature and **prop:initialerror** at one stacking. -/
def caseGeometry (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (χ : ℝ → ℝ)
    (W : Plane → Plane) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ)
    (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ) (R : E3 → ℝ)
    (β δ' c c₀ c₁ κ C₂ : ℝ) : Prop :=
  let S := caseSurface gamma B m v χ W q τ y E O
  freeBoundary S ∧ (∀ X ∈ S, c₁*τ ≤ R X) ∧ auxiliaryGraphs S τ c₀ ∧ embeddedTube S τ c ∧
  (∀ ν : E3 → E3, ∃ H : E3 → ℝ, ∀ X ∈ S, curvatureAt S (ν X) X (H X)) ∧
  ∀ (ν : E3 → E3) (H : E3 → ℝ), unitNormalOn S ν → (∀ X ∈ S, curvatureAt S (ν X) X (H X)) →
    caseNormLE gamma B m v χ W q τ y E O R β κ δ' (C₂*(τ^2*|Real.log τ|^6)) fun X => Ω X*R X^2*H X

/-- **The flux estimate of prop:forcemap** at one stacking: for every height of size `C₀ Λ^N τ²` the actual force of every half bridge
is `C' Λ^(12+2N) √τ`-close to the finite force. -/
def caseForce (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (χ : ℝ → ℝ)
    (W : Plane → Plane) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ)
    (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ) (R : E3 → ℝ)
    (C₀ : ℝ) (N : ℕ) (C' : ℝ) : Prop :=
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
  let Λ := |Real.log τ|
  ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {Z : Set Phase} {b : Phase × ℝ → Phase}, normalPhases M Z →
    auxiliaryFlow η Z b → ContDiffOn ℝ ∞ b (Z ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
  ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w → ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
  ∀ ϱ : ℝ, 2*ρ < ϱ → ϱ ≤ articleInitialErrorMatchingRadius τ →
    halfActualNear (4/5) b ν w (D i j) (stackFrame (a i j) (o i j) (p i j)) ρ ϱ
      (stackingForce (m+2) (stackingHeightSourceCount n) a s α i j) (C'*(Λ^(0+12+2*N)*ρ))

/-- **lem:pairing and the axial flux** at one stacking: the forces determine the sources, and one source vanishes if all others do. -/
def casePairing (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (χ : ℝ → ℝ)
    (W : Plane → Plane) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ)
    (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ) (R : E3 → ℝ)
    (α' δ' C₀ : ℝ) (N : ℕ) (S ε C₁ : ℝ) : Prop :=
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
  let Λ := |Real.log τ|
  ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {Z : Set Phase} {b : Phase × ℝ → Phase}, normalPhases M Z →
    auxiliaryFlow η Z b → ContDiffOn ℝ ∞ b (Z ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
  ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w →
    (∀ k ∈ Finset.Icc 1 (m+2), ∃ w₀ B' T, endHeight α' δ' B' T w₀
      (fun x => w (outerSheet (4/5) (u k) (cylinderPoint (Real.artanh (4/5)) x)))) →
  (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, halfPairing (4/5) M b ν R w (D i j) (stackFrame (a i j) (o i j) (p i j)) S ε ρ (C₁*(Λ^(N+1)*τ))) ∧
  ∀ Q : E3 → ℝ, sourceEq M b ν R w Q →
    (∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackCut a o p (m+2) ρ k (u k), Q (outerSheet (4/5) (u k) x) = 0) →
  ∀ z : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ,
    (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, halfSource ν Q (D i j) ρ (stackFrame (a i j) (o i j) (p i j)) S (2*(s i j/ε)) (4*ρ) (z i j)) →
  ∀ i₀ ∈ Finset.Ioo 0 (m+2), ∀ j₀, (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (⟨i,j⟩ : Σ i, Fin (stackingHeightSourceCount n i)) ≠ ⟨i₀,j₀⟩ → z i j = 0) →
    z i₀ j₀ = 0

/-- **lem:ends** at one stacking: the growths are positive and increasing, every end of the graph of a height is graphical, the total
curvature is finite, and the ends are regular if the graph is minimal. -/
def caseEnds (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (χ : ℝ → ℝ)
    (W : Plane → Plane) (q τ : ℝ) (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ)
    (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ) (R : E3 → ℝ)
    (α' δ' C₀ : ℝ) (N : ℕ) : Prop :=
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
  let Λ := |Real.log τ|
  ((∀ k ∈ Finset.Icc 1 (m+2), 0 < stackGrowth α k) ∧ StrictMonoOn (stackGrowth α) (Finset.Icc 1 (m+2))) ∧
  ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {Z : Set Phase} {b : Phase × ℝ → Phase}, normalPhases M Z →
    auxiliaryFlow η Z b → ContDiffOn ℝ ∞ b (Z ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
  ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w →
    (∀ k ∈ Finset.Icc 1 (m+2), ∃ w₀ B' T, endHeight α' δ' B' T w₀
      (fun x => w (outerSheet (4/5) (u k) (cylinderPoint (Real.artanh (4/5)) x)))) →
    (∀ k ∈ Finset.Icc 1 (m+2), graphicalEnd α' δ' (stackGrowth α k) (4/5) (u k) b ν w) ∧
    finiteCurvature M (graphOver b ν w) ∧
    (sourceEq M b ν R w (fun _ => 0) → ∀ k ∈ Finset.Icc 1 (m+2), regularEnd α' δ' (stackGrowth α k) (4/5) (u k) b ν w)

/-- The constants and the auxiliary functions of the construction. This is data only; see `StackingParameters.Admissible`. -/
structure StackingParameters (n : ℕ → ℕ) (m : ℕ) where
  /-- ratio of the waists of consecutive interfaces -/
  q : ℝ
  /-- radius of the force ball -/
  r : ℝ
  /-- constants of the scale function -/
  δ : ℝ
  K : ℝ
  /-- constants of the chart `W` and of the bridges -/
  δ₀ : ℝ
  r₀ : ℝ
  A : ℝ
  A₁ : ℝ
  C₁ : ℝ
  /-- bound of the heights and separation of the angles -/
  C : ℝ
  d : ℝ
  /-- bound of the base points of the middle graphs -/
  κ : ℝ
  /-- solution of the finite problem -/
  psi : ℝ × StackingFinitePhases n m → StackingFinitePhases n m × StackingHeightVariables n m
  W : Plane → Plane
  /-- the force profile -/
  χ : ℝ → ℝ

/-- The conditions on the constants; `stacking_members_exist` proves them for the constants of the construction. -/
def StackingParameters.Admissible {n : ℕ → ℕ} {m : ℕ} (P : StackingParameters n m) : Prop :=
  (0 < P.q ∧ P.q < 1) ∧ 0 < P.r ∧ (0 < P.δ ∧ P.δ ≤ 1/8) ∧ marksInverse P.W P.δ₀ ∧ 0 < P.r₀ ∧ 0 < P.A ∧ 0 < P.C₁ ∧ 0 < P.C ∧
  0 < P.d ∧ (ContDiff ℝ ∞ P.χ ∧ (∀ x, P.χ (-x) = P.χ x) ∧ tsupport P.χ ⊆ Ioo (-1) 1 ∧ (∀ x, 0 ≤ P.χ x) ∧ 0 < forceMass P.χ) ∧
  ContDiffAt ℝ ∞ P.psi 0

/-- **A stacking of the family** with parameters `P`, for `τ` and the prescribed forces `f`: `y` is the solution of the finite problem
with these forces, and `E`, `O`, `sc`, `R` are middle graphs, outer graphs and scale functions of the pregluing. -/
def StackingMember (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (β : ℝ)
    (P : StackingParameters (stackingPhaseCountExcess gamma B) m) (τ : ℝ) (f : StackingFinitePhases (stackingPhaseCountExcess gamma B) m)
    (y : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m)
    (E : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → ℝ → ℝ)
    (O : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → ℝ → Plane → ℝ)
    (sc : (i : ℕ) → Fin (stackingHeightSourceCount (stackingPhaseCountExcess gamma B) i) → E3 → ℝ) (R : E3 → ℝ) : Prop :=
  y = (1/|Real.log τ|,P.psi (1/|Real.log τ|,f)) ∧
  stackingPhysicalExactEquations (stackingPhaseCountExcess gamma B) m v P.q τ |Real.log τ| y f ∧
  stackCase gamma B m v P.χ P.W P.q P.C P.d P.A P.A₁ P.r₀ β P.δ P.K τ y E O sc R ∧
  caseScaleEnds gamma B m v P.q P.δ P.K τ y R ∧ caseOuterSize gamma B m v P.W P.q P.C₁ τ y E O ∧
  caseSmall gamma B m v P.W P.q P.d P.r₀ P.κ τ y E

/-- **The family exists**: for every small `τ` and every force `‖f‖ ≤ r` there is a stacking with these forces. The base points of the
middle graphs are smaller than `κ₀ W d`, for an arbitrary positive function `κ₀`. -/
theorem stacking_members_exist (gamma B m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (κ₀ : (Plane → Plane) → ℝ → ℝ) (hκ₀ : ∀ W d, 0 < κ₀ W d) :
    ∃ v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle,
      v 0 = stackingFirstPolygon (stackingPhaseCountExcess gamma B 0+1) ∧
      ∀ eps : ℝ, 0 < eps → ∃ P : StackingParameters (stackingPhaseCountExcess gamma B) m,
        P.q < eps ∧ P.Admissible ∧ P.κ = κ₀ P.W P.d ∧
        ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f, ‖f‖ ≤ P.r → ∃ y E O sc R, StackingMember gamma B m v β P τ f y E O sc R := by
  obtain ⟨v,hv,fam⟩ := stacking_source_small gamma B m hβ hβ1 (fun W _ _ d => κ₀ W d) (fun W _ _ d => hκ₀ W d)
  refine ⟨v,hv,fun eps heps => ?_⟩
  obtain ⟨q,r,δ,K,δ₀,r₀,A,A₁,C₁,C,d,psi,W,χ,hq,hqe,hr,hδ,-,hW,hr₀,⟨hA,hC₁,hC,hd⟩,hχ,smooth,G⟩ := fam eps heps
  refine ⟨⟨q,r,δ,K,δ₀,r₀,A,A₁,C₁,C,d,κ₀ W d,psi,W,χ⟩,hqe.trans_le (min_le_left _ _),
    ⟨⟨hq,hqe.trans_le (min_le_right _ _)⟩,hr,hδ,hW,hr₀,hA,hC₁,hC,hd,hχ,smooth⟩,rfl,?_⟩
  filter_upwards [G] with τ G f hf
  obtain ⟨ex,hY,E,O,V,T,P⟩ := G f hf
  obtain ⟨-,-,-,-,-,-,⟨sc,R,h₁,h₂,h₃⟩,-⟩ := id P
  exact ⟨_,E,O,sc,R,rfl,ex,⟨hY,V,fun i hi j => ⟨⟨(T i hi j).1.1.toStack,(T i hi j).1.2.1,(T i hi j).1.2.2.1⟩,(T i hi j).2⟩,P,h₁,h₂⟩,
    h₃,fun i hi j => (T i hi j).1.2.2.2,fun i hi j => (T i hi j).1.1⟩

variable {gamma B m : ℕ} {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle} {β : ℝ}
  {P : StackingParameters (stackingPhaseCountExcess gamma B) m}

/-- Geometry, tube, existence of the mean curvature and prop:initialerror, for every member of the family. -/
theorem stacking_member_geometry (hP : P.Admissible) (hβ : 0 < β) (hβ1 : β < 1) {δ' : ℝ} (hδ' : δ' < 1) :
    ∃ c c₀ c₁ κ C₂ : ℝ, 0 < c ∧ 0 < c₀ ∧ 0 < c₁ ∧ 0 < κ ∧ 0 < C₂ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y E O sc R,
      StackingMember gamma B m v β P τ f y E O sc R →
      caseGeometry gamma B m v P.χ P.W P.q τ y E O R β δ' c c₀ c₁ κ C₂ := by
  obtain ⟨⟨hq,hq1⟩,-,⟨hδ,hδ1⟩,hW,hr₀,hA,hC₁,hC,hd,⟨hc,he,hs,hn,hm⟩,-⟩ := hP
  obtain ⟨c,c₀,c₁,h,h₀,h₁,G⟩ := stacking_case_geometry (gamma := gamma) (B := B) (m := m) (v := v) (A₁ := P.A₁) (K := P.K)
    hW hc he hs hn hm hq hq1.le hC hd hA hr₀ hβ hβ1 hδ hδ1 hC₁
  obtain ⟨κ,C₂,hκ,hC₂,H⟩ := stacking_case_error (gamma := gamma) (B := B) (m := m) (v := v) (W := P.W) (A₁ := P.A₁) (K := P.K)
    hδ' hc he hs hn hm hq hq1.le hC hd hA hr₀ hβ hβ1 hδ hδ1
  refine ⟨c,c₀,c₁,κ,C₂,h,h₀,h₁,hκ,hC₂,?_⟩
  filter_upwards [G,H] with τ G H f y E O sc R M
  obtain ⟨-,-,M₁,M₂,M₃,-⟩ := M
  obtain ⟨g₁,g₂,g₃,g₄⟩ := G y E O sc R M₁ M₂ M₃
  exact ⟨g₁,g₂,g₃,g₄,H y E O sc R M₁ M₂⟩

/-- The estimate of prop:forcemap for every member of the family. -/
theorem stacking_member_force (hP : P.Admissible) (hβ : 0 < β) (hβ1 : β < 1) (C₀ : ℝ) (N : ℕ) (hC₀ : 0 < C₀) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y E O sc R, StackingMember gamma B m v β P τ f y E O sc R →
      caseForce gamma B m v P.χ P.W P.q τ y E O R C₀ N C' := by
  obtain ⟨⟨hq,hq1⟩,-,-,hW,hr₀,hA,-,hC,hd,⟨hc,he,hs,hn,hm⟩,-⟩ := hP
  obtain ⟨C',hC',G⟩ := stacking_force_family (gamma := gamma) (B := B) (m := m) (v := v) (A₁ := P.A₁) (δ := P.δ) (K := P.K)
    hW hc he hs hn hm hq hq1.le hC hd hA hr₀ hβ hβ1 C₀ N hC₀
  refine ⟨C',hC',?_⟩
  filter_upwards [G] with τ G f y E O sc R M
  exact G y E O sc R M.2.2.1


/-- lem:ends for every member of the family. -/
theorem stacking_member_ends (hP : P.Admissible) (hβ : 0 < β) (hβ1 : β < 1) {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1)
    (hδ' : 0 < δ') (hδ1' : δ' < 1) (C₀ : ℝ) (N : ℕ) (hC₀ : 0 < C₀) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y E O sc R, StackingMember gamma B m v β P τ f y E O sc R →
      caseEnds gamma B m v P.χ P.W P.q τ y E O R α' δ' C₀ N := by
  obtain ⟨⟨hq,hq1⟩,-,⟨hδ,hδ1⟩,hW,hr₀,hA,-,hC,hd,⟨hc,he,hs,hn,hm⟩,-⟩ := hP
  filter_upwards [stacking_ends_graph gamma B m v P.χ P.W P.A₁ P.r₀ β P.δ P.K hq hq1.le hC hd hA hα hα1 hδ' hδ1' N hC₀,
    stacking_ends_regular gamma B m v P.χ P.W P.A₁ P.r₀ β P.δ P.K hq hq1.le hC hd hA hα hα1 hδ' hδ1' N hC₀,
    stacking_total_curvature gamma B m v hc he hs hn hm P.W P.A₁ P.K hq hq1.le hC hd hA hr₀ hβ hβ1 hδ hδ1 hα hα1 hδ' hδ1' N hC₀]
    with τ gr re cu f y E O sc R M
  obtain ⟨-,-,hcase,hRe,-⟩ := M
  refine ⟨(gr y E O sc R hcase).1,fun {ν} hν {η Z b} hZ fl hb hη {w} hw dw => ⟨fun k hk => ?_,?_,fun src k hk => ?_⟩⟩
  · obtain ⟨w₀,B',T',e⟩ := dw k hk
    exact (gr y E O sc R hcase).2 hν hZ fl hη hw k hk e
  · exact cu y E O sc R hcase hRe hν hZ fl hb hη hw dw
  · obtain ⟨w₀,B',T',e⟩ := dw k hk
    exact re y E O sc R hcase hν hZ fl hη hw src k hk e


end SteklovLean.Realization.Assembly
