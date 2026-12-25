module

public import SteklovLean.Realization.Assembly.DoublingFamily
public import SteklovLean.Realization.Assembly.GenusZeroTopology

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The common family of doublings of genus zero: construction, embedding and flux

There are no full bridges and no free forces: for every small `d` there is one member. As for `γ ≥ 1`, all theorems hold for every
member, with constants chosen before `d`. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Embedding SteklovLean.Realization.Flux
open SteklovLean.Realization.Flux.EndDecay
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
private abbrev E3 := ExteriorAmbient
private abbrev Phase := ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega


/-- The constants of the construction. This is data only; see `GenusZeroParameters.Admissible`. -/
structure GenusZeroParameters where
  /-- size of the collar charts -/
  r : ℝ
  /-- constant of the half bridges -/
  K : ℝ
  /-- constants of the scale function -/
  δ : ℝ
  C₀ : ℝ

/-- The conditions on the constants. -/
def GenusZeroParameters.Admissible (P : GenusZeroParameters) : Prop :=
  0 < P.r ∧ 0 < P.K ∧ (0 < P.δ ∧ 2*P.δ ≤ 1/8192) ∧ 0 < P.C₀

/-- The data of one doubling of genus zero: collars, middle graphs and gaps of the half bridges, scale functions. Only data. -/
structure GenusZeroData (b : ℕ) [NeZero b] (r d : ℝ) where
  a : collarAtlas (genusZeroNativeData b d) (genusZeroWaist b d) d r
  B : ZMod b → ℝ → ℝ → ℝ
  v : ZMod b → ℂ → ℝ
  s : Fin 0 ⊕ ZMod b → E3 → ℝ
  R : E3 → ℝ

variable {b : ℕ} [NeZero b] {r d : ℝ}

namespace GenusZeroData
/-- The half bridges. -/
def D (X : GenusZeroData b r d) (χ : ℝ → ℝ) (α : ℝ) : HalfInputs (ZMod b) := ⟨χ,fun _ => genusZeroWaist b d,fun _ => 0,α,X.B,X.v⟩
/-- All bridges. -/
def Q (X : GenusZeroData b r d) (χ : ℝ → ℝ) (α : ℝ) : Fin 0 ⊕ ZMod b → Set E3 :=
  Sum.elim (fun k => Fin.elim0 k) fun j => range ((X.D χ α).patch X.a j)
/-- The surface: the retained sheets and all bridges. -/
def surface (X : GenusZeroData b r d) (χ : ℝ → ℝ) (α : ℝ) : Set E3 :=
  doublingSurface (genusZeroNativeData b d) (genusZeroWaist b d) d (X.Q χ α)
end GenusZeroData

/-- The topology of the pregluing: exterior, closed, path connected, two ends, `b` boundary circles on the sphere, a topological surface
with these rims whose capped surface has first rational rank zero, and a normal which alternates on the two sheets. -/
def genusZeroTopology (X : GenusZeroData b r d) (χ : ℝ → ℝ) (α : ℝ) : Prop :=
  let M := X.surface χ α
  let T := M ∩ {X | ‖X‖ = 1}
  M ⊆ {X | 1 ≤ ‖X‖} ∧ IsClosed M ∧ IsPathConnected M ∧ Nat.card (CompactComplementEnds.SourceEnd ↥M) = 2 ∧
  Nat.card (ConnectedComponents ↥T) = b ∧ Nonempty ((Fin b × Circle) ≃ₜ ↥T) ∧ surfaceWithRim M b ∧ sheetCaps M (Fin 2) b ∧
  markedCapRank {x : ↥M | ‖x.val‖ = 1} 0 ∧ sheetOriented (genusZeroNativeData b d) (genusZeroWaist b d) d M

/-- **A doubling of genus zero of the family** with constants `P`, for `d`. -/
def GenusZeroMember (χ : ℝ → ℝ) (α : ℝ) (P : GenusZeroParameters) (X : GenusZeroData b P.r d) : Prop :=
  genusZeroCase b χ α P.r P.K P.δ d X.a X.B X.v X.s X.R ∧
  doublingScaleEnds (genusZeroNativeData b d) (genusZeroWaist b d) P.δ P.C₀ X.R ∧ genusZeroTopology X χ α

/-- Embedding, tube and initial error of one doubling of genus zero. -/
def genusZeroGeometry (X : GenusZeroData b r d) (χ : ℝ → ℝ) (α δ' c c₀ κ C : ℝ) : Prop :=
  let τ := genusZeroWaist b d
  let M := X.surface χ α
  freeBoundary M ∧ (∀ Y ∈ M, 1/4*τ ≤ X.R Y) ∧ auxiliaryGraphs M τ c₀ ∧ embeddedTube M τ c ∧
  (∀ ν : E3 → E3, ∃ H : E3 → ℝ, ∀ Y ∈ M, curvatureAt M (ν Y) Y (H Y)) ∧
  ∀ (ν : E3 → E3) (H : E3 → ℝ), unitNormalOn M ν → (∀ Y ∈ M, curvatureAt M (ν Y) Y (H Y)) →
    doublingNormLE (genusZeroNativeData b d) τ d (X.Q χ α) X.R α κ δ' (C*(τ^2*|Real.log τ|^23)) (fun Y => Ω Y*X.R Y^2*H Y)


/-- **lem:ends** at one doubling of genus zero. -/
def genusZeroEnds (X : GenusZeroData b r d) (χ : ℝ → ℝ) (α α' δ' C₀ : ℝ) (N : ℕ) : Prop :=
  let l := realizationCriticalParameter d
  let τ := genusZeroWaist b d
  let M := X.surface χ α
  let Λ := d⁻¹+|Real.log τ|
  ((∀ i, 0 < doublingGrowth τ d (genusZeroNativeData b d) i) ∧ StrictMono (doublingGrowth τ d (genusZeroNativeData b d))) ∧
  ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
    auxiliaryFlow η W β → ContDiffOn ℝ ∞ β (W ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
  ∀ {w : E3 → ℝ}, heightOn M X.R (C₀*Λ^N*τ^2) w →
    (∀ i : Fin 2, ∃ w₀ B' T, endHeight α' δ' B' T w₀
      (fun x => w (outerSheet l (doublingSheets τ d (genusZeroNativeData b d) i) (cylinderPoint (Real.artanh l) x)))) →
    (∀ i, graphicalEnd α' δ' (doublingGrowth τ d (genusZeroNativeData b d) i) l (doublingSheets τ d (genusZeroNativeData b d) i) β ν w) ∧
    finiteCurvature M (graphOver β ν w) ∧
    (sourceEq M β ν X.R w (fun _ => 0) → ∀ i, regularEnd α' δ' (doublingGrowth τ d (genusZeroNativeData b d) i) l (doublingSheets τ d (genusZeroNativeData b d) i) β ν w)

/-- **The family exists**, for one choice of constants and for every profile. -/
theorem genusZero_members_exist (b : ℕ) [NeZero b] {α : ℝ} (ha : 0 < α) (ha1 : α < 1) {χ : ℝ → ℝ} (hχ : profile χ) :
    ∃ P : GenusZeroParameters, P.Admissible ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ X : GenusZeroData b P.r d, GenusZeroMember χ α P X := by
  obtain ⟨hc,he,hs,hn,hm⟩ := hχ
  obtain ⟨r,K,hr,hK,H⟩ := genusZero_full_data b ha ha1
  obtain ⟨δ,C,hδ,hC,S⟩ := genusZero_scale b hK
  refine ⟨⟨r,K,δ,C⟩,⟨hr,hK,hδ,hC⟩,?_⟩
  filter_upwards [H,S] with d H S
  obtain ⟨a,B,v,hf,hk,E⟩ := H
  obtain ⟨hD,emb,hq,hatt,T⟩ := E χ hc he hs hn hm
  obtain ⟨s,R,s₁,s₂,s₃,apart⟩ := S a _ hD (fun j => hf.2 j) hf.1 emb hq hatt
  let X : GenusZeroData b r d := ⟨a,B,v,s,R⟩
  have eM : X.surface χ α = retainedSheets (genusZeroNativeData b d) (genusZeroWaist b d) d ∪ ⋃ j, range ((X.D χ α).patch a j) := by
    refine congrArg (retainedSheets (genusZeroNativeData b d) (genusZeroWaist b d) d ∪ ·) (Set.ext fun Y => ?_)
    simp only [GenusZeroData.Q,mem_iUnion,Sum.exists]
    exact ⟨fun h => h.elim (fun ⟨k,_⟩ => Fin.elim0 k) id,.inr⟩
  refine ⟨X,⟨hf,hk,hD,emb,hq,hatt,s₁,s₂,apart⟩,s₃,?_⟩
  unfold genusZeroTopology
  rw [eM]
  exact T

variable {χ : ℝ → ℝ} {α : ℝ} {P : GenusZeroParameters}

/-- Embedding, tube and prop:initialerror for every member of the family. -/
theorem genusZero_member_geometry (b : ℕ) [NeZero b] (hP : P.Admissible) (hχ : profile χ) (ha : 0 < α) (ha1 : α < 1)
    {δ' : ℝ} (hδ' : δ' < 1) :
    ∃ c c₀ κ C : ℝ, 0 < c ∧ 0 < c₀ ∧ 0 < κ ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ X : GenusZeroData b P.r d, GenusZeroMember χ α P X → genusZeroGeometry X χ α δ' c c₀ κ C := by
  obtain ⟨hr,hK,⟨hδ,hδ1⟩,hC₀⟩ := hP
  obtain ⟨hc,he,hs,hn,hm⟩ := hχ
  obtain ⟨C,hC,charts⟩ := genusZero_doubling_charts b (C₀ := P.C₀) hc he hs hn hm hr hK hδ hδ1 ha ha1
  obtain ⟨K₁,_,slope⟩ := genusZero_slope b hc he hs hn hm hr hK hδ hδ1 ha ha1
  obtain ⟨c₀,hc₀,aux⟩ := genusZero_auxiliary b (C₀ := P.C₀) hc he hs hn hm hr hK hδ hδ1 ha ha1
  obtain ⟨K₂,hK₂,tube⟩ := genusZero_doubling_tube b hc he hs hn hm hr hK hδ ha ha1
  obtain ⟨κ,C₂,hκ,hC₂,err⟩ := genusZero_doubling_error b hc he hs hn hm (C₀ := P.C₀) hr hK hδ hδ1 ha ha1 hδ'
  obtain ⟨c,hc',main⟩ := embedded_tube (K₁ := K₁) hC hK₂ hc₀ (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨c,c₀,κ,C₂,hc',hc₀,hκ,hC₂,?_⟩
  filter_upwards [charts,slope,aux,tube,err,genusZero_free_boundary b hc he hs hn hm hr hK hδ ha ha1,
    genusZero_curvature_exists b hc he hs hn hm hr hK hδ ha ha1,waist_eventually_small (genusZeroGamma_pos b) one_pos]
    with d charts slope aux tube err free cur sm X M
  obtain ⟨⟨hf,hk,hD,emb,hq,hatt,s₁,s₂,apart⟩,s₃,-,cl,-,-,-,-,-,-,-,ori⟩ := M
  have low := charts X.a X.B X.v hf hk hD emb hq hatt X.s X.R s₁ s₂ s₃ apart
  have sl := slope X.a X.B X.v hf hk hD emb hq hatt apart X.s X.R s₂
  have fr := free X.a X.B X.v hf hk hD emb hq hatt apart
  have au : auxiliaryGraphs (X.surface χ α) (genusZeroWaist b d) c₀ := aux X.a X.B X.v hf hk hD emb hq hatt X.s X.R s₁ s₂ s₃ apart
  have ht : 0 < genusZeroWaist b d := genusZeroWaist_pos b d
  have lo (Y) (hY : Y ∈ X.surface χ α) : 1/4*genusZeroWaist b d ≤ X.R Y := by linarith [low.2 Y hY]
  refine ⟨fr,lo,au,?_,(cur X.a X.B X.v hf hk hD emb hq hatt apart).2,
    err X.a X.B X.v hf hk hD emb hq hatt X.s X.R s₁ s₂ s₃ apart⟩
  exact main ht ((Real.sqrt_le_iff.mp (sm _ le_rfl)).2.trans_eq (one_pow 2)) cl sl.1 low.1 lo sl.2 fr
    (ori.imp fun _ h => h.1) (tube X.a X.B X.v hf hk hD emb hq hatt apart) au


/-- lem:ends for every member of the family. -/
theorem genusZero_member_ends (b : ℕ) [NeZero b] (hP : P.Admissible) (hχ : profile χ) (ha : 0 < α) (ha1 : α < 1)
    {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1) (hδ' : 0 < δ') (hδ1' : δ' < 1) (C₀ : ℝ) (N : ℕ) (hC₀ : 0 < C₀) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ X : GenusZeroData b P.r d, GenusZeroMember χ α P X → genusZeroEnds X χ α α' δ' C₀ N := by
  obtain ⟨hr,hK,⟨hδ,hδ1⟩,-⟩ := hP
  obtain ⟨hc,he,hs,hn,hm⟩ := hχ
  filter_upwards [genusZero_ends_graph b χ α P.r P.K P.δ hα hα1 hδ' hδ1' N hC₀,
    genusZero_ends_regular b χ α P.r P.K P.δ hα hα1 hδ' hδ1' N hC₀,
    genusZero_total_curvature b hc he hs hn hm hr hK hδ hδ1 ha ha1 hα hα1 hδ' hδ1' N hC₀]
    with d gr re cu X M
  have hcase := M.1
  refine ⟨(gr X.a X.B X.v X.s X.R hcase).1,
    fun {ν} hν {η W β} hW fl hβ hη {w} hw dw => ⟨fun i => ?_,?_,fun src i => ?_⟩⟩
  · obtain ⟨w₀,B',T,e⟩ := dw i
    exact (gr X.a X.B X.v X.s X.R hcase).2 hν hW fl hη hw i e
  · exact cu X.a X.B X.v X.s X.R hcase hν hW fl hβ hη hw dw
  · obtain ⟨w₀,B',T,e⟩ := dw i
    exact re X.a X.B X.v X.s X.R hcase hν hW fl hη hw src i e


end SteklovLean.Realization.Assembly
