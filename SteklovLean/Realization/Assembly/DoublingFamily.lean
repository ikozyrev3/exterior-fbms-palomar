module

public import SteklovLean.Realization.Embedding.DoublingFamilyTube
public import SteklovLean.Realization.Embedding.EmbeddedTube
public import SteklovLean.Realization.Finite.ArticleDoublingExactRank
public import SteklovLean.Realization.Finite.ArticleMatchedScale
public import SteklovLean.Realization.Finite.DoublingInitialError
public import SteklovLean.Realization.Flux.CurvatureCases

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The common family of doublings with `γ ≥ 1`: construction, embedding and flux

`DoublingParameters` lists the constants of the construction and `DoublingData` the data of one surface. `DoublingMember` says that the
data are a doubling of the family for `d` and the forces `F`. `doubling_members_exist` constructs a member for every small `d` and
every `|F| ≤ d²`. All other theorems hold for every member, with constants chosen before `d`. -/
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

/-- The conditions on a force profile. -/
def profile (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ x, χ (-x) = χ x) ∧ tsupport χ ⊆ Ioo (-1) 1 ∧ (∀ x, 0 ≤ χ x) ∧ 0 < forceMass χ

/-- The constants of the construction. This is data only; see `DoublingParameters.Admissible`. -/
structure DoublingParameters where
  /-- size of the collar charts -/
  r : ℝ
  /-- constants of the full and of the half bridges -/
  K : ℝ
  L : ℝ
  /-- constants of the scale function -/
  δ : ℝ
  C₀ : ℝ

/-- The conditions on the constants. -/
def DoublingParameters.Admissible (P : DoublingParameters) : Prop :=
  0 < P.r ∧ 0 < P.K ∧ 0 < P.L ∧ (0 < P.δ ∧ 2*P.δ ≤ 1/8192) ∧ 0 < P.C₀

/-- The data of one doubling: the solution `z` of the finite problem, the graphs and collars of its sheets, the middle graphs and gaps
of its bridges, and the scale functions. Only data; see `DoublingMember`. -/
structure DoublingData (γ b : ℕ) [NeZero γ] [NeZero b] (r d : ℝ) where
  z : AdmissibleCriticalDoublingCoordinates γ b d
  h : fullGraphs (referenceData γ b d z) (referenceWaist γ b d) d
  a : collarAtlas (referenceData γ b d z) (referenceWaist γ b d) d r
  B : ZMod γ → ℝ × ℝ → ℝ
  gap : ZMod γ → ℝ × ℝ → ℝ
  V : ZMod b → ℝ → ℝ → ℝ
  v : ZMod b → ℂ → ℝ
  hu : 0 < realizationCriticalParameter d
  hu1 : realizationCriticalParameter d < 1
  s : ZMod γ ⊕ ZMod b → E3 → ℝ
  R : E3 → ℝ

variable {γ b : ℕ} [NeZero γ] [NeZero b] {r d : ℝ}

namespace DoublingData
/-- The finite data of the doubling. -/
abbrev A (X : DoublingData γ b r d) : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b) := referenceData γ b d X.z
/-- The full bridges. -/
def G (X : DoublingData γ b r d) (χ : ℝ → ℝ) := fun i => X.h.cylinder X.hu X.hu1 i (X.B i) (X.gap i) χ
/-- The half bridges. -/
def D (X : DoublingData γ b r d) (χ : ℝ → ℝ) (α : ℝ) : HalfInputs (ZMod b) := forcedHalfInputs X.A (referenceWaist γ b d) d α X.V X.v χ
/-- All bridges. -/
def Q (X : DoublingData γ b r d) (χ : ℝ → ℝ) (α : ℝ) : ZMod γ ⊕ ZMod b → Set E3 :=
  fun e => range (mixedBridge (X.G χ) ((X.D χ α).patch X.a) e)
/-- The surface: the retained sheets and all bridges. -/
def surface (X : DoublingData γ b r d) (χ : ℝ → ℝ) (α : ℝ) : Set E3 := doublingSurface X.A (referenceWaist γ b d) d (X.Q χ α)
end DoublingData

/-- The topology of the pregluing: closed, path connected, two ends, `b` boundary circles on the sphere, a topological surface with
these rims whose capped surface has first rational rank `2γ`, and a normal which alternates on the two sheets. -/
def doublingTopology (X : DoublingData γ b r d) (χ : ℝ → ℝ) (α : ℝ) : Prop :=
  let M := X.surface χ α
  let T := M ∩ {X | ‖X‖ = 1}
  IsClosed M ∧ IsPathConnected M ∧ Nat.card (CompactComplementEnds.SourceEnd ↥M) = 2 ∧ mixedExterior X.A (referenceWaist γ b d) d (X.G χ) ((X.D χ α).patch X.a) ∧
  Nat.card (ConnectedComponents ↥T) = b ∧ Nonempty ((Fin b × Circle) ≃ₜ ↥T) ∧ surfaceWithRim M b ∧ sheetCaps M (Fin 2) b ∧
  markedCapRank {x : ↥M | ‖x.val‖ = 1} (2*γ) ∧ sheetOriented X.A (referenceWaist γ b d) d M

/-- **A doubling of the family** with constants `P`, for `d` and the prescribed forces `F`. -/
def DoublingMember (χ : ℝ → ℝ) (α : ℝ) (P : DoublingParameters) (F : IndependentDoublingForces γ b)
    (X : DoublingData γ b P.r d) : Prop :=
  criticalDoublingResidualMap d X.z = (0,0,F) ∧
  doublingCase γ b χ α P.r P.K P.L P.δ d F X.z X.h X.a X.B X.gap X.V X.v X.hu X.hu1 X.s X.R ∧
  doublingScaleEnds X.A (referenceWaist γ b d) P.δ P.C₀ X.R ∧ doublingTopology X χ α

/-- Embedding, tube and initial error of one doubling. -/
def doublingGeometry (X : DoublingData γ b r d) (χ : ℝ → ℝ) (α δ' c c₀ κ C : ℝ) : Prop :=
  let τ := referenceWaist γ b d
  let M := X.surface χ α
  freeBoundary M ∧ (∀ Y ∈ M, 1/4*τ ≤ X.R Y) ∧ auxiliaryGraphs M τ c₀ ∧ embeddedTube M τ c ∧
  (∀ ν : E3 → E3, ∃ H : E3 → ℝ, ∀ Y ∈ M, curvatureAt M (ν Y) Y (H Y)) ∧
  ∀ (ν : E3 → E3) (H : E3 → ℝ), unitNormalOn M ν → (∀ Y ∈ M, curvatureAt M (ν Y) Y (H Y)) →
    doublingNormLE X.A τ d (X.Q χ α) X.R α κ δ' (C*(τ^2*|Real.log τ|^23)) (fun Y => Ω Y*X.R Y^2*H Y)


/-- **lem:ends** at one doubling. -/
def doublingEnds (X : DoublingData γ b r d) (χ : ℝ → ℝ) (α α' δ' C₀ : ℝ) (N : ℕ) : Prop :=
  let l := realizationCriticalParameter d
  let τ := referenceWaist γ b d
  let M := X.surface χ α
  let Λ := d⁻¹+|Real.log τ|
  ((∀ i, 0 < doublingGrowth τ d X.A i) ∧ StrictMono (doublingGrowth τ d X.A)) ∧
  ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
    auxiliaryFlow η W β → ContDiffOn ℝ ∞ β (W ×ˢ ball (0 : ℝ) η) → C₀*Λ^N*τ^2 < η →
  ∀ {w : E3 → ℝ}, heightOn M X.R (C₀*Λ^N*τ^2) w →
    (∀ i : Fin 2, ∃ w₀ B' T, endHeight α' δ' B' T w₀
      (fun x => w (outerSheet l (doublingSheets τ d X.A i) (cylinderPoint (Real.artanh l) x)))) →
    (∀ i, graphicalEnd α' δ' (doublingGrowth τ d X.A i) l (doublingSheets τ d X.A i) β ν w) ∧
    finiteCurvature M (graphOver β ν w) ∧
    (sourceEq M β ν X.R w (fun _ => 0) → ∀ i, regularEnd α' δ' (doublingGrowth τ d X.A i) l (doublingSheets τ d X.A i) β ν w)

/-- **The family exists**, for one choice of constants and for every profile. -/
theorem doubling_members_exist (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ} (ha : 0 < α) (ha1 : α < 1) {χ : ℝ → ℝ} (hχ : profile χ) :
    ∃ P : DoublingParameters, P.Admissible ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ X : DoublingData γ b P.r d, DoublingMember χ α P F X := by
  obtain ⟨hc,he,hs,hn,hm⟩ := hχ
  obtain ⟨r,K,L,hr,hK,hL,H⟩ := matched_doubling_exact_rank γ b ha ha1
  obtain ⟨δ,C,hδ,hC,S⟩ := matched_scale γ b (α := α) hK hL
  refine ⟨⟨r,K,L,δ,C⟩,⟨hr,hK,hL,hδ,hC⟩,?_⟩
  filter_upwards [H,S] with d H S F hF
  obtain ⟨z,hz,res,hd,hd1,_,emb,h,a,B,gap,V,v,ho,hB,hV,E⟩ := H F hF
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨hD,hg,hq,hatt,cl,con,en,ext,cc,circ,rim,caps,-,rank,ori⟩ := E hu.1 hu.2 χ hc he hs hn hm
  obtain ⟨s,R,s₁,s₂,s₃,s₄,apart⟩ := S F hF z hz emb h a B gap V v ho hB hV hu.1 hu.2 χ hc he hs hn hm hD hg hq hatt
  exact ⟨⟨z,h,a,B,gap,V,v,hu.1,hu.2,s,R⟩,res,⟨hz,ho,hB,hV,hD,hg,hq,hatt,s₁,s₂,s₃,apart⟩,s₄,cl,con,en,ext,cc,circ,rim,caps,rank,ori⟩

variable {χ : ℝ → ℝ} {α : ℝ} {P : DoublingParameters}

/-- Embedding, tube and prop:initialerror for every member of the family. -/
theorem doubling_member_geometry (γ b : ℕ) [NeZero γ] [NeZero b] (hP : P.Admissible) (hχ : profile χ) (ha : 0 < α) (ha1 : α < 1)
    {δ' : ℝ} (hδ' : δ' < 1) :
    ∃ c c₀ κ C : ℝ, 0 < c ∧ 0 < c₀ ∧ 0 < κ ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ X : DoublingData γ b P.r d, DoublingMember χ α P F X → doublingGeometry X χ α δ' c c₀ κ C := by
  obtain ⟨hr,hK,hL,⟨hδ,hδ1⟩,hC₀⟩ := hP
  obtain ⟨hc,he,hs,hn,hm⟩ := hχ
  obtain ⟨C,hC,charts⟩ := matched_doubling_charts γ b (C₀ := P.C₀) hc he hs hn hm hr hK hL hδ hδ1 ha ha1
  obtain ⟨K₁,_,slope⟩ := matched_slope γ b hc he hs hn hm hr hK hL hδ hδ1 ha ha1
  obtain ⟨c₀,hc₀,aux⟩ := matched_auxiliary γ b (C₀ := P.C₀) hc he hs hn hm hr hK hL hδ hδ1 ha ha1
  obtain ⟨K₂,hK₂,tube⟩ := matched_doubling_tube γ b hc he hs hn hm hr hK hL hδ ha ha1
  obtain ⟨κ,C₂,hκ,hC₂,err⟩ := matched_doubling_error γ b hc he hs hn hm (C₀ := P.C₀) hr hK hL hδ hδ1 ha ha1 hδ'
  obtain ⟨c,hc',main⟩ := embedded_tube (K₁ := K₁) hC hK₂ hc₀ (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  refine ⟨c,c₀,κ,C₂,hc',hc₀,hκ,hC₂,?_⟩
  filter_upwards [charts,slope,aux,tube,err,matched_free_boundary γ b hc he hs hn hm hr hK hL hδ ha ha1,
    matched_curvature_exists γ b hc he hs hn hm hr hK hL hδ ha ha1,
    waist_eventually_small (half_pos (doublingSourceGamma_pos γ b)) one_pos,win]
    with d charts slope aux tube err free cur sm win F hF X M
  obtain ⟨-,⟨hz,ho,hB,hV,hD,hg,hq,hatt,s₁,s₂,s₃,apart⟩,s₄,cl,-,-,-,-,-,-,-,-,ori⟩ := M
  have low := charts F hF X.z hz X.h X.a X.B X.gap X.V X.v ho hB hV X.hu X.hu1 hD hg hq hatt X.s X.R s₁ s₂ s₃ s₄ apart
  have sl := slope F hF X.z hz X.h X.a X.B X.gap X.V X.v ho hB hV X.hu X.hu1 hD hg hq hatt apart X.s X.R s₃
  have fr := free F hF X.z hz X.h X.a X.B X.gap X.V X.v ho hB hV X.hu X.hu1 hD hg hq hatt apart
  have au : auxiliaryGraphs (X.surface χ α) (referenceWaist γ b d) c₀ := aux F hF X.z hz X.h X.a X.B X.gap X.V X.v ho hB hV X.hu X.hu1 hD hg hq hatt X.s X.R s₁ s₂ s₃ s₄ apart
  have ht : 0 < referenceWaist γ b d := finiteDoublingWaistScale_pos _ _
  have lo (Y) (hY : Y ∈ X.surface χ α) : 1/4*referenceWaist γ b d ≤ X.R Y := by linarith [low.2 Y hY]
  refine ⟨fr,lo,au,?_,(cur F hF X.z hz X.h X.a X.B X.gap X.V X.v ho hB hV X.hu X.hu1 hD hg hq hatt apart).2,
    err F hF X.z hz X.h X.a X.B X.gap X.V X.v ho hB hV X.hu X.hu1 hD hg hq hatt X.s X.R s₁ s₂ s₃ s₄ apart⟩
  exact main ht ((Real.sqrt_le_iff.mp (sm _ (win F hF X.z hz).1)).2.trans_eq (one_pow 2)) cl sl.1 low.1 lo sl.2 fr
    (ori.imp fun _ h => h.1) (tube F hF X.z hz X.h X.a X.B X.gap X.V X.v ho hB hV X.hu X.hu1 hD hg hq hatt apart) au


/-- lem:ends for every member of the family. -/
theorem doubling_member_ends (γ b : ℕ) [NeZero γ] [NeZero b] (hP : P.Admissible) (hχ : profile χ) (ha : 0 < α) (ha1 : α < 1)
    {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1) (hδ' : 0 < δ') (hδ1' : δ' < 1) (C₀ : ℝ) (N : ℕ) (hC₀ : 0 < C₀) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ X : DoublingData γ b P.r d, DoublingMember χ α P F X → doublingEnds X χ α α' δ' C₀ N := by
  obtain ⟨hr,hK,hL,⟨hδ,hδ1⟩,-⟩ := hP
  obtain ⟨hc,he,hs,hn,hm⟩ := hχ
  filter_upwards [doubling_ends_graph γ b χ α P.r P.K P.L P.δ hα hα1 hδ' hδ1' N hC₀,
    doubling_ends_regular γ b χ α P.r P.K P.L P.δ hα hα1 hδ' hδ1' N hC₀,
    doubling_total_curvature γ b hc he hs hn hm hr hK hL hδ hδ1 ha ha1 hα hα1 hδ' hδ1' N hC₀]
    with d gr re cu F hF X M
  have hcase := M.2.1
  refine ⟨(gr F hF X.z X.h X.a X.B X.gap X.V X.v X.hu X.hu1 X.s X.R hcase).1,
    fun {ν} hν {η W β} hW fl hβ hη {w} hw dw => ⟨fun i => ?_,?_,fun src i => ?_⟩⟩
  · obtain ⟨w₀,B',T,e⟩ := dw i
    exact (gr F hF X.z X.h X.a X.B X.gap X.V X.v X.hu X.hu1 X.s X.R hcase).2 hν hW fl hη hw i e
  · exact cu F hF X.z X.h X.a X.B X.gap X.V X.v X.hu X.hu1 X.s X.R hcase hν hW fl hβ hη hw dw
  · obtain ⟨w₀,B',T,e⟩ := dw i
    exact re F hF X.z X.h X.a X.B X.gap X.V X.v X.hu X.hu1 X.s X.R hcase hν hW fl hη hw src i e


end SteklovLean.Realization.Assembly
