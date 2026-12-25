module

public import SteklovLean.Realization.Assembly.DirectMarked
public import SteklovLean.Realization.Assembly.EllipticRegularity
public import SteklovLean.Realization.Assembly.FiniteMass
public import SteklovLean.Realization.Assembly.HausdorffArea
public import SteklovLean.Realization.Assembly.MainConditional
public import SteklovLean.Realization.Assembly.PatchExists
public import SteklovLean.Realization.Assembly.SheetTails

@[expose] public section

/-! # The witnesses with the explicit compactification

The same surfaces as in `MainConditional`. Their compactification is `direct_marked`, which is constructed from the explicit graphs of the ends, and
not from the classification of the ends of a surface with finite total curvature. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false
open Set Topology Filter Metric Function
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Embedding SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient


/-- A minimal set with patches, `b` boundary circles, genus `γ` and finite total curvature; the compactification is not mentioned. -/
def directSurface (S : Set E3) (b γ : ℕ) : Prop :=
  MinimalSet S ∧ surfaceWithRim S b ∧ markedCapRank {x : ↥S | ‖x.val‖ = 1} (2*γ) ∧ ∃ P : (X : ↥S) → SmoothPatch S X,
    letI := surfaceCharts P; haveI := surface_isManifold P
    ∃ A : ArticleExteriorMinimalSurface (articleImmersion P), A.HasFiniteTotalCurvature

/-- **The surface over a member of the family**, without its compactification. -/
theorem graph_surface_direct {M : Set E3} {τ c : ℝ} (ht : 0 < τ) (hc : 0 < c) (tube : embeddedTube M τ c) (con : IsPathConnected M) {b γ : ℕ}
    (hb : 0 < b) (rim : surfaceWithRim M b)
    (gen : markedCapRank {x : ↥M | ‖x.val‖ = 1} (2*γ)) {ν : E3 → E3} (hν : unitNormalOn M ν)
    {R : E3 → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁) (low : ∀ X ∈ M, c₁*τ ≤ R X) (sm : ∀ X ∈ M, smoothAt M X) {μ : ℝ} {w : E3 → ℝ} (hw : heightOn M R μ w)
    (hμ : μ ≤ c*τ) (hμ₁ : μ ≤ c*(c₁*τ)) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hV : normalPhases M V)
    (hη : μ < η/2) (src : sourceEq M β ν R w fun _ => 0) (fin : finiteCurvature M (graphOver β ν w)) :
    exteriorEmbedding M w (graphOver β ν w) ∧ directSurface (graphOver β ν w '' M) b γ := by
  obtain ⟨e,fb⟩ := height_graph ht hc tube hν hc₁ low sm hw hμ hμ₁ fl hV hη
  have reg := elliptic_regularity _ (graph_minimalC2 rim con hν e fb (fun X hX => (mul_pos hc₁ ht).trans_le (low X hX)) hw sm src)
  have mn := graph_minimalSet rim hb con hν e fb (fun _ _ => rfl) (fun X hX => (mul_pos hc₁ ht).trans_le (low X hX)) hw sm src fun Y hY => by
    obtain ⟨Φ,D,y,h,k⟩ := reg Y hY
    exact ⟨Φ,D,y,h.1,k⟩
  obtain ⟨-,-,-,r,g⟩ := graph_topology e con
  have ex (X : ↥(graphOver β ν w '' M)) : Nonempty (SmoothPatch (graphOver β ν w '' M) X) := by
    obtain ⟨Φ,D,y,h,k⟩ := reg X X.2
    rw [← k]
    exact exists_patch (r b rim) mn.closed mn.exterior fb h
  have lip := graph_lipschitz e sm hw
  let P := fun X => (ex X).some
  obtain ⟨A⟩ := article_surface P mn
  exact ⟨e,mn,r b rim,g (2*γ) gen,P,A,article_finiteCurvature P mn (mapsTo_image _ M) Subset.rfl lip fin A⟩

/-- **The witness of a surface with explicit ends.** -/
theorem direct_witness {S : Set E3} {ℓ b γ : ℕ} (t : directSurface S b γ) {F : Fin ℓ → ℂ → ℝ} {μ ζ : Fin ℓ → ℝ} {A R₀ : ℝ}
    (g : graphTails S F μ ζ A R₀) (inj : Injective μ) (ne : ∀ i, μ i ≠ 0) :
    Nonempty (RealizationChallenge.MainSurfaceWitness ℓ b γ) := by
  obtain ⟨mn,rim,gen₀,P,A,fin⟩ := t
  letI := surfaceCharts P
  haveI := surface_isManifold P
  haveI : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp mn.connected
  obtain ⟨N,top,cpt,con,haus,cs,man,D,C,⟨conf⟩,gen,e,lim⟩ := direct_marked P mn.closed A g inj rim gen₀
  obtain ⟨E,σ,h₁,h₂,h₃,h₄,h₅⟩ := model_ends P g mn.closed inj ne (q := D.puncture) (c := fun p => (C.sourceHomeomorph p).val) lim
  exact ⟨{
    M := ↥S
    immersion := surfaceImmersion P
    exteriorData := surface_exterior P mn.closed mn.exterior
    freeBoundary := fun p => surface_freeBoundary P mn.exterior mn.freeBoundary p
    minimal := surface_minimal P fun X hX _ => mn.minimal X hX
    continuousUnitNormal := surface_normal P mn.normal
    finiteCurvature := surface_finiteCurvature P mn.closed mn.exterior A fin
    compactCarrier := N
    compactificationData := D
    compactification := C
    conformalCompactification := conf
    genus := gen
    ends := E
    catenoidalEnds := h₁
    parallelEnds := h₂
    endPuncture := σ
    endsDisjoint := h₃
    endsExhaustOutsideCompact := h₄
    endsConvergeToMarkedPunctures := h₅ }⟩

theorem stacking_witness_direct {gamma B m : ℕ} (hm : 1 ≤ m) (h : stackingHeights gamma B m) :
    Nonempty (RealizationChallenge.MainSurfaceWitness (m+2) (B+1) gamma) := by
  obtain ⟨v,α,P,α',δ',C₀,N,⟨ha,ha1⟩,hP,⟨hα,hα1⟩,⟨hδ,hδ1⟩,hC₀,ex⟩ := h
  obtain ⟨c,c₀,c₁,κ,C₂,hc,-,hc₁,-,-,geo⟩ := stacking_member_geometry (gamma := gamma) (B := B) (m := m) (v := v) hP ha ha1
    (δ' := 1/2) (by norm_num)
  obtain ⟨⟨hq,hq1⟩,-,-,-,hr₀,hA,-,hC,hd,⟨h₁,h₂,h₃,h₄,h₅⟩,-⟩ := id hP
  obtain ⟨τ,⟨f,y,E,O,sc,R,mem,ν,β,w,H⟩,geo,ends,smooth,cover,sm,ht⟩ := (ex.and (geo.and ((stacking_member_ends (gamma := gamma) (B := B)
    (m := m) (v := v) hP ha ha1 hα hα1 hδ hδ1 C₀ N hC₀).and ((stacking_smooth_all gamma B m v h₁ h₂ h₃ h₄ h₅ P.W P.A₁ P.δ P.K hq hq1.le hC hd
    hA hr₀ ha ha1).and ((stacking_cover gamma B m (v := v) (α := α) hP).and ((stack_small (show 0 < c*min 1 c₁/C₀ by positivity) N).and
    self_mem_nhdsWithin)))))).exists
  have cov := cover f y E O sc R mem
  obtain ⟨-,low,-,tube,-⟩ := geo f y E O sc R mem
  obtain ⟨⟨pos,mono⟩,En⟩ := ends f y E O sc R mem
  have smX := smooth y E O sc R mem.2.2.1
  obtain ⟨-,-,⟨-,-,-,⟨-,pc,-,-,-,-,-,-,-,-,-,-,-,-,top⟩,-⟩,-⟩ := mem
  obtain ⟨-,-,rim,-,gen⟩ := top hm
  have t0 : 0 < τ := ht
  have hμ := height_le N hC₀ t0 sm.2
  have m₁ := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) c₁) (mul_pos hc t0).le
  have m₂ := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) c₁) (mul_pos hc t0).le
  obtain ⟨η,V,fl,hβ,hV,hη⟩ := H.flow
  have η0 : 0 < η := fl.1
  obtain ⟨gE,fin,re⟩ := En H.normal hV fl hβ (by linarith) H.height fun k hk => H.ends ⟨k,hk⟩
  obtain ⟨e,t⟩ := graph_surface_direct t0 hc tube pc (Nat.succ_pos B) rim gen H.normal hc₁ low smX
    H.height (hμ.trans (by linarith)) (hμ.trans (by linarith)) fl hV hη H.minimal fin
  obtain ⟨F,ζ,A,R₀,g⟩ := tails_of_numbered cov (continuousOn_iff_continuous_domRestrict.mpr e.1.continuous) gE (re H.minimal)
  have mem' (i : Fin (m+2)) : (i : ℕ)+1 ∈ Finset.Icc 1 (m+2) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  refine direct_witness t g (fun i j e => ?_) fun i => (pos _ (mem' i)).ne'
  exact Fin.ext (Nat.succ_injective (mono.injOn (mem' i) (mem' j) e))

theorem doubling_witness_direct {γ b : ℕ} [NeZero γ] [NeZero b] (h : doublingHeights γ b) :
    Nonempty (RealizationChallenge.MainSurfaceWitness 2 b γ) := by
  obtain ⟨χ,α,P,α',δ',C₀,N,hχ,⟨ha,ha1⟩,hP,⟨hα,hα1⟩,⟨hδ,hδ1⟩,hC₀,ex⟩ := h
  obtain ⟨c,c₀,κ,C,hc,-,-,-,geo⟩ := doubling_member_geometry γ b hP hχ ha ha1 (δ' := 1/2) (by norm_num)
  obtain ⟨hr,hK,hL,⟨hδ₀,-⟩,-⟩ := id hP
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := id hχ
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨d,⟨F,hF,X,m,ν,β,w,H⟩,geo,ends,smooth,win,cover,sm⟩ := (ex.and (geo.and ((doubling_member_ends γ b hP hχ ha ha1 hα hα1 hδ hδ1 C₀ N
    hC₀).and ((doubling_smooth_all γ b h₁ h₂ h₃ h₄ h₅ hr hK hL hδ₀ ha ha1).and (win.and ((doubling_cover γ b (χ := χ) (α := α) (P := P)).and
    (doubling_small gp (show 0 < c*(1/4)/C₀ by positivity) N))))))).exists
  have cov := cover F hF X m
  obtain ⟨-,low,-,tube,-⟩ := geo F hF X m
  obtain ⟨⟨pos,mono⟩,E⟩ := ends F hF X m
  have smX := smooth F hF X.z X.h X.a X.B X.gap X.V X.v X.hu X.hu1 X.s X.R m.2.1
  obtain ⟨-,hcase,-,-,pc,-,-,-,-,rim,-,gen,-⟩ := m
  have t0 : 0 < referenceWaist γ b d := finiteDoublingWaistScale_pos _ d
  obtain ⟨hv,-⟩ := win F hF X.z hcase.1
  have hμ := height_le N hC₀ t0 (sm _ hv).2
  obtain ⟨η,V,fl,hβ,hV,hη⟩ := H.flow
  have η0 : 0 < η := fl.1
  obtain ⟨gE,fin,re⟩ := E H.normal hV fl hβ (by linarith) H.height H.ends
  obtain ⟨e,t⟩ := graph_surface_direct t0 hc tube pc (Nat.pos_of_ne_zero (NeZero.ne b)) rim gen H.normal (by norm_num : (0:ℝ) < 1/4) low smX
    H.height (hμ.trans (by nlinarith [mul_pos hc t0])) (hμ.trans (by linarith)) fl hV hη H.minimal fin
  obtain ⟨F,ζ,A,R₀,g⟩ := tails_of_sheets cov (continuousOn_iff_continuous_domRestrict.mpr e.1.continuous) gE (re H.minimal)
  exact direct_witness t g mono.injective fun i => (pos i).ne'

theorem genusZero_witness_direct {b : ℕ} [NeZero b] (h : genusZeroHeights b) :
    Nonempty (RealizationChallenge.MainSurfaceWitness 2 b 0) := by
  obtain ⟨χ,α,P,α',δ',C₀,N,hχ,⟨ha,ha1⟩,hP,⟨hα,hα1⟩,⟨hδ,hδ1⟩,hC₀,ex⟩ := h
  obtain ⟨c,c₀,κ,C,hc,-,-,-,geo⟩ := genusZero_member_geometry b hP hχ ha ha1 (δ' := 1/2) (by norm_num)
  obtain ⟨hr,hK,⟨hδ₀,-⟩,-⟩ := id hP
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := id hχ
  have gp := genusZeroGamma_pos b
  obtain ⟨d,⟨X,m,ν,β,w,H⟩,geo,ends,smooth,cover,sm⟩ := (ex.and (geo.and ((genusZero_member_ends b hP hχ ha ha1 hα hα1 hδ hδ1 C₀ N hC₀).and
    ((genusZero_smooth_all b h₁ h₂ h₃ h₄ h₅ hr hK hδ₀ ha ha1).and ((genusZero_cover b (χ := χ) (α := α) (P := P)).and
    (doubling_small gp (show 0 < c*(1/4)/C₀ by positivity) N)))))).exists
  have cov := cover X m
  obtain ⟨-,low,-,tube,-⟩ := geo X m
  obtain ⟨⟨pos,mono⟩,E⟩ := ends X m
  have smX := smooth X.a X.B X.v X.s X.R m.1
  obtain ⟨hcase,-,-,-,pc,-,-,-,rim,-,gen,-⟩ := m
  have t0 : 0 < genusZeroWaist b d := finiteDoublingWaistScale_pos _ d
  have hμ := height_le N hC₀ t0 (sm _ le_rfl).2
  obtain ⟨η,V,fl,hβ,hV,hη⟩ := H.flow
  have η0 : 0 < η := fl.1
  obtain ⟨gE,fin,re⟩ := E H.normal hV fl hβ (by linarith) H.height H.ends
  obtain ⟨e,t⟩ := graph_surface_direct (γ := 0) t0 hc tube pc (Nat.pos_of_ne_zero (NeZero.ne b)) rim gen H.normal (by norm_num : (0:ℝ) < 1/4) low
    smX H.height (hμ.trans (by nlinarith [mul_pos hc t0])) (hμ.trans (by linarith)) fl hV hη H.minimal fin
  obtain ⟨F,ζ,A,R₀,g⟩ := tails_of_sheets cov (continuousOn_iff_continuous_domRestrict.mpr e.1.continuous) gE (re H.minimal)
  exact direct_witness t g mono.injective fun i => (pos i).ne'

/-- **thm:main**, from the conclusion of thm:existence, with the explicit compactification. -/
theorem mainTheorem_direct [ms : MeasurableSpace RealizationChallenge.Space] [bs : BorelSpace RealizationChallenge.Space]
    (h : heightsExist) : RealizationChallenge.MainTheorem := by
  obtain rfl : ms = WithLp.measurableSpace 2 (Fin 3 → ℝ) :=
    bs.measurable_eq.trans space_borel
  intro ℓ b γ hℓ hb
  obtain ⟨h₁,h₂,h₃⟩ := h
  have : NeZero b := ⟨by omega⟩
  rcases Nat.lt_or_ge 2 ℓ with k | k
  · obtain ⟨m,rfl⟩ : ∃ m, ℓ = m+2 := ⟨ℓ-2,by omega⟩
    obtain ⟨B,rfl⟩ : ∃ B, b = B+1 := ⟨b-1,by omega⟩
    exact stacking_witness_direct (by omega) (h₁ γ B m (by omega))
  · obtain rfl : ℓ = 2 := le_antisymm k hℓ
    rcases Nat.eq_zero_or_pos γ with rfl | hγ
    · exact genusZero_witness_direct (h₃ b)
    · have : NeZero γ := ⟨hγ.ne'⟩
      exact doubling_witness_direct (h₂ γ b)


end SteklovLean.Realization.Assembly
