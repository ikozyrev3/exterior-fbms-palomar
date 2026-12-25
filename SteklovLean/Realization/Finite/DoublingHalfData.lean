module

public import SteklovLean.Realization.Finite.ArticleGenusZeroInputs
public import SteklovLean.Realization.Finite.StackInitialError

@[expose] public section

/-!
# The hypotheses at the half bridges of the constructed doublings

`window_half_local` locates the sheets near the boundary centres, `window_chartBridge_valid` gives the validity of the
half bridges in their charts, and `matched_half_rings`, `genusZero_half_rings` the bounds of the bridge and of the two matching
annuli, for the surfaces with and without full bridges.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale ForceBallField InitialError StackHalfBridge
variable {U V : Type} [Fintype U] [Fintype V]

/-- The sheets near a boundary centre lie in the domain of the wide atlas, on the side of the half plane. -/
theorem window_half_local {G : ℝ} (hg : 0 < G) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData c U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d+2) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) → separateShells A τ →
      wideAtlas A τ d r ∧ ∀ (i : Fin 2) (j : V), ∀ q ∈ baseAway A (Real.sqrt τ),
        centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q < 16*Real.sqrt τ →
        q ∈ collarPatch A τ r (A.boundaryAngle j) ∧
          0 ≤ (collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A i) q)).1 := by
  obtain ⟨r,hr,wide⟩ := window_wideAtlas (U := U) (V := V) hg
  obtain ⟨ε,hε,axis⟩ := collar_axis
  refine ⟨r,hr,?_⟩
  filter_upwards [wide,baseAway_separated (U := U) (V := V) hg,
    waist_eventually_small hg (show 0 < min (min ε r/800) (1/800) by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d wide away small hd hd1 u hu c τ A hh hw hb hsep
  change 0 < d at hd
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (finiteDoublingWaistScale_pos _ _)
  refine ⟨wide u hu A hh hw hb hsep,fun i j q hq hd' => ?_⟩
  obtain ⟨s₁,s₂⟩ := le_min_iff.mp (small u hu)
  rw [le_div_iff₀ (by norm_num)] at s₁
  obtain ⟨s₃,s₄⟩ := le_min_iff.mp s₁
  change Real.sqrt τ*800 ≤ _ at s₃ s₄
  change Real.sqrt τ ≤ _ at s₂
  let θ := A.boundaryAngle j
  have hl := collarLift_le_distance hn θ q
  have hx : ‖collarLift θ q‖ ≤ 384*Real.sqrt τ := by linarith
  have ht' := (norm_fst_le _).trans hx
  rw [Real.norm_eq_abs] at ht'
  change |(q.1 : ℝ)-Real.artanh c| ≤ _ at ht'
  have low : (q.1 : ℝ) ≤ Real.artanh c+1/2 := by linarith [abs_le.mp ht']
  have htime : (q.1 : ℝ) ≤ realizationCriticalHeight d+2 := by
    rw [realizationCriticalHeight]
    linarith [Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
  have hv : |doublingSheets τ d A i q| ≤ Real.sqrt τ := by
    have h := hw q htime (away u hu A hh q hq)
    unfold doublingSheets
    split <;> simpa only [abs_neg,one_mul] using h
  exact ⟨⟨⟨hq,low⟩,by change ‖collarLift θ q‖ < r; linarith⟩,
    (axis hd hd1.le θ q (doublingSheets τ d A i) (by linarith) (hv.trans_lt (by linarith))).1⟩

/-- The half bridges are valid in their charts. -/
theorem window_chartBridge_valid {G K : ℝ} (hg : 0 < G) (hK : 0 < K) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ (A : FiniteDoublingData (realizationCriticalParameter d) U V) {r : ℝ} (a : collarAtlas A τ d r)
        (D : HalfInputs V), D.valid a K → ∀ j : V,
      (∀ i, ContinuousOn (a.height i j) (halfAnnulus (Real.sqrt τ)) ∧
        ∀ y ∈ halfAnnulus (Real.sqrt τ), |a.height i j y| ≤ Real.sqrt τ) →
      (D.chartBridge a j).valid (Real.sqrt τ) := by
  filter_upwards [waist_eventually hg (eventually_halfBridge_valid hK)] with d V u hu τ A r a D hD j hh
  obtain ⟨hχ,he,hs,hn,hm,H⟩ := hD
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11⟩ := H j
  refine (V u hu D.χ hχ he hs hn hm _ _ D.α (D.B j) (D.v j) (a.outerData j) p1 p2 p3 p4 p5 p6 p7 p11 p9 p8
    (fun e => hh _) ?_).1
  intro y hy
  have h1 := p10 y hy
  simpa only [collarAtlas.outerData,show (-1:ℝ) < 0 by norm_num,ite_true,
    show ¬ (1:ℝ) < 0 by norm_num,ite_false] using h1

/-- The data of one half bridge in its chart: validity, smallness of the waist, the bound of the bridge error and the ring
data on both sides. -/
def halfRings (T : StackHalfBridge) (τ α S ε E : ℝ) : Prop :=
  T.valid (Real.sqrt τ) ∧ 4*(T.a*Real.cosh (S+1)) ≤ Real.sqrt τ ∧ 2*(T.a/ε) ≤ Real.sqrt τ ∧
  T.a*(Real.cosh 1+1) < T.a/ε ∧
  bridgeError true T.χ T.a T.k 0 T.c α τ S ε E (Function.uncurry T.B) ∧
  ∀ i, CollarRings T (Real.sqrt τ) (sheetSign i) (T.a/ε) α E

/-- **The half bridges in their charts**, for every configuration in a small window whose half gaps have the size
`C₁ τ |log τ|` on the wide annuli. The bound is `C τ² |log τ|²`. -/
theorem window_half_rings {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {G α L r : ℝ} (hg : 0 < G) (hL : 0 < L) (ha : 0 < α) (ha1 : α < 1) (hr : 0 < r) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ C₁ : ℝ, 0 < C₁ → ∃ S ε C ε₃ κ₃ : ℝ,
      0 < S ∧ (0 < ε ∧ ε ≤ 1/16) ∧ 0 < C ∧ 0 < ε₃ ∧ 0 < κ₃ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole k).1.1 : ℝ)) →
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d+2) →
      Real.sqrt τ ≤ ε₃ → smallWindow d τ κ₃ A → properCutPair τ d A → separateShells A τ →
      ∀ (a : collarAtlas A τ d r) (B : V → ℝ → ℝ → ℝ) (v : V → ℂ → ℝ),
        (∀ j, forcedHalfData A τ d α L j (B j) (v j)) → (∀ j, wideHalfGap A τ α r₀ C₁ j) →
        (forcedHalfInputs A τ d α B v χ).valid a L →
        ∀ j, halfRings ((forcedHalfInputs A τ d α B v χ).chartBridge a j) τ α S ε (C*(τ^2*|Real.log τ|^2)) := by
  obtain ⟨r₀,hr₀,outer⟩ := half_outer_core (U := U) (V := V) hc he hs hn hm hg hL ha ha1 hr
  refine ⟨r₀,hr₀,fun Cw hCw => ?_⟩
  obtain ⟨C₃,hC₃,outer⟩ := outer Cw hCw
  obtain ⟨e₂,r₂,K₂,he₂,hr₂,hK₂,half⟩ := doubling_half_data ha ha1
  let N := max 1 (max K₂ L)
  have N1 : 1 ≤ N := le_max_left _ _
  have n3 : K₂ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have n4 : L ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have N0 : 0 < N := by linarith
  obtain ⟨S,ε,C₁,hS,⟨hε,hε1⟩,hC₁,bh⟩ := forced_bridge_error hc he hs hn hm true ha ha1 N1 hr₂
  obtain ⟨C₂,hC₂,inner⟩ := doubling_half_inner hc he hs hn hm hL ha ha1
  obtain ⟨ε₃,κ₃,hε₃,hκ₃,graphs⟩ := window_collarGraphs (U := U) (V := V) (η := 1) hg one_pos
  let Q := L*(4*Real.cosh (S+1)+2/ε)
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨S,ε,C₁+C₂+C₃,ε₃,κ₃,hS,⟨hε,hε1⟩,by positivity,hε₃,hκ₃,?_⟩
  filter_upwards [outer,graphs,window_chartBridge_valid (U := U) (V := V) hg hL,waist_eventually hg bh,
    waist_eventually hg inner,waist_eventually_small hg (show 0 < min (1/Q) e₂ by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d outer graphs val bh inner small hd hd1 u hv τ A hp hh hsq sm cut hsep a B v hB hw hD j
  change 0 < d at hd
  let T := (forcedHalfInputs A τ d α B v χ).chartBridge a j
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨sm₁,sm₂⟩ := le_min_iff.mp (small u hv)
  change Real.sqrt τ ≤ _ at sm₁ sm₂
  obtain ⟨_,H⟩ := graphs _ hv A hh hsq sm cut r a
  have V : T.valid (Real.sqrt τ) := val _ hv A a _ hD j fun i =>
    ⟨(H i j).2.1,fun y hy => ((H i j).2.2 y hy).1.trans_eq (one_mul _)⟩
  have B0 : 0 ≤ τ^2*|Real.log τ|^2 := by positivity
  have hap : 0 < T.a := (hB j).1
  have haτ : T.a ≤ L*τ := (hB j).2.2.1
  -- the waist is small compared with `√τ`
  have sq : Q*τ ≤ Real.sqrt τ := by
    rw [le_div_iff₀ hQ] at sm₁
    calc Q*τ = Real.sqrt τ*Q*Real.sqrt τ := by
          have : τ = Real.sqrt τ*Real.sqrt τ := (Real.mul_self_sqrt ht.le).symm
          nth_rewrite 1 [this]; ring
      _ ≤ 1*Real.sqrt τ := mul_le_mul_of_nonneg_right sm₁ hρ.le
      _ = _ := one_mul _
  have w₁ : T.a*(4*Real.cosh (S+1)+2/ε) ≤ Real.sqrt τ := by
    refine le_trans ?_ sq
    calc _ ≤ L*τ*(4*Real.cosh (S+1)+2/ε) := mul_le_mul_of_nonneg_right haτ (by positivity)
      _ = Q*τ := by unfold Q; ring
  have p₁ : 0 ≤ T.a*(2/ε) := by positivity
  have p₂ : 0 ≤ T.a*(4*Real.cosh (S+1)) := by positivity
  have er₀ : bridgeError true T.χ T.a T.k 0 T.c α τ S ε (C₁*(τ^2*|Real.log τ|^2)) (Function.uncurry T.B) := by
    obtain ⟨B',k,eB,mid,_⟩ := half d hd hd1.le τ ht sm₂ A hp L j (B j) (v j) (hB j)
    obtain ⟨hp',hτa,_,hβ,_⟩ := hB j
    have ek : T.k = k := traceFree_eq (by positivity) eB mid
    rw [ek]
    exact bh _ hv T.a _ _ k 0 (Function.uncurry (B j)) B' hap (hτa.trans (mul_le_mul_of_nonneg_right n4 hp'.le))
      (haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le))
      (by rw [abs_zero,zero_add]; exact hβ.trans (mul_le_mul_of_nonneg_right n4 hp'.le))
      eB (middleGraph_weaken n3 (by positivity) mid)
  have er := bridgeError_mono hap hε er₀ (D' := (C₁+C₂+C₃)*(τ^2*|Real.log τ|^2))
    (mul_le_mul_of_nonneg_right (by linarith) B0)
  have rings (i : Fin 2) : T.a*(Real.cosh 1+1) < T.a/ε ∧
      CollarRings T (Real.sqrt τ) (sheetSign i) (T.a/ε) α ((C₁+C₂+C₃)*(τ^2*|Real.log τ|^2)) := by
    obtain ⟨g₁,s₁,b₁,e₁⟩ := inner _ hv d hd hd1.le A hp j (B j) (v j) (hB j) (sheetSign i) (sheetSign_abs i)
      (a.outerData j)
    obtain ⟨g₂,s₂,b₂,e₂⟩ := outer _ hv A hp hsep a j (B j) (v j) (hB j) (hw j) (sheetSign i) (sheetSign_abs i)
    exact collar_rings V (sheetSign_abs i) rfl hε hε1 er
      ⟨g₁,s₁,ringBound_mono b₁ hρ (mul_le_mul_of_nonneg_right (by linarith) B0),e₁⟩
      ⟨g₂,s₂,ringBound_mono b₂ hρ (mul_le_mul_of_nonneg_right (by linarith) B0),fun x hx h => e₂ x hx h _ _ _ _⟩
  refine ⟨V,by linarith,?_,(rings 0).1,er,fun i => (rings i).2⟩
  rw [show 2*(T.a/ε) = T.a*(2/ε) by ring]
  linarith

/-- **The half bridges of the doubling with full bridges**, uniformly on the force ball. -/
theorem matched_half_rings (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α L r : ℝ} (hL : 0 < L) (ha : 0 < α) (ha1 : α < 1) (hr : 0 < r) :
    ∃ S ε C : ℝ, 0 < S ∧ (0 < ε ∧ ε ≤ 1/16) ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      ∀ (a : collarAtlas A τ d r) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
        (∀ j, forcedHalfData A τ d α L j (B j) (v j)) → (forcedHalfInputs A τ d α B v χ).valid a L →
        ∀ j, halfRings ((forcedHalfInputs A τ d α B v χ).chartBridge a j) τ α S ε (C*(τ^2*|Real.log τ|^2)) := by
  obtain ⟨r₀,hr₀,core⟩ := window_half_rings (U := ZMod γ) (V := ZMod b) hc he hs hn hm
    (half_pos (doublingSourceGamma_pos γ b)) hL ha ha1 hr
  obtain ⟨C₁,hC₁,wide⟩ := wide_half_gap γ b ha ha1 hr₀
  obtain ⟨S,ε,C,ε₃,κ₃,hS,hε,hC,hε₃,hκ₃,core⟩ := core C₁ hC₁
  obtain ⟨_,_,win⟩ := matched_normal_window γ b hε₃ hκ₃
  refine ⟨S,ε,C,hS,hε,hC,?_⟩
  filter_upwards [core,wide,win] with d core wide win F hF z hz A τ a B v hB hD
  obtain ⟨hv,_,_,_,hp,hh,hsq,sm,_,cut,_,hsep,_⟩ := win F hF z hz
  exact core _ hv A hp hh hsq sm cut hsep a B v hB (wide F hF z hz) hD

/-- The inputs of the polygon are the forced inputs, since the boundary forces vanish. -/
theorem genusZero_forcedInputs (b : ℕ) [NeZero b] {d : ℝ} (hd : d ∈ Ioo (0:ℝ) (1/2)) (α : ℝ)
    (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ) (χ : ℝ → ℝ) :
    forcedHalfInputs (genusZeroNativeData b d) (genusZeroWaist b d) d α B v χ =
      ⟨χ,fun _ => genusZeroWaist b d,fun _ => 0,α,B,v⟩ := by
  have e₁ : (fun j => genusZeroWaist b d*(genusZeroNativeData b d).boundaryWeight j) = fun _ => genusZeroWaist b d :=
    funext fun _ => mul_one _
  have e₂ : (fun j => genusZeroWaist b d*(genusZeroNativeData b d).boundaryWeight j*
      finiteDoublingBoundaryForce d (genusZeroNativeData b d) j/realizationCriticalParameter d) = fun _ => (0:ℝ) := by
    funext j
    rw [genusZeroNativeData_boundary_force_zero b hd j,mul_zero,zero_div]
  unfold forcedHalfInputs
  rw [e₁,e₂]

/-- **The half bridges of the genus zero doubling.** -/
theorem genusZero_half_rings (b : ℕ) [NeZero b] {χ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α L r : ℝ} (hL : 0 < L) (ha : 0 < α) (ha1 : α < 1) (hr : 0 < r) :
    ∃ S ε C : ℝ, 0 < S ∧ (0 < ε ∧ ε ≤ 1/16) ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (a : collarAtlas A τ d r) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
        polygonFields d B v → polygonMarks d B →
        let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
        D.valid a L → ∀ j, halfRings (D.chartBridge a j) τ α S ε (C*(τ^2*|Real.log τ|^2)) := by
  have gp := genusZeroGamma_pos b
  obtain ⟨r₀,hr₀,core⟩ := window_half_rings (U := Fin 0) (V := ZMod b) hc he hs hn hm gp hL ha ha1 hr
  obtain ⟨C₁,hC₁,wide⟩ := genusZero_wide_gap b ha ha1 hr₀
  obtain ⟨S,ε,C,ε₃,κ₃,hS,hε,hC,hε₃,hκ₃,core⟩ := core C₁ hC₁
  refine ⟨S,ε,C,hS,hε,hC,?_⟩
  filter_upwards [core,wide,genusZero_window_height b hε₃ hκ₃,genusZero_proper_cuts b,genusZero_rimIncidence b,
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d core wide win cut rim hd hd1 A τ a B v hf hk D hD j
  have eD : forcedHalfInputs A τ d α B v χ = D := genusZero_forcedInputs b ⟨hd,hd1⟩ α B v χ
  have hD' : (forcedHalfInputs A τ d α B v χ).valid a L := eD ▸ hD
  have res := core _ le_rfl A (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) win.1 win.2.2 cut.2 rim.1 a B v
    (fun i => by
      obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,_,_,p11⟩ := hD'.2.2.2.2.2 i
      exact ⟨p1,p2,p3,p4,p11,(hk i).1,p7,p5,p6,p8,⟨⟨hf.1 i,(hk i).2.1⟩,(hk i).2.2⟩,hf.2 i⟩) wide hD' j
  change halfRings ((forcedHalfInputs A τ d α B v χ).chartBridge a j) τ α S ε (C*(τ^2*|Real.log τ|^2)) at res
  rwa [eD] at res

end SteklovLean.Realization.Finite.StackOuter
