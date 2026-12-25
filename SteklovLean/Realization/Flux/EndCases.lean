module

public import SteklovLean.Realization.Finite.DoublingSheetExists
public import SteklovLean.Realization.Flux.Pairing
public import SteklovLean.Realization.Flux.SurfaceEnds

@[expose] public section

/-!
# lem:ends, first part, on the constructed surfaces

`doubling_ends_graph`, `genusZero_ends_graph`, `stacking_ends_graph`: for every global height `w` of size `C₀ Λ^N τ²` which on each end
is `w_∞ + O_{2,α}(e^{-δt})`, each end of the graph of `w` over the constructed surface is a graph
`x₃ = μ_k log r + ζ_k + O_{2,α}(r^{-δ})` over the complement of a disk, where `μ_k` is the growth of the end of the pregluing. The `μ_k`
are positive and pairwise distinct.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux.EndDecay
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Finite.FieldChord
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

theorem doublingGrowth_distinct {U V : Type} [Fintype U] [Fintype V] {c τ d : ℝ} {A : FiniteDoublingData c U V}
    (h : 0 < doublingSlope τ d A) (s : doublingSlope τ d A < neckScale c) :
    (∀ i, 0 < doublingGrowth τ d A i) ∧ StrictMono (doublingGrowth τ d A) := by
  have e₀ : doublingGrowth τ d A 0 = neckScale c-doublingSlope τ d A := by simp [doublingGrowth]; ring
  have e₁ : doublingGrowth τ d A 1 = neckScale c+doublingSlope τ d A := by simp [doublingGrowth]
  have n : 0 < neckScale c := h.trans s
  refine ⟨fun i => ?_,Fin.strictMono_iff_lt_succ.mpr fun i => ?_⟩
  · fin_cases i
    · exact e₀ ▸ sub_pos.mpr s
    · exact e₁ ▸ add_pos n h
  · fin_cases i
    change doublingGrowth τ d A 0 < doublingGrowth τ d A 1
    rw [e₀,e₁]
    linarith

/-- A height of size `C₀ Λ^N τ²` is small. -/
theorem height_small {C₀ Λ τ : ℝ} (N : ℕ) (hC₀ : 0 < C₀) (hΛ : 1 ≤ Λ) (ht : 0 < τ) (h : Λ^(N+1)*τ ≤ min (1/(33*C₀)) 1) :
    C₀*Λ^N*τ^2 < 1/32 := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  have p₁ : Λ^N ≤ Λ^(N+1) := pow_le_pow_right₀ hΛ (Nat.le_succ N)
  have p₂ : 1 ≤ Λ^(N+1) := one_le_pow₀ hΛ
  have t1 : τ ≤ 1 := by nlinarith
  calc C₀*Λ^N*τ^2 = C₀*(Λ^N*τ)*τ := by ring
    _ ≤ C₀*(Λ^(N+1)*τ)*1 := by gcongr
    _ ≤ C₀*(1/(33*C₀)) := by rw [mul_one]; gcongr
    _ = 1/33 := by field_simp
    _ < _ := by norm_num

/-- **lem:ends for the doublings with `γ ≥ 1`**, first part. -/
theorem doubling_ends_graph (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ℝ → ℝ) (α r K L δ : ℝ) {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1)
    (hδ : 0 < δ') (hδ1 : δ' < 1) {C₀ : ℝ} (N : ℕ) (hC₀ : 0 < C₀) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 → ∀ z h a B gap P v hu hu1 s R,
      doublingCase γ b χ α r K L δ d F z h a B gap P v hu hu1 s R →
      let l := realizationCriticalParameter d
      let A := ForceBallField.referenceData γ b d z
      let τ := ForceBallField.referenceWaist γ b d
      let D := forcedHalfInputs A τ d α P v χ
      let M := doublingSurface A τ d fun e => range (mixedBridge (fun i => h.cylinder hu hu1 i (B i) (gap i) χ) (D.patch a) e)
      let Λ := d⁻¹+|Real.log τ|
      ((∀ i, 0 < doublingGrowth τ d A i) ∧ StrictMono (doublingGrowth τ d A)) ∧
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
        auxiliaryFlow η W β → C₀*Λ^N*τ^2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w → ∀ (i : Fin 2) {w₀ B' T : ℝ},
        endHeight α' δ' B' T w₀ (fun x => w (outerSheet l (doublingSheets τ d A i) (cylinderPoint (Real.artanh l) x))) →
        graphicalEnd α' δ' (doublingGrowth τ d A i) l (doublingSheets τ d A i) β ν w := by
  obtain ⟨L₁,hL₁,set⟩ := matched_sheet_setting γ b
  obtain ⟨_,_,er,-,-,cuts⟩ := matched_proper_cuts_weights γ b
  subst er
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [set,cuts,win,doubling_small gp (show 0 < min (1/(33*C₀)) 1 by positivity) (N+1),
    doubling_small gp (show 0 < 1/(5*L₁) by positivity) 0,waist_eventually_small gp (by norm_num : (0:ℝ) < 1/200000),
    doubling_surface_ends (U := ZMod γ) (V := ZMod b) hα hα1.le hδ hδ1 hL₁,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set cuts win sm sm₀ sq ends hd hd1 F hF z h a B gap P v hu hu1 s R hcase l A τ D M Λ
  change 0 < d at hd
  obtain ⟨hz,ho,hB,hP,hD,hg,hq,hatt,-⟩ := hcase
  obtain ⟨hv,-⟩ := win F hF z hz
  obtain ⟨Λ1,small⟩ := sm _ hv
  obtain ⟨-,small₀⟩ := sm₀ _ hv
  obtain ⟨hmass,hp,Nc,set⟩ := set F hF z hz
  obtain ⟨z₂,h₂,-,slope,-⟩ := cuts F hF
  have e₂ : z₂ = z := Subtype.ext (h₂.trans hz.symm)
  subst e₂
  have t0 : 0 < τ := finiteDoublingWaistScale_pos _ d
  have crit := realizationCriticalParameter_criticality (show d ≤ 1 by linarith)
  have hn : 1/4 ≤ neckScale l := critical_neck_lower hd hd1
  have sb : doublingSlope τ d A < neckScale l := by
    have b₁ := (le_abs_self _).trans (doublingSlope_small crit hd t0.le A)
    have b₂ : τ*mass A ≤ 1/(5*L₁)*L₁ := by
      rw [pow_zero,one_mul] at small₀
      exact mul_le_mul small₀ hmass (mass_nonneg A) (by positivity)
    have b₃ : 1/(5*L₁)*L₁ = 1/5 := by field_simp
    linarith
  refine ⟨doublingGrowth_distinct slope sb,fun hν η W β hW fl hη w hw i w₀ B' T dw => ?_⟩
  refine ends A hmass hp (sq _ hv) (set h a hu hu1 hg hq hatt) Nc hν hW fl (fun X hX => ?_) i dw
  have b := hw.bound X hX
  exact ⟨b.trans_lt hη,b.trans_lt (height_small N hC₀ Λ1 t0 small)⟩

/-- **lem:ends for the doublings of genus zero**, first part. -/
theorem genusZero_ends_graph (b : ℕ) [NeZero b] (χ : ℝ → ℝ) (α r K δ : ℝ) {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1)
    (hδ : 0 < δ') (hδ1 : δ' < 1) {C₀ : ℝ} (N : ℕ) (hC₀ : 0 < C₀) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ a B v s R, genusZeroCase b χ α r K δ d a B v s R →
      let l := realizationCriticalParameter d
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      let D : HalfInputs (ZMod b) := ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩
      let Q : Fin 0 ⊕ ZMod b → Set E3 := Sum.elim (fun k => Fin.elim0 k) fun j => range (D.patch a j)
      let M := doublingSurface A τ d Q
      let Λ := d⁻¹+|Real.log τ|
      ((∀ i, 0 < doublingGrowth τ d A i) ∧ StrictMono (doublingGrowth τ d A)) ∧
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {W : Set Phase} {β : Phase × ℝ → Phase}, normalPhases M W →
        auxiliaryFlow η W β → C₀*Λ^N*τ^2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w → ∀ (i : Fin 2) {w₀ B' T : ℝ},
        endHeight α' δ' B' T w₀ (fun x => w (outerSheet l (doublingSheets τ d A i) (cylinderPoint (Real.artanh l) x))) →
        graphicalEnd α' δ' (doublingGrowth τ d A i) l (doublingSheets τ d A i) β ν w := by
  obtain ⟨L₁,hL₁,set⟩ := genusZero_sheet_setting b
  have gp := genusZeroGamma_pos b
  filter_upwards [set,genusZero_proper_cuts b,doubling_small gp (show 0 < min (1/(33*C₀)) 1 by positivity) (N+1),
    doubling_small gp (show 0 < 1/(5*L₁) by positivity) 0,waist_eventually_small gp (by norm_num : (0:ℝ) < 1/200000),
    doubling_surface_ends (U := Fin 0) (V := ZMod b) hα hα1.le hδ hδ1 hL₁,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set cuts sm sm₀ sq ends hd hd1 a B v s R hcase l A τ D Q M Λ
  change 0 < d at hd
  obtain ⟨hf,hk,hD,emb,hq,hatt,-⟩ := hcase
  obtain ⟨Λ1,small⟩ := sm _ le_rfl
  obtain ⟨-,small₀⟩ := sm₀ _ le_rfl
  obtain ⟨hmass,Nc,set⟩ := set
  have t0 : 0 < τ := genusZeroWaist_pos b d
  have crit := realizationCriticalParameter_criticality (show d ≤ 1 by linarith)
  have hn : 1/4 ≤ neckScale l := critical_neck_lower hd hd1
  have sb : doublingSlope τ d A < neckScale l := by
    have b₁ := (le_abs_self _).trans (doublingSlope_small crit hd t0.le A)
    have b₂ : τ*mass A ≤ 1/(5*L₁)*L₁ := by
      rw [pow_zero,one_mul] at small₀
      exact mul_le_mul small₀ hmass (mass_nonneg A) (by positivity)
    have b₃ : 1/(5*L₁)*L₁ = 1/5 := by field_simp
    linarith
  refine ⟨doublingGrowth_distinct cuts.1 sb,fun hν η W β hW fl hη w hw i w₀ B' T dw => ?_⟩
  refine ends A hmass (fun k => Fin.elim0 k) (sq _ le_rfl) (set a emb hq hatt) Nc hν hW fl (fun X hX => ?_) i dw
  have b := hw.bound X hX
  exact ⟨b.trans_lt hη,b.trans_lt (height_small N hC₀ Λ1 t0 small)⟩

/-- **lem:ends for the stackings**, first part. -/
theorem stacking_ends_graph (gamma B m : ℕ) (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (χ : ℝ → ℝ)
    (W : Plane → Plane) {q C d A : ℝ} (A₁ r₀ β δ K : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hd : 0 < d) (hA : 0 < A)
    {α' δ' : ℝ} (hα : 0 < α') (hα1 : α' < 1) (hδ : 0 < δ') (hδ1 : δ' < 1) {C₀ : ℝ} (N : ℕ) (hC₀ : 0 < C₀) :
    let n := stackingPhaseCountExcess gamma B
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ y E O sc R, stackCase gamma B m v χ W q C d A A₁ r₀ β δ K τ y E O sc R →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let a := stackingPhysicalAngle n m v y
      let s := stackingPhysicalWaist n m v q τ y
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let D := stackBridge n m v q τ y W χ E O
      let M := stackSurface a o p (m+2) (Real.sqrt τ) u D
      let Λ := |Real.log τ|
      ((∀ k ∈ Finset.Icc 1 (m+2), 0 < stackGrowth α k) ∧ StrictMonoOn (stackGrowth α) (Finset.Icc 1 (m+2))) ∧
      ∀ {ν : E3 → E3}, unitNormalOn M ν → ∀ {η : ℝ} {Z : Set Phase} {b : Phase × ℝ → Phase}, normalPhases M Z →
        auxiliaryFlow η Z b → C₀*Λ^N*τ^2 < η →
      ∀ {w : E3 → ℝ}, heightOn M R (C₀*Λ^N*τ^2) w → ∀ k ∈ Finset.Icc 1 (m+2), ∀ {w₀ B' T : ℝ},
        endHeight α' δ' B' T w₀ (fun x => w (outerSheet (4/5) (u k) (cylinderPoint (Real.artanh (4/5)) x))) →
        graphicalEnd α' δ' (stackGrowth α k) (4/5) (u k) b ν w := by
  intro n
  obtain ⟨L,hL,mass⟩ := stacking_field_mass n m
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have κ0 : (0:ℝ) < neckScale (4/5) := by
    unfold neckScale
    have : 0 < Real.sqrt (1-(4/5:ℝ)^2) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  filter_upwards [mass,stack_sheet_setting n m hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    stack_small (show 0 < min (1/(33*C₀)) 1 by positivity) (N+1),stack_small (show 0 < neckScale (4/5)/L by positivity) 1,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C),hrt.eventually_le_const (show (0:ℝ) < 1/400 by norm_num),self_mem_nhdsWithin]
    with τ mass set sm sm₁ hlog hρ ht y E O sc R hcase α a s u o p D M Λ
  have t0 : 0 < τ := ht
  obtain ⟨⟨hY,sep,data⟩,V,T,-⟩ := hcase
  obtain ⟨Λ1,small⟩ := sm
  have hY' : ‖y.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have cr : -criticality (4/5:ℝ) = 7/25 := by norm_num [criticality]
  have gap := data.2.2.2.2.2
  refine ⟨⟨fun k hk => ?_,?_⟩,fun hν η Z b hZ fl hη w hw k hk w₀ B' T' dw => ?_⟩
  · have b₁ : |α k| ≤ L*(τ*|Real.log τ|) := (mass v q y hq hq1 hY' data k hk).1
    have b₂ : L*(τ*|Real.log τ|) ≤ neckScale (4/5) := by
      have := sm₁.2
      rw [pow_one,le_div_iff₀ hL] at this
      linarith
    have b₃ := neg_abs_le (α k)
    unfold stackGrowth
    rw [cr]
    linarith
  · refine strictMonoOn_of_lt_add_one ?_ fun k _ hk hk' => ?_
    · rw [Finset.coe_Icc]; exact ordConnected_Icc
    · have h₁ := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
      have h₂ := Finset.mem_Icc.mp (Finset.mem_coe.mp hk')
      have g := (gap ⟨k-1,by omega⟩ 0).1
      simp only [Nat.sub_add_cancel h₁.1] at g
      change 0 < 14/25*((α (k+1)-α k)/2) at g
      unfold stackGrowth
      rw [cr]
      linarith
  · refine stack_surface_end (set v y hY sep data D (fun i hi j => (V i hi j).1) (fun i hi j => (V i hi j).2.1)
      (fun i hi j => (T i hi j).2) k hk) le_rfl (Real.sqrt_pos.mpr t0) hρ hα hα1.le hδ hδ1 hν hZ fl (fun X hX => ?_) dw
    have b := hw.bound X hX
    exact ⟨b.trans_lt hη,b.trans_lt (height_small N hC₀ Λ1 t0 small)⟩

end SteklovLean.Realization.Flux.EndDecay
