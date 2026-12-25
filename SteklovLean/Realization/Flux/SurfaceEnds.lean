module

public import SteklovLean.Realization.Flux.EndGrowth

@[expose] public section

/-!
# The ends of doublings and stackings under a height

`doubling_surface_ends`, `stack_surface_end`: every end of the graph of a height of the paper's space over a doubling or a stacking is a
graph over the complement of a disk, with the growth of the pregluing. The two growths of a doubling are `κ ∓ λ` with the outgoing
slope `λ > 0`, those of a stacking `κ + (7/25) α_k`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux.EndDecay
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary FraserSargentProperEmbedding
  SteklovLean.Realization.Finite.FieldChord CylinderEnd
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient

theorem _root_.SteklovLean.Realization.Flux.CylinderEnd.endClass.const_mul {m : ℕ} {T : ℝ} {h : Plane → ℝ} (H : endClass m T h) (a : ℝ) :
    endClass m (T+1) fun x => a*h x := by
  have up {x : Plane} (hx : T+1 ≤ x.1) : T < x.1 := by linarith
  have e (n : ℕ) {g : Plane → ℝ} {x : Plane} (s : ContDiffAt ℝ ∞ g x) :
      ‖iteratedFDeriv ℝ n (fun y => a*g y) x‖ = |a| *‖iteratedFDeriv ℝ n g x‖ := by
    have := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := a) (i := n) (s.of_le (by exact_mod_cast le_top))
    rw [← Real.norm_eq_abs,← norm_smul,← this]
    rfl
  have p (v : Plane) {g : Plane → ℝ} {x : Plane} (s : ContDiffAt ℝ ∞ g x) : pd v (fun y => a*g y) x = a*pd v g x := by
    unfold pd
    rw [fderiv_const_mul (s.differentiableAt (by simp))]
    rfl
  have l : ∀ x : Plane, T < x.1 → lap' (fun y => a*h y) x = a*lap' h x := by
    intro x hx
    have q (v : Plane) : pd v (pd v fun y => a*h y) x = a*pd v (pd v h) x := by
      have ev : pd v (fun y => a*h y) =ᶠ[𝓝 x] fun y => a*pd v h y := by
        filter_upwards [(open_half T).mem_nhds hx] with y hy using p v (H.smooth y (le_of_lt hy))
      have : pd v (pd v fun y => a*h y) x = pd v (fun y => a*pd v h y) x := by
        change fderiv ℝ _ x v = fderiv ℝ _ x v
        rw [ev.fderiv_eq]
      rw [this,p v (pd_smooth v (H.smooth x hx.le))]
    change _+_ = a*(_+_)
    rw [q,q]
    ring
  refine ⟨fun x hx => contDiffAt_const.mul (H.smooth x (up hx).le),fun s θ hs => ?_,fun n hn => ?_,fun n hn => ?_⟩
  · change a*h _ = a*h _
    rw [H.per s θ (by linarith)]
  · obtain ⟨C,hC,b⟩ := H.grow n hn
    refine ⟨|a| *C,by positivity,fun x hx => ?_⟩
    rw [e n (H.smooth x (up hx).le),mul_assoc]
    exact mul_le_mul_of_nonneg_left (b x (up hx).le) (abs_nonneg _)
  · obtain ⟨C,hC,b⟩ := H.lapl n hn
    refine ⟨|a| *C,by positivity,fun x hx => ?_⟩
    have ev : lap' (fun y => a*h y) =ᶠ[𝓝 x] fun y => a*lap' h y := by
      filter_upwards [(open_half T).mem_nhds (up hx)] with y hy using l y hy
    have s := H.smooth x (up hx).le
    have sl : ContDiffAt ℝ ∞ (lap' h) x := (pd_smooth _ (pd_smooth _ s)).add (pd_smooth _ (pd_smooth _ s))
    rw [(ev.iteratedFDeriv ℝ n).eq_of_nhds,e n sl,mul_assoc]
    exact mul_le_mul_of_nonneg_left (b x (up hx).le) (abs_nonneg _)

/-- The growths of the two ends of a doubling. -/
def doublingGrowth {U V : Type} [Fintype U] [Fintype V] {c : ℝ} (τ d : ℝ) (A : FiniteDoublingData c U V) (i : Fin 2) : ℝ :=
  neckScale c+(if i = 0 then -1 else 1)*doublingSlope τ d A

/-- The growths of the ends of a stacking. -/
def stackGrowth (α : ℕ → ℝ) (k : ℕ) : ℝ := neckScale (4/5)+α k*(-criticality (4/5))

theorem doublingSlope_small {U V : Type} [Fintype U] [Fintype V] {c τ d : ℝ} (hd : criticality c = d) (d0 : 0 < d) (ht : 0 ≤ τ)
    (A : FiniteDoublingData c U V) : |doublingSlope τ d A| ≤ τ*mass A := by
  unfold doublingSlope
  rw [hd,abs_mul,abs_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ?_ ht
  have e : A.background/d*(-d) = -A.background := by field_simp
  rw [e]
  have s : |∑ i, A.fullWeight i*radialW (A.fullPole i).val.1| ≤ ∑ i, |A.fullWeight i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    exact abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le,(Real.tanh_lt_one _).le⟩
  have p : 0 ≤ ∑ j, |A.boundaryWeight j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have := abs_add_le (-A.background) (∑ i, A.fullWeight i*radialW (A.fullPole i).val.1)
  rw [abs_neg] at this
  unfold mass
  linarith

/-- **The ends of a doubling** under a height with the form of the paper on each end. -/
theorem doubling_surface_ends {U V : Type} [Fintype U] [Fintype V] {α δ L : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hL : 0 < L) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, mass A ≤ L →
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → ∀ {τ : ℝ} {P : U ⊕ V → Set E3}, Real.sqrt τ ≤ 1/200000 →
      doublingSetting A τ d P → nearCentres A τ d →
      ∀ {ν : E3 → E3}, unitNormalOn (doublingSurface A τ d P) ν → ∀ {η : ℝ} {W : Set (E3 × E3)} {β : (E3 × E3) × ℝ → E3 × E3},
        normalPhases (doublingSurface A τ d P) W → auxiliaryFlow η W β →
      ∀ {w : E3 → ℝ}, (∀ X ∈ doublingSurface A τ d P, |w X| < η ∧ |w X| < 1/32) → ∀ (i : Fin 2) {w₀ B T : ℝ},
        endHeight α δ B T w₀ (fun x => w (outerSheet (realizationCriticalParameter d) (doublingSheets τ d A i)
          (cylinderPoint (Real.artanh (realizationCriticalParameter d)) x))) →
        graphicalEnd α δ (doublingGrowth τ d A i) (realizationCriticalParameter d) (doublingSheets τ d A i) β ν w := by
  filter_upwards [doubling_endClass (U := U) (V := V) 4 hL,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d cl hd hd1 A hm hp τ P hρ set N ν hν η W β hW fl w hw i w₀ B T dw
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hn : 1/4 ≤ neckScale (realizationCriticalParameter d) := critical_neck_lower hd hd1
  obtain ⟨h0,cl⟩ := cl A hp hm set.top
  have hT : Real.artanh (realizationCriticalParameter d) ≤ realizationCriticalHeight d := by
    unfold realizationCriticalHeight
    linarith [Real.log_nonneg ((one_le_div hd).mpr (by linarith : d ≤ 1))]
  have crit := realizationCriticalParameter_criticality (show d ≤ 1 by linarith)
  refine field_end hα hα1 hδ hδ1 hc.1 hc.2 (T₁ := realizationCriticalHeight d+2+1+1) (by linarith) (by linarith)
    (f := fun x => sheetFactor τ i*StripJacobi.translated d A x) (fun x hx => ?_) (cl.const_mul _) ?_ (fun x hx => ?_) hν hW fl hw dw
  · have h : Real.artanh (realizationCriticalParameter d) < x.1 := by linarith
    rw [doublingSheets_factor,cylinderPoint_eq h.le]
    exact congrArg _ (UpperStrip.native hd hd1 A hp x.1 x.2 h).symm
  · have H := doubling_uniform_growth hc.1 hc.2 (crit.trans_ne hd.ne') τ d A
    by_cases e : i = 0
    · simpa [doublingSheets,e,neg_div] using H.neg
    · simpa [doublingSheets,e] using H
  · refine .inl (mem_iUnion.mpr ⟨i,mem_image_of_mem _ (mem_of_mem_nhds (set.end_nhds N hc.1 hc.2 hn hρ i ?_).1)⟩)
    rw [cylinderPoint_eq (show Real.artanh (realizationCriticalParameter d) ≤ x.1 by linarith)]
    change _ ≤ x.1
    linarith

/-- **An end of a stacking** under a height with the form of the paper on the end. -/
theorem stack_surface_form {N : ℕ → ℕ} {ell k : ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p s : (i : ℕ) → Fin (N i) → ℝ} {g : ℕ → ℝ}
    {ρ ζ : ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} (H : sheetSetting a o p ell ρ ζ (stackingSheetField ell N a s g) D k)
    (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/400) {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    {ν : E3 → E3} (hν : unitNormalOn (stackSurface a o p ell ρ (stackingSheetField ell N a s g) D) ν) {η : ℝ} {W : Set (E3 × E3)}
    {β : (E3 × E3) × ℝ → E3 × E3} (hW : normalPhases (stackSurface a o p ell ρ (stackingSheetField ell N a s g) D) W)
    (fl : auxiliaryFlow η W β) {w : E3 → ℝ}
    (hw : ∀ X ∈ stackSurface a o p ell ρ (stackingSheetField ell N a s g) D, |w X| < η ∧ |w X| < 1/32) {w₀ B T : ℝ}
    (dw : endHeight α δ B T w₀ fun x => w (outerSheet (4/5) (stackingSheetField ell N a s g k) (cylinderPoint (Real.artanh (4/5)) x))) :
    ∃ (ζ T₂ : ℝ) (q : Plane → ℂ) (p : Plane → ℝ), endForm α δ 2 (neckScale (4/5)/2) (stackGrowth g k) ζ
      (endMap (4/5) (stackingSheetField ell N a s g k) β ν w) T₂ q p := by
  have a0 : 0 ≤ Real.artanh (4/5 : ℝ) := Real.artanh_nonneg (by norm_num)
  refine field_form hα hα1 hδ hδ1 (by norm_num) (by norm_num) (T₁ := Real.artanh (4/5 : ℝ)+1+1) (by linarith) (by linarith)
    (fun x hx => ?_) (wall_endClass 4 (g k) (markAngle (ell := ell) (k := k) a) (markWeight s))
    (stacking_uniform_growth ell N a s g k) (fun x hx => ?_) hν hW fl hw dw
  · have h : Real.artanh (4/5 : ℝ) ≤ x.1 := by linarith
    have r : x ∈ wallRegion (markAngle (ell := ell) (k := k) a) 1 := by
      refine ⟨h,fun j => ?_⟩
      have : 0 ≤ angleChord ((-markAngle a j+x.2 : ℝ) : Real.Angle) := norm_nonneg _
      change 1 ≤ x.1-Real.artanh (4/5)+_
      linarith
    rw [cylinderPoint_eq h]
    exact sheet_wallField a s g one_pos r
  · refine .inl (mem_iUnion.mpr ⟨⟨k,H.mem⟩,mem_image_of_mem _ (mem_of_mem_nhds (H.end_nhds hζ hρ hρ1 ?_).1)⟩)
    rw [cylinderPoint_eq (show Real.artanh (4/5 : ℝ) ≤ x.1 by linarith)]
    change _ ≤ x.1
    change Real.artanh (4/5 : ℝ)+1 ≤ _
    linarith

/-- The end as a graph. -/
theorem stack_surface_end {N : ℕ → ℕ} {ell k : ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p s : (i : ℕ) → Fin (N i) → ℝ} {g : ℕ → ℝ}
    {ρ ζ : ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} (H : sheetSetting a o p ell ρ ζ (stackingSheetField ell N a s g) D k)
    (hζ : ζ ≤ 1/4) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/400) {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    {ν : E3 → E3} (hν : unitNormalOn (stackSurface a o p ell ρ (stackingSheetField ell N a s g) D) ν) {η : ℝ} {W : Set (E3 × E3)}
    {β : (E3 × E3) × ℝ → E3 × E3} (hW : normalPhases (stackSurface a o p ell ρ (stackingSheetField ell N a s g) D) W)
    (fl : auxiliaryFlow η W β) {w : E3 → ℝ}
    (hw : ∀ X ∈ stackSurface a o p ell ρ (stackingSheetField ell N a s g) D, |w X| < η ∧ |w X| < 1/32) {w₀ B T : ℝ}
    (dw : endHeight α δ B T w₀ fun x => w (outerSheet (4/5) (stackingSheetField ell N a s g k) (cylinderPoint (Real.artanh (4/5)) x))) :
    graphicalEnd α δ (stackGrowth g k) (4/5) (stackingSheetField ell N a s g k) β ν w := by
  obtain ⟨_,_,_,_,form⟩ := stack_surface_form H hζ hρ hρ1 hα hα1 hδ hδ1 hν hW fl hw dw
  exact form.graphical hα hα1 hδ (by norm_num) (by norm_num)

end SteklovLean.Realization.Flux.EndDecay
