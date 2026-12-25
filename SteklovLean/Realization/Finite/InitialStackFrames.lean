module

public import SteklovLean.Realization.Finite.HeightShift
public import SteklovLean.Realization.Finite.InitialStackCompare
public import SteklovLean.Realization.Finite.InitialStackHeight

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Sheets of the stacking over the recentered annulus

At a half centre the two adjacent sheets are, up to second order, the middle graph plus and minus
the half gap. Here this is proved in the frame recentered at the midpoint, over the critical annulus
seen in that frame.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder Recenter AuxGraph
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- The vertical scalar over the recentered annulus `B₀` of the sheet with vertical height `H` over the
annulus in the original frame; `X₀` is the change of the horizontal coordinate. -/
def movedScalar (W X₀ : Plane → Plane) (B₀ : Plane → ℝ) (H : Plane → ℝ) (y : EPlane) : ℝ :=
  verticalFactor B₀ (planeCoords y)/verticalFactor (markBase W) (X₀ (planeCoords y))*
    H (X₀ (planeCoords y))

/-- **The two frames at a half centre.** Let `m` be the midpoint height with offset `b` and slope `p`,
let `G` be the middle graph in the recentered frame, and let `v` be a half gap of size `ε` on the
rings around `R`. Over the annulus `B₀` in the recentered frame the sheets `m ± v` have vertical
scalars of size `C ε`, and `B₀` plus this scalar is `G ± v` up to `C ε²` on the ring. -/
theorem stack_compare {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) {J : Type} [Fintype J]
    {l u : ℝ} (hl : 0 < l) (hu : u < 2*Real.pi) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ r K κ C : ℝ, 0 < r ∧ 0 ≤ K ∧ 0 < κ ∧ 0 ≤ C ∧ ∀ (β : ℝ) (w ψ : J → ℝ) (b p : ℝ),
      (∀ j, ψ j ∈ Icc l u) →
      let M := max |β| ‖w‖
      let m := fun y : Plane => middleHeight W ((β,(w,ψ)),y)
      M < κ → m 0 = b → fderiv ℝ m 0 (1,0) = 0 → fderiv ℝ m 0 (0,1) = p →
      ∃ (X₀ : Plane → Plane) (B₀ : Plane → ℝ),
        (∀ y ∈ ball (0:Plane) r, ‖X₀ y‖ < δ ∧
          stackMoved b p (markBase W) (fun _ => 0) (X₀ y) = (y,B₀ y)) ∧
        NearJets 6 K r (K*M) (fun y : EPlane => B₀ (planeCoords y)) ∧
        EdgeFlat r (fun y : EPlane => B₀ (planeCoords y)) ∧
        (∀ y ∈ ball (0:Plane) r, (0 ≤ y.1 → 0 ≤ (X₀ y).1) ∧ (0 < y.1 → 0 < (X₀ y).1)) ∧
        (∀ y ∈ ball (0:Plane) r, ContDiffAt ℝ ∞ X₀ y ∧ ContDiffAt ℝ ∞ B₀ y ∧ ‖X₀ y-y‖ ≤ C*M ∧
          0 < verticalFactor (markBase W) (X₀ y)) ∧
        ∀ (R ε σ : ℝ) (X : Plane → Plane) (G v : Plane → ℝ), 0 < R → R ≤ κ → 0 < ε → M ≤ ε → ε ≤ κ*R →
          |σ| = 1 →
          (∀ y ∈ ring true R, ‖X (planeCoords y)‖ < κ ∧
            middleSurface W (((b,p),(β,(w,ψ))),X (planeCoords y)) = (planeCoords y,G (planeCoords y))) →
          (∀ R' ∈ Icc (R/16) (8*R),
            MemScaledHolder (domain true R') 4 α R' (fun y => v (planeCoords y)) ∧
            scaledHolderNorm (domain true R') 4 α R' (fun y => v (planeCoords y)) ≤ ε) →
          let V := movedScalar W X₀ B₀ (fun x => m x+σ*v x)
          (MemScaledHolder (domain true R) 4 α R V ∧ scaledHolderNorm (domain true R) 4 α R V ≤ C*ε) ∧
          MemScaledHolder (ring true R) 2 α R
            (fun y => B₀ (planeCoords y)+V y-(G (planeCoords y)+σ*v (planeCoords y))) ∧
          scaledHolderNorm (ring true R) 2 α R
            (fun y => B₀ (planeCoords y)+V y-(G (planeCoords y)+σ*v (planeCoords y))) ≤ C*ε^2 := by
  obtain ⟨ra,Ca,hra,hCa,jm⟩ := middleHeight_jets (J := J) hW hl hu 5
  obtain ⟨εi,hεi,inj⟩ := moved_injective (J := J) hW hl hu
  obtain ⟨ε₀,hε₀,inj₀⟩ := moved_injective (J := Fin 0) hW one_pos
    (show (1:ℝ) < 2*Real.pi by linarith [Real.pi_gt_three])
  obtain ⟨δs,r₁,Cs,εs,hδs,hr₁,hCs,hεs,sh⟩ := stacking_shift hW 5
  obtain ⟨δe,hδe,side⟩ := Recenter.recenter_side
  -- small points stay in the region where the recentering respects the edge
  obtain ⟨sB,B0,_⟩ := markBase_jet hW
  obtain ⟨rs,hrs,small⟩ := Metric.eventually_nhds_iff_ball.mp
    (sB.continuousAt.abs.eventually_lt_const (show |markBase W 0| < 1/8 by rw [B0]; norm_num))
  let δ₀ := min (min δs ε₀) (min δ (min rs (1/8)))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδs hε₀) (lt_min hW.pos (lt_min hrs (by norm_num)))
  have d1 : δ₀ ≤ δs := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ₀ ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ₀ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ₀ ≤ rs := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d5 : δ₀ ≤ 1/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨r₂,Kb,εb,hr₂,hKb,hεb,base⟩ := stacking_base hW hδ₀
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  obtain ⟨rm,Km,hrm,hKm,Bm⟩ := markBase_jets hW
  let rb := min (min rm (ra/2)) 1
  have hrb : 0 < rb := lt_min (lt_min hrm (by positivity)) one_pos
  have rb1 : rb ≤ 1 := min_le_right _ _
  have rbm : rb ≤ rm := (min_le_left _ _).trans (min_le_left _ _)
  have rba : rb ≤ ra/2 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨κr,δr,Cr,hκr,hδr,_,hCr,rec⟩ := recentering_order 1 (by norm_num) true ha ha1 hKm hrb
  let Kh := 2*Cs*(Ca+Ca^2)
  have hKh : 0 ≤ Kh := by unfold Kh; positivity
  obtain ⟨δh,Ch,hδh,hCh,hs⟩ := height_shift true (K := Kh) (r₀ := r) ha ha1 hKh hr
  let D := 91*Ca+1
  have hD : 1 ≤ D := by unfold D; linarith
  have hCaD : Ca ≤ D := by unfold D; linarith
  let T := min (min (min ra r) (min rb 1)) (min (min (min εi εs) (min εb ε₀)) (min δe (min δh δr)))
  have hT : 0 < T := by unfold T; positivity
  have T1 : T ≤ min (min ra r) (min rb 1) := min_le_left _ _
  have T2 : T ≤ min (min (min εi εs) (min εb ε₀)) (min δe (min δh δr)) := min_le_right _ _
  have t1 : T ≤ ra := T1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have t2 : T ≤ r := T1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have t3 : T ≤ rb := T1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t4 : T ≤ 1 := T1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have T3 : T ≤ min (min εi εs) (min εb ε₀) := T2.trans (min_le_left _ _)
  have T4 : T ≤ min δe (min δh δr) := T2.trans (min_le_right _ _)
  have t5 : T ≤ εi := T3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have t6 : T ≤ εs := T3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have t7 : T ≤ εb := T3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t8 : T ≤ ε₀ := T3.trans ((min_le_right _ _).trans (min_le_right _ _))
  have t9 : T ≤ δe := T4.trans (min_le_left _ _)
  have t10 : T ≤ δh := T4.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t11 : T ≤ δr := T4.trans ((min_le_right _ _).trans (min_le_right _ _))
  let κ := T/(400*D)
  have D0 : 0 < D := by linarith
  have hκ : 0 < κ := by unfold κ; positivity
  have Dκ : D*κ = T/400 := by unfold κ; field_simp
  have κT : κ ≤ T/400 := by rw [← Dκ]; exact le_mul_of_one_le_left hκ.le hD
  refine ⟨r,Kb*(Ca+1),κ,(2*Cr+Ch)*D^2+Ch*D+Cs*Ca,hr,by positivity,hκ,by positivity,?_⟩
  intro β w ψ b p hψ M m hM mb mx mp
  have M0 : 0 ≤ M := (abs_nonneg β).trans (le_max_left _ _)
  have hβ : |β| ≤ M := le_max_left _ _
  have hw (j : J) : |w j| ≤ M := (norm_le_pi_norm w j).trans (le_max_right _ _)
  have MT : M < T := by linarith
  have CM : Ca*M ≤ T/400 := by
    rw [← Dκ]; exact mul_le_mul hCaD hM.le M0 D0.le
  have CM0 : 0 ≤ Ca*M := by positivity
  have jet (y : Plane) (hy : ‖y‖ < ra) := jm β w ψ (by linarith) (fun j => by linarith [hw j]) hψ y hy
  have sm0 := (jet 0 (by simpa)).1
  have dm0 : DifferentiableAt ℝ m 0 := sm0.differentiableAt (by norm_num)
  have bM : |b| ≤ Ca*M := by
    have h := (jet 0 (by simpa)).2 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h
    rw [← mb]; exact h
  have pM : |p| ≤ Ca*M := by
    have h := (jet 0 (by simpa)).2 1 (by norm_num)
    rw [norm_iteratedFDeriv_one] at h
    rw [← mp]
    refine ((fderiv ℝ m 0).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans h)
    rw [Prod.norm_def]; simp
  have bT : |b| < T := by linarith
  have pT : |p| < T := by linarith
  let N := max |b| |p|
  have N0 : 0 ≤ N := (abs_nonneg b).trans (le_max_left _ _)
  have NM : N ≤ Ca*M := max_le bM pM
  obtain ⟨X₀,B₀,g₀,nj,ef,sm₀⟩ := base b p (bT.trans_le t7) (pT.trans_le t7)
  have sub₂ : ball (0:Plane) r ⊆ ball 0 r₂ := ball_subset_ball (min_le_right _ _)
  have sub₂' : ball (0:EPlane) r ⊆ ball 0 r₂ := ball_subset_ball (min_le_right _ _)
  obtain ⟨s0,sX,sν⟩ := sh b p (bT.trans_le t6) (pT.trans_le t6) X₀ B₀ r hr (min_le_left _ _)
    fun y hy => ⟨(g₀ y (sub₂ hy)).1.trans_le d1,(g₀ y (sub₂ hy)).2⟩
  change ‖X₀ 0‖ ≤ Cs*N^2 at s0
  let q₀ : Shift := (b,WithLp.toLp 2 ![0,p])
  have q₀n : ‖q₀‖ < δe := by
    rw [Prod.norm_def]
    refine max_lt (bT.trans_le t9) ?_
    change ‖WithLp.toLp 2 ![(0:ℝ),p]‖ < δe
    rw [EuclideanSpace.norm_eq]
    simpa [Fin.sum_univ_two,Real.sqrt_sq_eq_abs] using pT.trans_le t9
  have l0 (z : Plane) : (planeLift z).ofLp 0 = z.1 := congrArg Prod.fst (planeCoords_lift z)
  have edges (y : Plane) (hy : y ∈ ball (0:Plane) r) :
      (0 ≤ y.1 → 0 ≤ (X₀ y).1) ∧ (0 < y.1 → 0 < (X₀ y).1) := by
    obtain ⟨a,e⟩ := g₀ y (sub₂ hy)
    rw [← planeCoords_lift (X₀ y),← planeCoords_lift y] at e
    have e' := (stackMoved_iff b p q₀ rfl rfl (markBase W) (fun _ => 0) (planeLift (X₀ y)) (planeLift y)
      _).mp e
    have sz := small (X₀ y) (by rw [mem_ball_zero_iff]; exact a.trans_le d4)
    have h' := (side_of side q₀n (by
      rw [add_zero,planeCoords_lift]
      have := planeLift_norm (X₀ y)
      linarith) e')
    rw [l0,l0] at h'
    exact ⟨h'.1.mp,fun h => lt_of_le_of_ne (h'.1.mp h.le) fun e0 => h.ne' (h'.2.mpr e0.symm)⟩
  have edge (y : Plane) (hy : y ∈ ball (0:Plane) r) (h : 0 ≤ y.1) : 0 ≤ (X₀ y).1 := (edges y hy).1 h
  refine ⟨X₀,B₀,fun y hy => ⟨(g₀ y (sub₂ hy)).1.trans_le d3,(g₀ y (sub₂ hy)).2⟩,?_,
    fun y hy => ef y (sub₂' hy),edges,fun y hy => ⟨(sm₀ y (sub₂ hy)).1,(sm₀ y (sub₂ hy)).2,?_,
      (sν y hy).1⟩,?_⟩
  · have up : Kb*N ≤ Kb*(Ca+1)*M := by
      have h₁ := mul_le_mul_of_nonneg_left NM hKb.le
      have h₂ := mul_nonneg hKb.le M0
      linarith only [h₁,h₂]
    exact ⟨nj.smooth.mono sub₂',fun j hj x hx => (nj.bound j hj x (sub₂' hx)).trans
        (le_mul_of_one_le_right hKb.le (by linarith only [hCa])),
      nj.value.trans up,nj.slope.trans up⟩
  · have h := (sX y hy).2 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h
    change _ ≤ Cs*N at h
    have h₁ := mul_le_mul_of_nonneg_left NM hCs
    have h₂ : 0 ≤ ((2*Cr+Ch)*D^2+Ch*D)*M := by positivity
    linarith only [h,h₁,h₂]
  intro R ε σ X G v hR hRκ hε hMε hεR hσ hX hv V
  have RT : R ≤ T/400 := hRκ.trans κT
  have R1 : R ≤ 1 := by linarith
  let E₀ := D*ε
  have hE₀ : 0 < E₀ := by positivity
  have ER : E₀ ≤ T/400*R := by
    rw [← Dκ,mul_assoc]; exact mul_le_mul_of_nonneg_left hεR D0.le
  have E1 : E₀ ≤ T := by
    have h := mul_le_mul_of_nonneg_left R1 (by positivity : 0 ≤ T/400)
    linarith only [ER,h,hT]
  have ER' {t : ℝ} (h : T ≤ t) : E₀ ≤ t*R := ER.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  have ME : M ≤ E₀ := hMε.trans (le_mul_of_one_le_left hε.le hD)
  have CME : 91*(Ca*M) ≤ 91*Ca*ε := by
    rw [mul_assoc]; gcongr
  have CMD : 91*(Ca*M) ≤ E₀ := CME.trans (by unfold E₀ D; linarith only [hε])
  let mₑ : EPlane → ℝ := fun y => m (planeCoords y)
  let vₑ : EPlane → ℝ := fun y => v (planeCoords y)
  have pcn (y : EPlane) {t : ℝ} (h : y ∈ ball (0:EPlane) t) : planeCoords y ∈ ball (0:Plane) t := by
    rw [mem_ball_zero_iff] at h ⊢; exact (planeCoords_norm y).trans_lt h
  have jetₑ (y : EPlane) (hy : y ∈ ball (0:EPlane) ra) : ContDiffAt ℝ 5 mₑ y ∧
      ∀ j ≤ 5, ‖iteratedFDeriv ℝ j mₑ y‖ ≤ Ca*M := by
    obtain ⟨a,c⟩ := jet _ (mem_ball_zero_iff.mp (pcn y hy))
    obtain ⟨a',c'⟩ := pull_jets (n := 5) a
    exact ⟨a',fun j hj => (c' j hj).trans (c j hj)⟩
  have mdom (R' : ℝ) (h0 : 0 < R') (h1 : R' ≤ 8*R) : MemScaledHolder (domain true R') 4 α R' mₑ ∧
      scaledHolderNorm (domain true R') 4 α R' mₑ ≤ 91*(Ca*M) :=
    jets_on (domain_unique true R') ha ha1 h0 (by linarith) CM0
      (fun x hx => by have := hx.2.1; linarith) jetₑ
  let H : EPlane → ℝ := fun y => mₑ y+σ*vₑ y
  have Hdom (R' : ℝ) (hR' : R' ∈ Icc (R/16) (8*R)) : MemScaledHolder (domain true R') 4 α R' H ∧
      scaledHolderNorm (domain true R') 4 α R' H ≤ E₀ := by
    have h0 : 0 < R' := (by positivity : 0 < R/16).trans_le hR'.1
    obtain ⟨a₁,a₂⟩ := mdom R' h0 hR'.2
    obtain ⟨c₁,c₂⟩ := hv R' hR'
    have U := domain_unique true R'
    have c₃ : MemScaledHolder (domain true R') 4 α R' (σ • vₑ) := c₁.const_smul U σ
    have c₄ : scaledHolderNorm (domain true R') 4 α R' (σ • vₑ) ≤ ε := by
      rw [scaledHolderNorm_smul _ U c₁,Real.norm_eq_abs,hσ,one_mul]; exact c₂
    refine ⟨a₁.add c₃ U,(scaledHolderNorm_add_le U a₁ c₃).trans ?_⟩
    refine (add_le_add (a₂.trans CME) c₄).trans (le_of_eq ?_)
    unfold E₀ D; ring
  let d : EPlane → EPlane := fun y => planeLift (X₀ (planeCoords y)-planeCoords y)
  let ν : EPlane → ℝ := fun y =>
    verticalFactor B₀ (planeCoords y)/verticalFactor (markBase W) (X₀ (planeCoords y))-1
  have yd (y : EPlane) : y+d y = planeLift (X₀ (planeCoords y)) := by
    simp only [d]; rw [map_sub,planeLift_coords]; abel
  have NE : N ≤ Ca*E₀ := NM.trans (mul_le_mul_of_nonneg_left ME hCa)
  have k1 : 2*(Cs*N) ≤ Kh*E₀ := by
    calc 2*(Cs*N) ≤ 2*(Cs*(Ca*E₀)) := by gcongr
      _ ≤ Kh*E₀ := by
        have : 0 ≤ 2*Cs*Ca^2*E₀ := by positivity
        unfold Kh; linarith
  have k2 : 2*(Cs*N^2) ≤ Kh*E₀^2 := by
    calc 2*(Cs*N^2) ≤ 2*(Cs*(Ca*E₀)^2) := by gcongr
      _ ≤ Kh*E₀^2 := by
        have : 0 ≤ 2*Cs*Ca*E₀^2 := by positivity
        unfold Kh; linarith
  have CsN : 0 ≤ Cs*N := by positivity
  obtain ⟨⟨V1,V2⟩,V3,V4⟩ := hs H ν d R E₀ hR (by linarith) hE₀.le (ER' t10)
    (by
      refine (planeLift_norm _).trans (le_trans ?_ k2)
      rw [map_zero,sub_zero]
      exact mul_le_mul_of_nonneg_left s0 (by norm_num))
    (fun y hy => by
      obtain ⟨a,c⟩ := sX _ (pcn y hy)
      obtain ⟨a',c'⟩ := lift_jets (n := 5) a
      exact ⟨a',fun j hj => (c' j hj).trans ((mul_le_mul_of_nonneg_left (c j hj) (by norm_num)).trans k1)⟩)
    (fun y hy => by
      obtain ⟨_,a,c⟩ := sν _ (pcn y hy)
      obtain ⟨a',c'⟩ := pull_jets (n := 5) a
      refine ⟨a',fun j hj => (c' j hj).trans ((c j hj).trans (le_trans ?_ k1))⟩
      change Cs*N ≤ _; linarith)
    (fun _ y hy h => by rw [yd,l0]; exact edge _ (pcn y hy) h) Hdom
  have eV : (fun y => (1+ν y)*H (y+d y)) = V := by
    funext y
    rw [yd]
    simp only [H,mₑ,vₑ,planeCoords_lift,V,movedScalar,ν]
    ring
  rw [eV] at V1 V2
  have eV' (y : EPlane) : (1+ν y)*H (y+d y) = V y := congrFun eV y
  simp only [eV'] at V3 V4
  -- the recentering of the annulus and of the middle graph
  let Bₑ : EPlane → ℝ := fun y => markBase W (planeCoords y)
  have o : (0:EPlane) ∈ disc true rb := ⟨by simpa,fun _ => le_rfl⟩
  have UD := disc_unique true rb
  have dₑ : HasFDerivAt mₑ ((fderiv ℝ m 0).comp planeCoords) 0 :=
    HasFDerivAt.comp (g := m) (f := planeCoords) 0 (by rw [map_zero]; exact dm0.hasFDerivAt)
      planeCoords.hasFDerivAt
  have dW : fderivWithin ℝ mₑ (disc true rb) 0 = (fderiv ℝ m 0).comp planeCoords :=
    dₑ.hasFDerivWithinAt.fderivWithin (UD 0 o)
  have pc0 : planeCoords (EuclideanSpace.single 0 1) = (1,0) := by
    change ((EuclideanSpace.single (0:Fin 2) (1:ℝ)) 0,(EuclideanSpace.single (0:Fin 2) (1:ℝ)) 1) = _
    simp
  have pc1 : planeCoords (EuclideanSpace.single 1 1) = (0,1) := by
    change ((EuclideanSpace.single (1:Fin 2) (1:ℝ)) 0,(EuclideanSpace.single (1:Fin 2) (1:ℝ)) 1) = _
    simp
  have cD : Convex ℝ (disc true rb) := by
    have : disc true rb = ball (0:EPlane) rb ∩ {x : EPlane | 0 ≤ x.ofLp 0} := by
      ext x; simp [disc]
    rw [this]
    refine (convex_ball _ _).inter (convex_halfSpace_ge ?_ 0)
    exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have inD (x : EPlane) (hx : x ∈ disc true rb) : x ∈ ball (0:EPlane) ra := by
    rw [mem_ball_zero_iff]; linarith [hx.1]
  have pow2 : (2:ℝ)^(1-α) ≤ 2 := by
    calc _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := Real.rpow_one _
  obtain ⟨n₁,n₂⟩ := scaled_holder_from_jets_unique_uniform (k := 4) (a := α) (r := 1) (B := Ca*M) (u := mₑ)
    cD UD ha ha1 one_pos CM0 (fun x hx y hy => by
      have := dist_triangle_right x y 0
      rw [dist_zero_right,dist_zero_right] at this
      linarith [hx.1,hy.1]) (fun x hx => (jetₑ x (inD x hx)).1.contDiffWithinAt) (fun j hj x hx => by
      obtain ⟨a,c⟩ := jetₑ x (inD x hx)
      rw [one_pow,one_mul,iteratedFDerivWithin_eq_iteratedFDeriv UD
        (a.of_le (by exact_mod_cast hj)) hx]
      exact c j hj)
  have n₃ : scaledHolderNorm (disc true rb) 4 α 1 mₑ ≤ E₀ := by
    refine n₂.trans (le_trans ?_ CMD)
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) CM0
  obtain ⟨B₂,_,_,_,_,onR⟩ := rec Bₑ mₑ E₀ (Bm.restrict rbm) hE₀ (E1.trans t11) n₁ n₃ (fun _ => by
    rw [dW,ContinuousLinearMap.comp_apply,pc0]; exact mx)
  let q := shiftIn true rb mₑ
  have q1 : q.1 = b := by change m (planeCoords 0) = b; rw [map_zero]; exact mb
  have q2 : q.2.ofLp 1 = p := by
    have g := congrArg (fun A : EPlane →L[ℝ] ℝ => A (EuclideanSpace.single 1 1))
      ((InnerProductSpace.toDual ℝ EPlane).apply_symm_apply (fderivWithin ℝ mₑ (disc true rb) 0))
    beta_reduce at g
    rw [InnerProductSpace.toDual_apply_apply,EuclideanSpace.inner_single_right,dW,
      ContinuousLinearMap.comp_apply,pc1,mp] at g
    simpa [q,shiftIn,gradL,dW] using g
  have z₁ := jets_on (U := domain true R) (f := fun _ => (0:ℝ)) (A := 0) (r := ra) (ρ := R)
    (domain_unique true R) ha ha1 hR R1 le_rfl (fun x hx => by have := hx.2.1; linarith)
    (fun y _ => ⟨contDiffAt_const,fun j _ => by simp⟩)
  obtain ⟨a₁,a₂⟩ := mdom R hR (by linarith)
  have DU := domain_unique true R
  have a₃ : MemScaledHolder (domain true R) 4 α R ((-1:ℝ) • mₑ) := a₁.const_smul DU (-1)
  have a₄ : scaledHolderNorm (domain true R) 4 α R ((-1:ℝ) • mₑ) ≤ E₀ := by
    rw [scaledHolderNorm_smul _ DU a₁,norm_neg,norm_one,one_mul]; exact a₂.trans CMD
  obtain ⟨_,w₀,⟨w01,w02⟩,h₀⟩ := onR (fun _ => 0) R hR (by linarith) (ER' t11) z₁.1
    (z₁.2.trans (by linarith))
  obtain ⟨_,w₁,⟨w11,w12⟩,h₁⟩ := onR ((-1:ℝ) • mₑ) R hR (by linarith) (ER' t11) a₃ a₄
  have bandn (x : EPlane) (hx : x ∈ band true R) : ‖planeCoords x‖ < T :=
    (planeCoords_norm x).trans_lt (by linarith [hx.2.1])
  have key (y : EPlane) (hy : y ∈ ring true R) :
      B₀ (planeCoords y)+mₑ y-G (planeCoords y) = w₁ y-w₀ y := by
    have yr : planeCoords y ∈ ball (0:Plane) r₂ :=
      sub₂ (pcn y (by rw [mem_ball_zero_iff]; linarith [hy.2.1]))
    -- the middle graph
    have eG : G (planeCoords y) = B₂ y+w₀ y := by
      obtain ⟨x,hx,_,un⟩ := h₀ y hy
      have e := (un x hx).mpr rfl
      have e' : stackMoved b p (markBase W) m (planeCoords x) = (planeCoords y,B₂ y+w₀ y) := by
        refine (stackMoved_iff b p q q1 q2 _ _ x y _).mpr ?_
        simpa only [add_zero] using e
      obtain ⟨g1,g2⟩ := hX y hy
      have e'' : middleSurface W (((b,p),(β,(w,ψ))),planeCoords x) = (planeCoords y,B₂ y+w₀ y) := e'
      have same := inj b p β w ψ (bT.trans_le t5) (pT.trans_le t5) (by linarith)
        (fun j => by linarith [hw j]) hψ (planeCoords x) (X (planeCoords y)) ((bandn x hx).trans_le t5)
        (by linarith) (by rw [e'',g2])
      rw [same,g2] at e''
      exact congrArg Prod.snd e''
    -- the annulus
    have eB : B₀ (planeCoords y) = B₂ y-mₑ y+w₁ y := by
      obtain ⟨x,hx,_,un⟩ := h₁ y hy
      have e := (un x hx).mpr rfl
      have e' : stackMoved b p (markBase W) (fun _ => 0) (planeCoords x) =
          (planeCoords y,B₂ y-mₑ y+w₁ y) := by
        refine (stackMoved_iff b p q q1 q2 _ _ x y _).mpr ?_
        have r1 : Bₑ x+mₑ x+((-1:ℝ) • mₑ) x = markBase W (planeCoords x)+0 := by
          simp [Bₑ]
        have r2 : B₂ y+((-1:ℝ) • mₑ) y+w₁ y = B₂ y-mₑ y+w₁ y := by simp; ring
        rw [r1,r2] at e
        exact e
      obtain ⟨g1,g2⟩ := g₀ _ yr
      have tr (z : Plane) : middleSurface (J := Fin 0) W (((b,p),(0,(0,0))),z) =
          stackMoved b p (markBase W) (fun _ => 0) z := by
        change stackMoved b p (markBase W) (fun y => middleHeight W ((0,(0,0)),y)) z = _
        congr 1
        funext y
        exact middleHeight_trivial 0 y
      have same := inj₀ b p 0 0 0 (bT.trans_le t8) (pT.trans_le t8) (by simpa) (fun j => j.elim0)
        (fun j => j.elim0) (planeCoords x) (X₀ (planeCoords y)) ((bandn x hx).trans_le t8)
        (g1.trans_le d2) (by rw [tr,tr,e',g2])
      rw [same,g2] at e'
      exact congrArg Prod.snd e'
    rw [eG,eB]; ring
  refine ⟨⟨V1,V2.trans ?_⟩,?_⟩
  · have : 0 ≤ (2*Cr+Ch)*D^2*ε := by positivity
    have h₂ : 0 ≤ Cs*Ca*ε := by positivity
    unfold E₀; linarith
  have RU := ring_unique true hR
  have w03 : MemScaledHolder (ring true R) 2 α R ((-1:ℝ) • w₀) := w01.const_smul RU (-1)
  have w04 : scaledHolderNorm (ring true R) 2 α R ((-1:ℝ) • w₀) ≤ Cr*E₀^2 := by
    rw [scaledHolderNorm_smul _ RU w01,norm_neg,norm_one,one_mul]; exact w02
  have w1 : MemScaledHolder (ring true R) 2 α R w₁ := w11
  have w2 : scaledHolderNorm (ring true R) 2 α R w₁ ≤ Cr*E₀^2 := w12
  have s1 := w1.add w03 RU
  have s2 := (scaledHolderNorm_add_le RU w1 w03).trans (add_le_add w2 w04)
  have s3 := s1.add V3 RU
  have s4 := (scaledHolderNorm_add_le RU s1 V3).trans (add_le_add s2 V4)
  have e : EqOn (fun y => w₁ y+((-1:ℝ) • w₀) y+(V y-H y))
      (fun y => B₀ (planeCoords y)+V y-(G (planeCoords y)+σ*v (planeCoords y))) (ring true R) := by
    intro y hy
    have k := key y hy
    simp only [Pi.smul_apply,smul_eq_mul,H,vₑ]
    linarith
  refine ⟨s3.congr e,(norm_congr e s4).trans ?_⟩
  have : 0 ≤ Ch*D*ε^2 := by positivity
  have h₂ : 0 ≤ Cs*Ca*ε^2 := by positivity
  unfold E₀
  linarith only [this,h₂]

end SteklovLean.Realization.Finite.InitialError
