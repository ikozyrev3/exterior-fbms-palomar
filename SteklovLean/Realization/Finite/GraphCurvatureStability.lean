module

public import SteklovLean.Realization.Finite.BridgeTailCurvature

@[expose] public section

/-!
# The normalized curvature is Lipschitz in the height

On a ring of radius `R` a change of the graph by a function of scaled `C^{4,α}` size `δ ≤ R` changes
the normalized curvature `R² H` by at most `C δ` in `C^{0,α}`. The constant depends only on the scaled
slope bound of the graph. This is the estimate used on the matching annuli of the pregluing, at full
and at half centres.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
set_option maxHeartbeats 1000000

section Algebra
variable {ι P : Type*} [PseudoMetricSpace P] {T : ι → Set P} {α : ℝ}

/-- The difference of the normalized operators at the jets `x + ε y` and `x` has the factor `ε`. -/
theorem operator_stability (half : Bool) {R ε : ι → ℝ} {x y : ι → P → J} {z : ι → P → ℂ}
    (hR : Bd T α fun i _ => R i) (hε : Bd T α fun i _ => ε i) (hx : BdJ T α x) (hy : BdJ T α y)
    (hxo : Bd T α fun i u => (x i u).o) (hyo : Bd T α fun i u => (y i u).o)
    (h₁ : Bd T α fun i u => (z i u).re) (h₂ : Bd T α fun i u => (z i u).im) :
    ∃ G : ι → P → ℝ, Bd T α G ∧ ∀ i, ∀ u ∈ T i,
      op half (R i) (z i u) (J.comb 1 (x i u) (ε i) (y i u))/
          Real.sqrt (J.comb 1 (x i u) (ε i) (y i u)).D-
        op half (R i) (z i u) (x i u)/Real.sqrt (x i u).D = ε i*G i u := by
  let v := fun i u => J.comb 1 (x i u) (ε i) (y i u)
  have hv : BdJ T α v := BdJ.comb (.const 1) hε hx hy
  have w (Y : ι → P → J) (i) (u) : 1 ≤ Real.sqrt (Y i u).D := Real.one_le_sqrt.mpr (J.D_one _)
  have hsv := hv.D.sqrt fun _ _ _ => J.D_one _
  have hsx := hx.D.sqrt fun _ _ _ => J.D_one _
  have hiv := hsv.inv fun i u _ => w v i u
  have hix := hsx.inv fun i u _ => w x i u
  have hsum := (hsv.add hsx).inv fun i u _ => by
    have := w v i u
    have := w x i u
    linarith
  have hDv := hv.Dinv
  have hDx := hx.Dinv
  have hEv := hv.E
  have hEx := hx.E
  have hcx := hx.cub
  have hly := hy.lap
  obtain ⟨xp,xs,xA,xB,xC⟩ := id hx
  obtain ⟨yp,ys,yA,yB,yC⟩ := id hy
  obtain ⟨vp,vs,_,_,_⟩ := id hv
  let d := fun i u => 2*((x i u).p*(y i u).p+(x i u).s*(y i u).s)+
    ε i*((y i u).p*(y i u).p+(y i u).s*(y i u).s)
  have hd : Bd T α d := by unfold d; bd
  let c := fun i u => (y i u).A*(v i u).p^2+(x i u).A*(2*((x i u).p*(y i u).p)+ε i*(y i u).p^2)+
    2*((y i u).B*((v i u).p*(v i u).s)+
      (x i u).B*((x i u).p*(y i u).s+(y i u).p*(x i u).s+ε i*((y i u).p*(y i u).s)))+
    ((y i u).C*(v i u).s^2+(x i u).C*(2*((x i u).s*(y i u).s)+ε i*(y i u).s^2))
  have hc : Bd T α c := by unfold c; bd
  let e := fun i u => (y i u).lap-c i u*(v i u).D⁻¹+(x i u).cub*(d i u*((v i u).D⁻¹*(x i u).D⁻¹))
  have he : Bd T α e := by unfold e; bd
  let σ := fun i u => -(d i u*((Real.sqrt (v i u).D+Real.sqrt (x i u).D)⁻¹*
    ((Real.sqrt (v i u).D)⁻¹*(Real.sqrt (x i u).D)⁻¹)))
  have hσ : Bd T α σ := by unfold σ; bd
  have eE (i) (u) : (v i u).E-(x i u).E = ε i*e i u := by
    have a₁ := J.D_ne (v i u)
    have a₂ := J.D_ne (x i u)
    have b₁ : (v i u).D = (x i u).D+ε i*d i u := by simp only [v,J.comb,J.D,d]; ring
    have b₂ : (v i u).cub = (x i u).cub+ε i*c i u := by simp only [v,J.comb,J.cub,c]; ring
    have b₃ : (v i u).lap = (x i u).lap+ε i*(y i u).lap := by simp only [v,J.comb,J.lap]; ring
    have b₄ : (v i u).D⁻¹-(x i u).D⁻¹ = -(ε i*d i u*((v i u).D⁻¹*(x i u).D⁻¹)) := by
      have : ε i*d i u = (v i u).D-(x i u).D := by linarith
      rw [this]
      field_simp
      ring
    unfold J.E J.N
    simp only [e]
    rw [b₂,b₃]
    linear_combination -(x i u).cub*b₄
  have eσ (i) (u) : (Real.sqrt (v i u).D)⁻¹-(Real.sqrt (x i u).D)⁻¹ = ε i*σ i u := by
    have a₁ := w v i u
    have a₂ := w x i u
    have b₁ : (v i u).D = (x i u).D+ε i*d i u := by simp only [v,J.comb,J.D,d]; ring
    have q₁ := Real.sq_sqrt (show 0 ≤ (v i u).D by linarith [J.D_one (v i u)])
    have q₂ := Real.sq_sqrt (show 0 ≤ (x i u).D by linarith [J.D_one (x i u)])
    have : ε i*d i u = Real.sqrt (v i u).D^2-Real.sqrt (x i u).D^2 := by linarith
    simp only [σ]
    rw [mul_neg,← mul_assoc,this]
    generalize Real.sqrt (v i u).D = s at *
    generalize Real.sqrt (x i u).D = t at *
    have : 0 < s := by linarith
    have : 0 < t := by linarith
    field_simp
    ring
  cases half
  · refine ⟨fun i u => e i u*(Real.sqrt (v i u).D)⁻¹+(x i u).E*σ i u,by bd,fun i u _ => ?_⟩
    simp only [op,Bool.false_eq_true,ite_false]
    change (v i u).E/Real.sqrt (v i u).D-_ = _
    rw [div_eq_mul_inv,div_eq_mul_inv]
    linear_combination (Real.sqrt (v i u).D)⁻¹*eE i u+(x i u).E*eσ i u
  · let k := fun i u => R i^2*(2*((x i u).o*(y i u).o)+ε i*(y i u).o^2)*(1/4)
    have hk : Bd T α k := by unfold k; bd
    let C := fun i u => 1-R i*(z i u).re+R i^2*((z i u).re^2+(z i u).im^2+(x i u).o^2)*(1/4)
    have hC : Bd T α C := by unfold C; bd
    let S := fun i u => C i u*(x i u).E+
      R i*(R i*(x i u).o+(2-R i*(z i u).re)*(x i u).p-R i*(z i u).im*(x i u).s)
    have hS : Bd T α S := by unfold S; bd
    let g := fun i u => k i u*(v i u).E+C i u*e i u+
      R i*(R i*(y i u).o+(2-R i*(z i u).re)*(y i u).p-R i*(z i u).im*(y i u).s)
    have hg : Bd T α g := by unfold g; bd
    refine ⟨fun i u => g i u*(Real.sqrt (v i u).D)⁻¹+S i u*σ i u,by bd,fun i u _ => ?_⟩
    simp only [op,ite_true]
    have t₁ : halfOp (R i) (z i u).re (z i u).im (x i u) = S i u := by
      simp only [halfOp,chartDen,S,C]; ring
    have t₂ : halfOp (R i) (z i u).re (z i u).im (v i u) = S i u+ε i*g i u := by
      have o : (v i u).o = (x i u).o+ε i*(y i u).o := by simp [v,J.comb]
      have p : (v i u).p = (x i u).p+ε i*(y i u).p := by simp [v,J.comb]
      have s : (v i u).s = (x i u).s+ε i*(y i u).s := by simp [v,J.comb]
      have E' := eE i u
      simp only [halfOp,chartDen,g,k]
      rw [o,p,s]
      generalize (v i u).E = V at *
      simp only [S,C]
      linear_combination
        (1-R i*(z i u).re+R i^2*((z i u).re^2+(z i u).im^2+(x i u).o^2)*(1/4))*E'
    change halfOp (R i) (z i u).re (z i u).im (v i u)/Real.sqrt (v i u).D-_ = _
    rw [t₁,t₂,div_eq_mul_inv,div_eq_mul_inv]
    linear_combination S i u*eσ i u
end Algebra

section Ring
theorem ringP_open (half : Bool) {R : ℝ} (hR : 0 < R) : IsOpen (ringP half R) := by
  have e : ringP half R = (fun x : ℂ => R⁻¹ • x) ⁻¹' ringT half := by
    ext x
    rw [mem_preimage,← ringP_smul hR,smul_inv_smul₀ hR.ne']
  rw [e]; exact (ringT_open half).preimage (continuous_const_smul _)

theorem scaled_dist {R : ℝ} (hR : 0 < R) (u v : ℂ) : dist (R • u) (R • v)/R = dist u v := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hR,← dist_eq_norm]
  field_simp

/-- Graph points of small height over a small ring lie in the regular part of the sphere chart. -/
theorem graph_point_small {half : Bool} {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (h : R*(A+1) ≤ 1/32) {g : ℂ → ℝ} {u : ℂ} (hu : u ∈ ringT half) (hg : |R⁻¹*g (R • u)| ≤ A) :
    ‖horizontalEndGraphPoint g (R • u)‖ < 1/4 := by
  have n : ‖horizontalEndGraphPoint g (R • u)‖^2 = ‖R • u‖^2+(g (R • u))^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Complex.sq_norm,Complex.normSq_apply]
    simp [horizontalEndGraphPoint,Fin.sum_univ_succ]; ring
  have b₁ : |g (R • u)| ≤ 1/32 := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hR),inv_mul_le_iff₀ hR] at hg
    nlinarith
  have b₂ : ‖R • u‖ ≤ 1/8 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    nlinarith [hu.2.1,norm_nonneg u]
  have b₃ := sq_le_sq' (by linarith [(abs_le.mp b₁).1]) (abs_le.mp b₁).2
  have b₄ := pow_le_pow_left₀ (norm_nonneg _) b₂ 2
  by_contra! hc
  nlinarith

/-- A coordinate function is uniformly bounded with uniform Hölder quotient on the unit ring. -/
theorem coord_bd {ι : Type*} (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (l : ℂ → ℝ)
    (h₁ : ∀ x, |l x| ≤ ‖x‖) (h₂ : ∀ x y, l x-l y = l (x-y)) :
    Bd (fun _ : ι => ringT half) α fun _ x => l x := by
  refine ⟨8,by norm_num,fun _ x hx => ⟨(h₁ x).trans (by linarith [hx.2.1]),fun y hy => ?_⟩⟩
  rw [h₂]
  refine (h₁ _).trans ?_
  rw [← dist_eq_norm]
  have s8 : dist x y ≤ 8 := by
    rw [dist_eq_norm]; linarith [norm_sub_le x y,hx.2.1,hy.2.1]
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with z | pos
  · rw [← z,Real.zero_rpow ha.ne',mul_zero]
  · have e : dist x y = dist x y^(1-α)*dist x y^α := by rw [← Real.rpow_add pos]; simp
    have u : dist x y^(1-α) ≤ 8 := by
      refine (Real.rpow_le_rpow pos.le s8 (by linarith)).trans ?_
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans (Real.rpow_one 8).le
    calc dist x y = dist x y^(1-α)*dist x y^α := e
      _ ≤ 8*dist x y^α := mul_le_mul_of_nonneg_right u (by positivity)
end Ring

/-- A normalized graph and a normalized perturbation on the unit ring. -/
structure PairData (m : ℕ) (half : Bool) (α M : ℝ) where
  R : ℝ
  ε : ℝ
  g : ℂ → ℝ
  h : ℂ → ℝ
  R_pos : 0 < R
  R_le : R ≤ 1
  ε_pos : 0 < ε
  ε_le : ε ≤ 1
  mem_g : MemScaledHolder (matchingRing half 1) 4 α 1 g
  norm_g : scaledHolderNorm (matchingRing half 1) 4 α 1 g ≤ M
  mem_h : MemScaledHolder (matchingRing half 1) (m+2) α 1 h
  norm_h : scaledHolderNorm (matchingRing half 1) (m+2) α 1 h ≤ M

/-- **Stability of the normalized curvature.** If `f` has scaled size at most `M R` and `w` scaled size
at most `δ ≤ R` on the ring of radius `R ≤ r₀`, then `R² H` changes by at most `C δ`. -/
theorem curvature_stability_order (m : ℕ) (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) {M : ℝ} (hM : 1 ≤ M) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∀ (R δ : ℝ) (f w : ℂ → ℝ), 0 < R → R ≤ r₀ → 0 < δ → δ ≤ R →
      ContDiffOn ℝ ∞ f (ringP half R) → ContDiffOn ℝ ∞ w (ringP half R) →
      MemScaledHolder (matchingRing half R) 4 α R f →
      scaledHolderNorm (matchingRing half R) 4 α R f ≤ M*R →
      MemScaledHolder (matchingRing half R) (m+2) α R w →
      scaledHolderNorm (matchingRing half R) (m+2) α R w ≤ δ →
      RingBound half α R (C*δ)
        (fun x => R^2*graphCurv half (fun y => f y+w y) x-R^2*graphCurv half f x) := by
  let ι := PairData m half α M
  let T := fun _ : ι => ringT half
  obtain ⟨jg,og,cg⟩ := ring_jets half (fun i : ι => i.mem_g) (fun i => i.norm_g)
  obtain ⟨jh,oh,ch⟩ := ring_jets_order m half (fun i : ι => i.mem_h) (fun i => i.norm_h)
  have bR : Bd T α fun i _ => i.R := Bd.param (C := 1) fun i => by
    rw [abs_of_pos i.R_pos]; exact i.R_le
  have bε : Bd T α fun i _ => i.ε := Bd.param (C := 1) fun i => by
    rw [abs_of_pos i.ε_pos]; exact i.ε_le
  obtain ⟨G,⟨C,hC,bG⟩,eG⟩ := operator_stability half (z := fun _ u => u) bR bε jg jh og oh
    (coord_bd half ha ha1 _ Complex.abs_re_le_norm fun _ _ => rfl)
    (coord_bd half ha ha1 _ Complex.abs_im_le_norm fun _ _ => rfl)
  obtain ⟨A,hA,a⟩ := og
  obtain ⟨B,hB,b⟩ := oh
  let r₀ := 1/(32*(A+B+1))
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have r₁ : r₀ ≤ 1/32 := by
    unfold r₀
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨r₀,C,hr₀,hC,?_⟩
  intro R δ f w hR hRr hδ hδR sf sw mf nf mw nw
  have R1 : R*(A+B+1) ≤ 1/32 := by
    have := (le_div_iff₀ (by positivity : 0 < 32*(A+B+1))).mp hRr
    linarith
  obtain ⟨m₁,n₁⟩ := error_ring half (L := M) hR (Real.sqrt_pos.mpr hR) mf
    (by rwa [Real.sq_sqrt hR.le])
  obtain ⟨m₂,n₂⟩ := error_ring_order (m+2) half (L := M) hR (Real.sqrt_pos.mpr hδ) mw
    (by rw [Real.sq_sqrt hδ.le]; exact nw.trans (le_mul_of_one_le_left hδ.le hM))
  rw [Real.sq_sqrt hR.le] at m₁ n₁
  rw [Real.sq_sqrt hδ.le] at m₂ n₂
  let i : ι :=
    { R := R, ε := δ/R, g := fun y => R⁻¹*f (R • y), h := fun y => δ⁻¹*w (R • y)
      R_pos := hR, R_le := by linarith, ε_pos := div_pos hδ hR
      ε_le := (div_le_one hR).mpr hδR
      mem_g := m₁, norm_g := n₁, mem_h := m₂, norm_h := n₂ }
  have open_ring := ringP_open half hR
  have small (g : ℂ → ℝ) (u : ℂ) (hu : u ∈ ringT half) (hg : |R⁻¹*g (R • u)| ≤ A+B) :
      half = true → ‖horizontalEndGraphPoint g (R • u)‖ < 1/4 :=
    fun _ => graph_point_small hR (by positivity) R1 hu hg
  have hsum (y : ℂ) : R⁻¹*(f (R • y)+w (R • y)) = 1*i.g y+i.ε*i.h y := by
    change _ = 1*(R⁻¹*f (R • y))+δ/R*(δ⁻¹*w (R • y))
    field_simp
  have cf (u) (hu : u ∈ ringT half) : R^2*graphCurv half f (R • u) = curv half R i.g u :=
    curv_scale half open_ring sf hR ((ringP_smul hR u).mpr hu) (small _ u hu
      ((a i u hu).1.trans (by linarith)))
  have cv (u) (hu : u ∈ ringT half) : R^2*graphCurv half (fun y => f y+w y) (R • u) =
      R*op half R u (J.comb 1 (jetOf i.g u) i.ε (jetOf i.h u))/
        Real.sqrt (J.comb 1 (jetOf i.g u) i.ε (jetOf i.h u)).D := by
    rw [curv_scale half open_ring (sf.add sw) hR ((ringP_smul hR u).mpr hu) (small _ u hu ?_)]
    · have e : (fun y => R⁻¹*(f (R • y)+w (R • y))) = fun y => 1*i.g y+i.ε*i.h y := funext hsum
      change curv half R (fun y => R⁻¹*(f (R • y)+w (R • y))) u = _
      rw [e]
      unfold curv
      rw [jetOf_comb ((cg i u hu).of_le (by norm_num)) ((ch i u hu).of_le (by exact_mod_cast Nat.le_add_left 2 m))]
    · change |R⁻¹*(f (R • u)+w (R • u))| ≤ _
      rw [hsum,one_mul]
      refine (abs_add_le _ _).trans (add_le_add (a i u hu).1 ?_)
      rw [abs_mul,abs_of_pos i.ε_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) i.ε_le).trans (b i u hu).1
  have key (u) (hu : u ∈ ringT half) :
      R^2*graphCurv half (fun y => f y+w y) (R • u)-R^2*graphCurv half f (R • u) = δ*G i u := by
    have g := eG i u hu
    change op half R u (J.comb 1 (jetOf i.g u) (δ/R) (jetOf i.h u))/_-
      op half R u (jetOf i.g u)/_ = δ/R*G i u at g
    rw [cv u hu,cf u hu]
    unfold curv
    change R*op half R u (J.comb 1 (jetOf i.g u) (δ/R) (jetOf i.h u))/
      Real.sqrt (J.comb 1 (jetOf i.g u) (δ/R) (jetOf i.h u)).D-_ = _
    rw [mul_div_assoc,mul_div_assoc,← mul_sub,g]
    field_simp
  intro x hx
  obtain ⟨u,rfl⟩ : ∃ u : ℂ, R • u = x := ⟨R⁻¹ • x,smul_inv_smul₀ hR.ne' x⟩
  have hu := (ringP_smul hR u).mp hx
  obtain ⟨r₁,r₂⟩ := bG i u hu
  dsimp only
  refine ⟨?_,fun y hy => ?_⟩
  · rw [key u hu,abs_mul,abs_of_pos hδ,mul_comm C]
    exact mul_le_mul_of_nonneg_left r₁ hδ.le
  obtain ⟨v,rfl⟩ : ∃ v : ℂ, R • v = y := ⟨R⁻¹ • y,smul_inv_smul₀ hR.ne' y⟩
  have hv := (ringP_smul hR v).mp hy
  rw [scaled_dist hR,key u hu,key v hv,← mul_sub,abs_mul,abs_of_pos hδ]
  exact (mul_le_mul_of_nonneg_left (r₂ v hv) hδ.le).trans (le_of_eq (by ring))

/-- **Stability of the normalized curvature.** If `f` has scaled size at most `M R` and `w` scaled size
at most `δ ≤ R` on the ring of radius `R ≤ r₀`, then `R² H` changes by at most `C δ`. -/
theorem curvature_stability (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) {M : ℝ} (hM : 1 ≤ M) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∀ (R δ : ℝ) (f w : ℂ → ℝ), 0 < R → R ≤ r₀ → 0 < δ → δ ≤ R →
      ContDiffOn ℝ ∞ f (ringP half R) → ContDiffOn ℝ ∞ w (ringP half R) →
      MemScaledHolder (matchingRing half R) 4 α R f →
      scaledHolderNorm (matchingRing half R) 4 α R f ≤ M*R →
      MemScaledHolder (matchingRing half R) 4 α R w →
      scaledHolderNorm (matchingRing half R) 4 α R w ≤ δ →
      RingBound half α R (C*δ)
        (fun x => R^2*graphCurv half (fun y => f y+w y) x-R^2*graphCurv half f x) :=
  curvature_stability_order 2 half ha ha1 hM

/-- The bound for `R² H` is inherited by a graph at scaled distance `δ`. -/
theorem ringBound_of_stability {half : Bool} {α R A B : ℝ} {F G : ℂ → ℝ}
    (h₁ : RingBound half α R A F) (h₂ : RingBound half α R B (fun x => G x-F x)) :
    RingBound half α R (A+B) G := by
  intro x hx
  obtain ⟨a₁,a₂⟩ := h₁ x hx
  obtain ⟨b₁,b₂⟩ := h₂ x hx
  refine ⟨?_,fun y hy => ?_⟩
  · have := abs_add_le (F x) (G x-F x)
    rw [add_sub_cancel] at this
    linarith
  · have := abs_add_le (F x-F y) (G x-F x-(G y-F y))
    rw [show F x-F y+(G x-F x-(G y-F y)) = G x-G y by ring] at this
    rw [add_mul]
    linarith [a₂ y hy,b₂ y hy]

end SteklovLean.Realization.Finite.BridgeTail
