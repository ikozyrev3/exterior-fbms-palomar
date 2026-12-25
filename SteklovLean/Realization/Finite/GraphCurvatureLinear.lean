module

public import SteklovLean.Realization.Finite.GraphCurvatureStability

@[expose] public section

/-!
# Adding a linear function to a graph

The force profile adds the linear height `β·x` to the tails of a bridge. This height is harmonic, so
its effect on the normalized curvature is smaller than its size: on the ring of radius `R`, if the slope
of the graph is of size `μ` and `R |D² f|` too, then `R² H` changes by at most `C |β| (R² + R μ²)`.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
set_option maxHeartbeats 1000000

/-- The jet `x`, with derivative part `μ x'`, plus the jet of a linear function. -/
def linJet (μ o : ℝ) (x : J) (ε l p s : ℝ) : J :=
  ⟨o+ε*l,μ*x.p+ε*p,μ*x.s+ε*s,μ*x.A,μ*x.B,μ*x.C⟩

section Algebra
variable {ι P : Type*} [PseudoMetricSpace P] {T : ι → Set P} {α : ℝ}

theorem operator_linear (half : Bool) {R μ ν ε : ι → ℝ} {x : ι → P → J} {z : ι → P → ℂ}
    {o l p s : ι → P → ℝ} (hR : Bd T α fun i _ => R i) (hμ : Bd T α fun i _ => μ i)
    (hν : Bd T α fun i _ => ν i) (eν : ∀ i, ε i = μ i*ν i)
    (hx : BdJ T α x) (ho : Bd T α o) (hl : Bd T α l) (hp : Bd T α p) (hs : Bd T α s)
    (h₁ : Bd T α fun i u => (z i u).re) (h₂ : Bd T α fun i u => (z i u).im) :
    ∃ G H : ι → P → ℝ, Bd T α G ∧ Bd T α H ∧ ∀ i, ∀ u ∈ T i,
      op half (R i) (z i u) (linJet (μ i) (o i u) (x i u) (ε i) (l i u) (p i u) (s i u))/
          Real.sqrt (linJet (μ i) (o i u) (x i u) (ε i) (l i u) (p i u) (s i u)).D-
        op half (R i) (z i u) (linJet (μ i) (o i u) (x i u) 0 0 0 0)/
          Real.sqrt (linJet (μ i) (o i u) (x i u) 0 0 0 0).D =
        ε i*(R i*G i u+μ i^2*H i u) := by
  let v := fun i u => linJet (μ i) (o i u) (x i u) (ε i) (l i u) (p i u) (s i u)
  let w := fun i u => linJet (μ i) (o i u) (x i u) 0 0 0 0
  have hε : Bd T α fun i _ => ε i := by simp only [eν]; exact hμ.mul hν
  obtain ⟨xp,xs,xA,xB,xC⟩ := id hx
  have hv : BdJ T α v := by constructor <;> simp only [v,linJet] <;> bd
  have hw : BdJ T α w := by constructor <;> simp only [w,linJet] <;> bd
  have one (Y : ι → P → J) (i) (u) : 1 ≤ Real.sqrt (Y i u).D := Real.one_le_sqrt.mpr (J.D_one _)
  have hsv := hv.D.sqrt fun _ _ _ => J.D_one _
  have hsw := hw.D.sqrt fun _ _ _ => J.D_one _
  have hiv := hsv.inv fun i u _ => one v i u
  have hiw := hsw.inv fun i u _ => one w i u
  have hsum := (hsv.add hsw).inv fun i u _ => by
    have := one v i u
    have := one w i u
    linarith
  have hDv := hv.Dinv
  have hDw := hw.Dinv
  have hEv := hv.E
  have hEw := hw.E
  -- the change of the area factor
  let d := fun i u => 2*((x i u).p*p i u+(x i u).s*s i u)+ν i*(p i u^2+s i u^2)
  have hd : Bd T α d := by unfold d; bd
  have eD (i u) : (v i u).D = (w i u).D+ε i*μ i*d i u := by
    simp only [v,w,linJet,J.D,d,eν]; ring
  -- the change of the cubic term
  let c := fun i u => (x i u).A*(2*((x i u).p*p i u)+ν i*p i u^2)+
    2*((x i u).B*((x i u).p*s i u+p i u*(x i u).s+ν i*(p i u*s i u)))+
    (x i u).C*(2*((x i u).s*s i u)+ν i*s i u^2)
  have hc : Bd T α c := by unfold c; bd
  have ec (i u) : (v i u).cub = (w i u).cub+ε i*μ i^2*c i u := by
    simp only [v,w,linJet,J.cub,c,eν]; ring
  -- the cubic term and the trace of the graph
  let c₀ := fun i u => (x i u).cub
  have hc₀ : Bd T α c₀ := hx.cub
  have ec₀ (i u) : (w i u).cub = μ i^3*c₀ i u := by
    simp only [w,linJet,J.cub,c₀]; ring
  let e₀ := fun i u => (x i u).lap-μ i^2*c₀ i u*(w i u).D⁻¹
  have hlap := hx.lap
  have he₀ : Bd T α e₀ := by unfold e₀; bd
  have eE₀ (i u) : (w i u).E = μ i*e₀ i u := by
    unfold J.E J.N
    rw [ec₀]
    simp only [e₀,w,linJet,J.lap]; ring
  let e := fun i u => -(c i u*(v i u).D⁻¹)+μ i^2*c₀ i u*(d i u*((v i u).D⁻¹*(w i u).D⁻¹))
  have he : Bd T α e := by unfold e; bd
  have eE (i u) : (v i u).E-(w i u).E = ε i*μ i^2*e i u := by
    have a₁ := J.D_ne (v i u)
    have a₂ := J.D_ne (w i u)
    have b₃ : (v i u).lap = (w i u).lap := by simp only [v,w,linJet,J.lap]
    have b₄ : (v i u).D⁻¹-(w i u).D⁻¹ = -(ε i*μ i*d i u*((v i u).D⁻¹*(w i u).D⁻¹)) := by
      have : ε i*μ i*d i u = (v i u).D-(w i u).D := by linarith [eD i u]
      rw [this]
      field_simp
      ring
    unfold J.E J.N
    rw [ec,b₃,ec₀]
    simp only [e]
    linear_combination -(μ i^3*c₀ i u)*b₄
  let σ := fun i u => -(d i u*((Real.sqrt (v i u).D+Real.sqrt (w i u).D)⁻¹*
    ((Real.sqrt (v i u).D)⁻¹*(Real.sqrt (w i u).D)⁻¹)))
  have hσ : Bd T α σ := by unfold σ; bd
  have eσ (i u) : (Real.sqrt (v i u).D)⁻¹-(Real.sqrt (w i u).D)⁻¹ = ε i*μ i*σ i u := by
    have a₁ := one v i u
    have a₂ := one w i u
    have q₁ := Real.sq_sqrt (show 0 ≤ (v i u).D by linarith [J.D_one (v i u)])
    have q₂ := Real.sq_sqrt (show 0 ≤ (w i u).D by linarith [J.D_one (w i u)])
    have : ε i*μ i*d i u = Real.sqrt (v i u).D^2-Real.sqrt (w i u).D^2 := by linarith [eD i u]
    simp only [σ]
    rw [mul_neg,← mul_assoc,this]
    generalize Real.sqrt (v i u).D = a at *
    generalize Real.sqrt (w i u).D = b at *
    have : 0 < a := by linarith
    have : 0 < b := by linarith
    field_simp
    ring
  cases half
  · refine ⟨fun _ _ => 0,fun i u => e i u*(Real.sqrt (v i u).D)⁻¹+e₀ i u*σ i u,.const 0,by bd,
      fun i u _ => ?_⟩
    simp only [op,Bool.false_eq_true,ite_false]
    change (v i u).E/Real.sqrt (v i u).D-(w i u).E/Real.sqrt (w i u).D = _
    have E₁ := eE i u
    have E₂ := eE₀ i u
    have E₃ := eσ i u
    rw [div_eq_mul_inv,div_eq_mul_inv]
    linear_combination (Real.sqrt (v i u).D)⁻¹*E₁+(w i u).E*E₃+ε i*μ i*σ i u*E₂
  · let k := fun i u => R i*(2*(o i u*l i u)+ε i*l i u^2)*(1/4)
    have hk : Bd T α k := by unfold k; bd
    let C := fun i u => 1-R i*(z i u).re+R i^2*((z i u).re^2+(z i u).im^2+o i u^2)*(1/4)
    have hC : Bd T α C := by unfold C; bd
    let S := fun i u => R i*o i u+(2-R i*(z i u).re)*(μ i*(x i u).p)-R i*(z i u).im*(μ i*(x i u).s)
    have hS : Bd T α S := by unfold S; bd
    let m := fun i u => R i*l i u+(2-R i*(z i u).re)*p i u-R i*(z i u).im*s i u
    have hm : Bd T α m := by unfold m; bd
    refine ⟨fun i u => (k i u*(v i u).E+m i u)*(Real.sqrt (v i u).D)⁻¹+μ i*(S i u*σ i u),
      fun i u => C i u*(e i u*(Real.sqrt (v i u).D)⁻¹+e₀ i u*σ i u),by bd,by bd,fun i u _ => ?_⟩
    simp only [op,ite_true]
    have t₁ : halfOp (R i) (z i u).re (z i u).im (w i u) = C i u*(w i u).E+R i*S i u := by
      simp only [halfOp,chartDen,S,C,w,linJet]; ring
    have t₂ : halfOp (R i) (z i u).re (z i u).im (v i u) =
        C i u*(v i u).E+R i*S i u+ε i*R i*(k i u*(v i u).E+m i u) := by
      simp only [halfOp,chartDen,S,C,k,m]
      have o' : (v i u).o = o i u+ε i*l i u := rfl
      have p' : (v i u).p = μ i*(x i u).p+ε i*p i u := rfl
      have s' : (v i u).s = μ i*(x i u).s+ε i*s i u := rfl
      rw [o',p',s']
      ring
    change halfOp (R i) (z i u).re (z i u).im (v i u)/Real.sqrt (v i u).D-
      halfOp (R i) (z i u).re (z i u).im (w i u)/Real.sqrt (w i u).D = _
    have E₁ := eE i u
    have E₂ := eE₀ i u
    have E₃ := eσ i u
    rw [t₁,t₂,div_eq_mul_inv,div_eq_mul_inv]
    linear_combination C i u*(Real.sqrt (v i u).D)⁻¹*E₁+(C i u*(w i u).E+R i*S i u)*E₃+
      C i u*ε i*μ i*σ i u*E₂
end Algebra

/-- The jet of a linear function. -/
theorem jetOf_linear (p s : ℝ) (u : ℂ) :
    jetOf (fun y => p*y.re+s*y.im) u = ⟨p*u.re+s*u.im,p,s,0,0,0⟩ := by
  let L : ℂ →L[ℝ] ℝ := p • Complex.reCLM+s • Complex.imCLM
  have e : (fun y : ℂ => p*y.re+s*y.im) = L := by ext y; simp [L]
  have f₁ : fderiv ℝ (L : ℂ → ℝ) = fun _ => L := funext fun y => L.fderiv
  have l₁ : L 1 = p := by simp [L]
  have l₂ : L Complex.I = s := by simp [L]
  have l₃ : L u = p*u.re+s*u.im := by simp [L]
  rw [e]
  clear_value L
  simp [jetOf,f₁,l₁,l₂,l₃]

/-- A normalized graph with slope at most `μ` and a linear function on the unit ring. -/
structure LinData (half : Bool) (α M : ℝ) where
  R : ℝ
  μ : ℝ
  ν : ℝ
  p : ℝ
  s : ℝ
  g : ℂ → ℝ
  R_pos : 0 < R
  R_le : R ≤ 1
  μ_pos : 0 < μ
  μ_le : μ ≤ 1
  ν_nonneg : 0 ≤ ν
  ν_le : ν ≤ 1
  p_le : |p| ≤ 1
  s_le : |s| ≤ 1
  mem_g : MemScaledHolder (matchingRing half 1) 4 α 1 g
  norm_g : scaledHolderNorm (matchingRing half 1) 4 α 1 g ≤ M

/-- **Linear heights.** If `f` has scaled size at most `M μ R` on the ring of radius `R ≤ r₀` and
`|b|+|c| ≤ μ ≤ 1`, then adding `b x₁ + c x₂` changes `R² H` by at most `C (|b|+|c|) (R² + R μ²)`. -/
theorem curvature_linear (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (M : ℝ) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∀ (R μ b c : ℝ) (f : ℂ → ℝ), 0 < R → R ≤ r₀ → 0 < μ → μ ≤ 1 →
      |b|+|c| ≤ μ → ContDiffOn ℝ ∞ f (ringP half R) →
      MemScaledHolder (matchingRing half R) 4 α R f →
      scaledHolderNorm (matchingRing half R) 4 α R f ≤ M*(μ*R) →
      RingBound half α R (C*((|b|+|c|)*(R^2+R*μ^2)))
        (fun x => R^2*graphCurv half (fun y => f y+(b*y.re+c*y.im)) x-R^2*graphCurv half f x) := by
  let ι := LinData half α M
  let T := fun _ : ι => ringT half
  obtain ⟨jg,og,cg⟩ := ring_jets half (fun i : ι => i.mem_g) (fun i => i.norm_g)
  have par (q : ι → ℝ) (h : ∀ i, |q i| ≤ 1) : Bd T α fun i _ => q i := Bd.param (C := 1) h
  have bR := par (fun i => i.R) fun i => by rw [abs_of_pos i.R_pos]; exact i.R_le
  have bμ := par (fun i => i.μ) fun i => by rw [abs_of_pos i.μ_pos]; exact i.μ_le
  have bν := par (fun i => i.ν) fun i => by rw [abs_of_nonneg i.ν_nonneg]; exact i.ν_le
  have bp := par (fun i => i.p) fun i => i.p_le
  have bs := par (fun i => i.s) fun i => i.s_le
  have cr : Bd T α fun _ u => u.re :=
    coord_bd half ha ha1 _ Complex.abs_re_le_norm fun _ _ => rfl
  have ci : Bd T α fun _ u => u.im :=
    coord_bd half ha ha1 _ Complex.abs_im_le_norm fun _ _ => rfl
  obtain ⟨G,H,⟨C₁,hC₁,b₁⟩,⟨C₂,hC₂,b₂⟩,eG⟩ := operator_linear half (ε := fun i : ι => i.μ*i.ν)
    (z := fun _ u => u) (o := fun i u => i.μ*(jetOf i.g u).o) (l := fun i u => i.p*u.re+i.s*u.im)
    (p := fun i _ => i.p) (s := fun i _ => i.s) bR bμ bν (fun _ => rfl) jg (bμ.mul og)
    ((bp.mul cr).add (bs.mul ci)) bp bs cr ci
  obtain ⟨A,hA,a⟩ := og
  let r₀ := 1/(32*(A+8+1))
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have r₁ : r₀ ≤ 1/32 := by
    unfold r₀
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨r₀,C₁+C₂,hr₀,by positivity,?_⟩
  intro R μ b c f hR hRr hμ hμ1 hbc sf mf nf
  have R1 : R*(A+8+1) ≤ 1/32 := by
    have := (le_div_iff₀ (by positivity : 0 < 32*(A+8+1))).mp hRr
    linarith
  have hμR := mul_pos hμ hR
  obtain ⟨m₁,n₁⟩ := error_ring half (L := M) hR (Real.sqrt_pos.mpr hμR) mf
    (by rwa [Real.sq_sqrt hμR.le])
  rw [Real.sq_sqrt hμR.le] at m₁ n₁
  let ε := |b|+|c|
  have hε : 0 ≤ ε := by positivity
  have quot (q : ℝ) (h : |q| ≤ ε) : |q/ε| ≤ 1 ∧ ε*(q/ε) = q := by
    rcases hε.eq_or_lt with z | pos
    · have : q = 0 := abs_nonpos_iff.mp (by rwa [← z] at h)
      simp [this]
    · exact ⟨by rw [abs_div,abs_of_pos pos]; exact (div_le_one pos).mpr h,by field_simp⟩
  obtain ⟨pb,eb⟩ := quot b (by simp only [ε]; linarith [abs_nonneg c])
  obtain ⟨pc,ec⟩ := quot c (by simp only [ε]; linarith [abs_nonneg b])
  let i : ι :=
    { R := R, μ := μ, ν := ε/μ, p := b/ε, s := c/ε, g := fun y => (μ*R)⁻¹*f (R • y)
      R_pos := hR, R_le := by linarith, μ_pos := hμ, μ_le := hμ1
      ν_nonneg := by positivity, ν_le := (div_le_one hμ).mpr hbc
      p_le := pb, s_le := pc, mem_g := m₁, norm_g := n₁ }
  have eε : i.μ*i.ν = ε := by change μ*(ε/μ) = ε; field_simp
  have hf (y : ℂ) : R⁻¹*f (R • y) = μ*i.g y+0*(0*y.re+0*y.im) := by
    change _ = μ*((μ*R)⁻¹*f (R • y))+_
    field_simp
    ring
  have hv (y : ℂ) : R⁻¹*(f (R • y)+(b*(R • y).re+c*(R • y).im)) =
      μ*i.g y+ε*(i.p*y.re+i.s*y.im) := by
    change _ = μ*((μ*R)⁻¹*f (R • y))+ε*(b/ε*y.re+c/ε*y.im)
    rw [show ε*(b/ε*y.re+c/ε*y.im) = ε*(b/ε)*y.re+ε*(c/ε)*y.im by ring,eb,ec]
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul]
    field_simp
  have clin (p s : ℝ) (u : ℂ) : ContDiffAt ℝ 2 (fun y : ℂ => p*y.re+s*y.im) u :=
    ((contDiff_const.mul Complex.reCLM.contDiff).add
      (contDiff_const.mul Complex.imCLM.contDiff)).contDiffAt
  have open_ring := ringP_open half hR
  have g₁ (u) (hu : u ∈ ringT half) : |μ*i.g u| ≤ A := by
    rw [abs_mul,abs_of_pos hμ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hμ1).trans (a i u hu).1
  have cf (u) (hu : u ∈ ringT half) : R^2*graphCurv half f (R • u) =
      R*op half R u (linJet μ (μ*(jetOf i.g u).o) (jetOf i.g u) 0 0 0 0)/
        Real.sqrt (linJet μ (μ*(jetOf i.g u).o) (jetOf i.g u) 0 0 0 0).D := by
    rw [curv_scale half open_ring sf hR ((ringP_smul hR u).mpr hu) fun _ =>
      graph_point_small hR (by positivity) R1 hu
        (by rw [hf]; simpa using (g₁ u hu).trans (by linarith))]
    unfold curv
    rw [show (fun y => R⁻¹*f (R • y)) = _ from funext hf,
      jetOf_comb ((cg i u hu).of_le (by norm_num)) (clin 0 0 u),jetOf_linear]
    simp [linJet,J.comb]
  have slin : ContDiffOn ℝ ∞ (fun y : ℂ => b*y.re+c*y.im) (ringP half R) :=
    ((contDiff_const.mul Complex.reCLM.contDiff).add
      (contDiff_const.mul Complex.imCLM.contDiff)).contDiffOn
  have cv (u) (hu : u ∈ ringT half) :
      R^2*graphCurv half (fun y => f y+(b*y.re+c*y.im)) (R • u) =
      R*op half R u (linJet μ (μ*(jetOf i.g u).o) (jetOf i.g u) ε (i.p*u.re+i.s*u.im) i.p i.s)/
        Real.sqrt (linJet μ (μ*(jetOf i.g u).o) (jetOf i.g u) ε
          (i.p*u.re+i.s*u.im) i.p i.s).D := by
    rw [curv_scale half open_ring (sf.add slin) hR ((ringP_smul hR u).mpr hu) fun _ =>
      graph_point_small hR (by positivity) R1 hu ?_]
    · change curv half R (fun y => R⁻¹*(f (R • y)+(b*(R • y).re+c*(R • y).im))) u = _
      unfold curv
      rw [show (fun y => R⁻¹*(f (R • y)+(b*(R • y).re+c*(R • y).im))) = _ from funext hv,
        jetOf_comb ((cg i u hu).of_le (by norm_num)) (clin _ _ u),jetOf_linear]
      simp [linJet,J.comb]
    · change |R⁻¹*(f (R • u)+(b*(R • u).re+c*(R • u).im))| ≤ _
      rw [hv]
      refine (abs_add_le _ _).trans (add_le_add (g₁ u hu) ?_)
      have q₁ : |i.p*u.re| ≤ 4 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) i.p_le).trans
          ((Complex.abs_re_le_norm u).trans hu.2.1.le)
      have q₂ : |i.s*u.im| ≤ 4 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) i.s_le).trans
          ((Complex.abs_im_le_norm u).trans hu.2.1.le)
      rw [abs_mul,abs_of_nonneg hε]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hbc.trans hμ1)).trans
        ((abs_add_le _ _).trans (by linarith))
  let K := fun u => R*G i u+μ^2*H i u
  have key (u) (hu : u ∈ ringT half) :
      R^2*graphCurv half (fun y => f y+(b*y.re+c*y.im)) (R • u)-R^2*graphCurv half f (R • u) =
        R*ε*K u := by
    have g := eG i u hu
    simp only [eε] at g
    change op half R u (linJet μ (μ*(jetOf i.g u).o) (jetOf i.g u) ε
      (i.p*u.re+i.s*u.im) i.p i.s)/_-
      op half R u (linJet μ (μ*(jetOf i.g u).o) (jetOf i.g u) 0 0 0 0)/_ = ε*K u at g
    rw [cv u hu,cf u hu,mul_div_assoc,mul_div_assoc,← mul_sub,g]
    ring
  have size (x y t : ℝ) (ht : 0 ≤ t) (hx : |x| ≤ C₁*t) (hy : |y| ≤ C₂*t) :
      |R*ε*(R*x+μ^2*y)| ≤ (C₁+C₂)*(ε*(R^2+R*μ^2))*t := by
    have h₁ : |R*x+μ^2*y| ≤ R*(C₁*t)+μ^2*(C₂*t) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,abs_of_pos hR]; exact mul_le_mul_of_nonneg_left hx hR.le
      · rw [abs_mul,abs_of_nonneg (sq_nonneg μ)]
        exact mul_le_mul_of_nonneg_left hy (sq_nonneg μ)
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ R*ε)]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    have : 0 ≤ R*ε*(R*(C₂*t)+μ^2*(C₁*t)) := by positivity
    nlinarith
  intro x hx
  obtain ⟨u,rfl⟩ : ∃ u : ℂ, R • u = x := ⟨R⁻¹ • x,smul_inv_smul₀ hR.ne' x⟩
  have hu := (ringP_smul hR u).mp hx
  dsimp only
  refine ⟨?_,fun y hy => ?_⟩
  · rw [key u hu]
    have := size (G i u) (H i u) 1 zero_le_one
      (by simpa using (b₁ i u hu).1) (by simpa using (b₂ i u hu).1)
    simpa [K] using this
  obtain ⟨v,rfl⟩ : ∃ v : ℂ, R • v = y := ⟨R⁻¹ • y,smul_inv_smul₀ hR.ne' y⟩
  have hv' := (ringP_smul hR v).mp hy
  rw [scaled_dist hR,key u hu,key v hv',← mul_sub,
    show K u-K v = R*(G i u-G i v)+μ^2*(H i u-H i v) by simp only [K]; ring]
  exact size _ _ _ (by positivity) ((b₁ i u hu).2 v hv') ((b₂ i u hu).2 v hv')
end SteklovLean.Realization.Finite.BridgeTail
