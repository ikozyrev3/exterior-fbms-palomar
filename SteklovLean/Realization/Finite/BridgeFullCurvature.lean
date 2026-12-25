module

public import SteklovLean.Realization.Finite.BridgeMiddleJet

@[expose] public section

/-! Curvature of the full bridge on unit patches of the whole neck. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeCurvature
open AnnulusGraph ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

/-- The mean curvature (trace of the second form) of a parametrized surface,
for the unit normal on the side of the catenoid normal. -/
def meanTrace (Y : Plane → E) (x : Plane) : ℝ := jetTrace (jet (nor x.1 x.2) Y x.1 x.2 1)

/-- `meanTrace` is the trace of the second form in the unit normal of `Y`
which has positive product with the reference normal. -/
def patchGram (Y : Plane → E) (x : Plane) : ℝ := detJet (jet (nor x.1 x.2) Y x.1 x.2 1)

theorem jetTrace_scale {l : ℝ} (hl : 0 < l) (n u v p q r : E) :
    jetTrace (n,l • u,l • v,l • p,l • q,l • r) = l⁻¹*jetTrace (n,u,v,p,q,r) := by
  have hp : projected (n,l • u,l • v,l • p,l • q,l • r) = l^4 • projected (n,u,v,p,q,r) := by
    simp only [projected,detJet,real_inner_smul_left,real_inner_smul_right]
    module
  have ho : oriented (n,l • u,l • v,l • p,l • q,l • r) = oriented (n,u,v,p,q,r) := by
    have h4 : 0 < l^4 := by positivity
    simp only [oriented,hp,norm_smul,Real.norm_eq_abs,abs_of_pos h4,mul_inv,smul_smul]
    congr 1
    field_simp
  simp only [jetTrace,ho,traceForm,real_inner_smul_left,real_inner_smul_right]
  have e : l*(l*inner ℝ u u)*(l*(l*inner ℝ v v))-(l*(l*inner ℝ u v))^2 =
      l^4*(inner ℝ u u*inner ℝ v v-inner ℝ u v^2) := by ring
  rw [e]
  by_cases hd : (inner ℝ u u*inner ℝ v v-inner ℝ u v^2 : ℝ) = 0
  · rw [hd]; simp
  field_simp

theorem jet_scale (n : E) (l : ℝ) (Y : Plane → E) (x : Plane) :
    jet n (fun y => l • Y y) x.1 x.2 1 = (n,l • (jet n Y x.1 x.2 1).2) := by
  have e (f : ℝ → E) : deriv (fun y => l • f y) = fun x => l • deriv f x :=
    funext fun x => deriv_fun_const_smul_field l f
  simp only [jet,surfaceJet,e,one_smul]
  rfl

theorem meanTrace_scale {l : ℝ} (hl : 0 < l) (Y : Plane → E) (x : Plane) :
    meanTrace (fun y => l • Y y) x = l⁻¹*meanTrace Y x := by
  unfold meanTrace
  rw [jet_scale]
  exact jetTrace_scale hl _ _ _ _ _ _

theorem patchGram_scale (l : ℝ) (Y : Plane → E) (x : Plane) :
    patchGram (fun y => l • Y y) x = l^4*patchGram Y x := by
  unfold patchGram
  rw [jet_scale]
  simp only [detJet,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right]
  ring

/-- Curvature and displacement of any surface which on a unit patch is the
catenoid plus a stationary quadratic term and a small rest. -/
theorem displaced_patch {α K : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (x₀ : Plane), |x₀.2| ≤ 4 → ∀ {a ρ t : ℝ} {Y u v : Plane → E},
      0 < a → ρ = a*Real.cosh x₀.1 → ρ ≤ ε → |t| ≤ K →
      JetBound (ball x₀ 1) K u → (∀ x : Plane, linear u x.1 x.2 = 0) → JetBound (ball x₀ 1) K v →
      (∀ x ∈ ball x₀ 1, Y x = a • cat x.1 x.2+ρ^2 • u x+(|t| *ρ^2+ρ^3) • v x) →
      (MemScaledHolder (ball x₀ 1) 4 α 1 (fun x : Plane => ρ⁻¹ • (Y x-a • cat x.1 x.2)) ∧
        scaledHolderNorm (ball x₀ 1) 4 α 1 (fun x : Plane => ρ⁻¹ • (Y x-a • cat x.1 x.2)) ≤ C*ρ) ∧
      (∀ x ∈ ball x₀ 1, 0 < patchGram Y x ∧ |ρ^2*meanTrace Y x| ≤ C*(ρ^3+|t| *ρ^2)) ∧
      ∀ x ∈ ball x₀ 1, ∀ y ∈ ball x₀ 1,
        |ρ^2*meanTrace Y x-ρ^2*meanTrace Y y| ≤ C*(ρ^3+|t| *ρ^2)*dist x y^α := by
  obtain ⟨ε,C,hε,hC,h⟩ := patch_curvature ha ha1 (show 0 < 7*K by positivity)
  refine ⟨min 1 (min ε (ε/(K+1))),2*C+7*(K+(K+1)*K),by positivity,by positivity,?_⟩
  intro x₀ ht a ρ t Y u v apos rfl hsmall tK hu hlin hv hY
  set ρ := a*Real.cosh x₀.1 with hρdef
  have hρ : 0 < ρ := mul_pos apos (Real.cosh_pos _)
  obtain ⟨r1,hs⟩ := le_min_iff.mp hsmall
  obtain ⟨rε,rε'⟩ := le_min_iff.mp hs
  let T := ball x₀ 1
  let c := |t| *ρ+ρ^2
  have c0 : 0 ≤ c := by unfold c; positivity
  have cb : c ≤ (K+1)*ρ := by unfold c; nlinarith [abs_nonneg t]
  have cε : |c| ≤ ε := by
    rw [abs_of_nonneg c0]
    refine cb.trans ((mul_le_mul_of_nonneg_left rε' (by positivity)).trans (le_of_eq ?_))
    field_simp
  have to2 {f : Plane → E} (hf : JetBound T K f) :
      MemScaledHolder T 2 α 1 f ∧ scaledHolderNorm T 2 α 1 f ≤ 7*K := by
    have hK' := hK.le
    have res := scaled_holder_from_jets_uniform (k := 2) (B := K) (u := f)
      (convex_ball x₀ 1) isOpen_ball ha ha1 one_pos hK' (fun x hx y hy => by
        linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y x₀])
      (fun x hx => ((hf x hx).1.of_le (by simp)).contDiffWithinAt) (by
        intro j hj x hx
        rw [one_pow,one_mul,iteratedFDerivWithin_of_isOpen _ isOpen_ball hx]
        exact (hf x hx).2 j (hj.trans (by norm_num)))
    refine ⟨res.1,res.2.trans (mul_le_mul_of_nonneg_right ?_ hK')⟩
    have h2 : (2:ℝ)^(1-α) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : 1-α ≤ 1)
    norm_num; linarith
  obtain ⟨mu,nu⟩ := to2 hu
  obtain ⟨mv,nv⟩ := to2 hv
  have main := h x₀ ht isOpen_ball (convex_ball x₀ 1) Subset.rfl mu nu (fun x _ => hlin x) mv nv
    (by rwa [abs_of_pos hρ]) cε
  let X := fun x : Plane => (Real.cosh x₀.1)⁻¹ • cat x.1 x.2+ρ • u x+c • v x
  have hq : ρ⁻¹*a = (Real.cosh x₀.1)⁻¹ := by
    have := (Real.cosh_pos x₀.1).ne'
    rw [hρdef]; field_simp
  have hX (x) (hx : x ∈ T) : ρ⁻¹ • Y x = X x := by
    rw [hY x hx]
    simp only [X,smul_add,smul_smul,hq]
    congr 2
    · congr 1; field_simp
    · unfold c; field_simp
  have jeq (x) (hx : x ∈ T) : jet (nor x.1 x.2) (fun y => ρ⁻¹ • Y y) x.1 x.2 1 =
      jet (nor x.1 x.2) X x.1 x.2 1 := by
    have he : (fun y => ρ⁻¹ • Y y) =ᶠ[𝓝 x] X :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx) hX
    have hXs : ContDiffAt ℝ 2 X x := by
      have h₁ : ContDiffAt ℝ 2 (fun x : Plane => (Real.cosh x₀.1)⁻¹ • cat x.1 x.2) x :=
        (cat_smooth.contDiffAt.const_smul _).of_le (by simp)
      exact (h₁.add (((hu x hx).1.of_le (by simp)).const_smul ρ)).add
        (((hv x hx).1.of_le (by simp)).const_smul c)
    rw [jet_eq (hXs.congr_of_eventuallyEq he),jet_eq hXs,he.fderiv.fderiv_eq,he.fderiv_eq]
  have trace (x) (hx : x ∈ T) : ρ^2*meanTrace Y x =
      ρ*jetTrace (jet (nor x.1 x.2) X x.1 x.2 1) := by
    have h₁ := meanTrace_scale (inv_pos.mpr hρ) Y x
    unfold meanTrace at h₁
    rw [jeq x hx,inv_inv] at h₁
    rw [h₁]; unfold meanTrace; ring
  have budget : ρ*(C*(ρ^2+|c|)) ≤ (2*C+7*(K+(K+1)*K))*(ρ^3+|t| *ρ^2) := by
    rw [abs_of_nonneg c0]
    have e : ρ*(C*(ρ^2+c)) = C*(2*ρ^3+|t| *ρ^2) := by unfold c; ring
    rw [e]
    have p1 : 0 ≤ C*(|t| *ρ^2) := by positivity
    have p2 : 0 ≤ 7*(K+(K+1)*K)*(ρ^3+|t| *ρ^2) := by positivity
    nlinarith
  refine ⟨?_,?_,?_⟩
  · have hj := ((hu.smul ρ).add (hv.smul c)).holder ha ha1
    have e : EqOn (fun x : Plane => ρ⁻¹ • (Y x-a • cat x.1 x.2)) (fun x => ρ • u x+c • v x) T := by
      intro x hx
      have := hX x hx
      simp only [smul_sub,this,X,smul_smul,hq]
      abel
    refine ⟨hj.1.congr e.symm,?_⟩
    unfold scaledHolderNorm
    rw [eScaledHolderNorm_congr _ _ _ _ e]
    change scaledHolderNorm _ _ _ _ _ ≤ _
    refine hj.2.trans ?_
    rw [abs_of_pos hρ,abs_of_nonneg c0]
    have := mul_le_mul_of_nonneg_right cb hK.le
    have p : 0 ≤ C*ρ := by positivity
    nlinarith
  · intro x hx
    obtain ⟨g,b⟩ := main.1 x hx
    constructor
    · have h₁ := patchGram_scale ρ⁻¹ Y x
      unfold patchGram at h₁
      rw [jeq x hx] at h₁
      have g' : 0 < detJet (jet (nor x.1 x.2) X x.1 x.2 1) := g
      rw [h₁] at g'
      exact (pos_iff_pos_of_mul_pos g').mp (by positivity)
    · rw [trace x hx,abs_mul,abs_of_pos hρ]
      exact (mul_le_mul_of_nonneg_left b hρ.le).trans budget
  · intro x hx y hy
    rw [trace x hx,trace y hy,← mul_sub,abs_mul,abs_of_pos hρ]
    refine (mul_le_mul_of_nonneg_left (main.2 x hx y hy) hρ.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right budget (by positivity)

/-- Uniform jets of the explicit pieces. -/
theorem piece_jets : ∃ M : ℝ, 1 ≤ M ∧ ∀ (x₀ : Plane), |x₀.2| ≤ 4 →
    let q := (Real.cosh x₀.1)⁻¹
    let J := fun f : Plane → E => JetBound (ball x₀ 1) M f
    J (fun x => q • cat x.1 x.2) ∧ J (fun x => nor x.1 x.2) ∧ J (fun x => q^2 • quadGraph x) ∧
    J (fun x => q^2 • quadSphere x) ∧ J (fun x => (q*Real.cosh x.1)^2 • vec 0 0 1) := by
  obtain ⟨M₁,b₁,h₁⟩ := family_jets (f := famCat) fun z h => (fam_smooth h).1
  obtain ⟨M₂,b₂,h₂⟩ := family_jets (f := famNor) fun z h => (fam_smooth h).2.1
  obtain ⟨M₃,b₃,h₃⟩ := family_jets (f := famGraph) fun z h => (fam_smooth h).2.2.1
  obtain ⟨M₄,b₄,h₄⟩ := family_jets (f := famSphere) fun z h => (fam_smooth h).2.2.2
  obtain ⟨M₅,b₅,h₅⟩ := family_jets (f := fun z : Param × Plane => growth z^2 • vec 0 0 1)
    fun z _ => by
      have hg : ContDiffAt ℝ ∞ growth z := by unfold growth; fun_prop
      exact (hg.pow 2).smul contDiffAt_const
  refine ⟨M₁+M₂+M₃+M₄+M₅,by linarith,?_⟩
  rintro ⟨s,t⟩ ht q J
  exact ⟨(h₁ _ ht _ fun y => (famCat_eq s t y).symm).mono (by linarith),
    (h₂ _ ht _ fun y => (famNor_eq s t y).symm).mono (by linarith),
    (h₃ _ ht _ fun y => (famGraph_eq s t y).symm).mono (by linarith),
    (h₄ _ ht _ fun y => (famSphere_eq s t y).symm).mono (by linarith),
    (h₅ _ ht _ fun y => by rw [growth_eq]; rfl).mono (by linarith)⟩

/-- The full bridge of the article, on the angular cover. -/
def fullBridge (a k : ℝ) (B : Plane → ℝ) (x : Plane) : E :=
  articleFullBridgeMap a k (fun x y => B (x,y)) (x.1,(x.2 : Real.Angle))

theorem fullBridge_eq (a k : ℝ) (B : Plane → ℝ) (x : Plane) :
    fullBridge a k B x = a • cat x.1 x.2+B (a • foot 1 x) • vec 0 0 1+
      (1/4*k*a^2*Real.tanh x.1*Real.cos (2*x.2)) • nor x.1 x.2 := by
  have h₁ : (a • cat x.1 x.2 : E).ofLp 0 = a*(Real.cosh x.1*Real.cos x.2) := by
    simp [cat,vec]
  have h₂ : (a • cat x.1 x.2 : E).ofLp 1 = a*(Real.cosh x.1*Real.sin x.2) := by
    simp [cat,vec]
  have h₃ : Real.Angle.cos (2 • (x.2 : Real.Angle)) = Real.cos (2*x.2) := by
    rw [← Real.Angle.coe_nsmul,Real.Angle.cos_coe,nsmul_eq_mul]; norm_num
  have h₄ : (vec 0 0 1 : E) = EuclideanSpace.single 2 1 := by simp [vec]
  unfold fullBridge articleFullBridgeMap
  simp only [cat_eq,h₁,h₂,h₃,nor_eq,h₄,foot,one_mul,Prod.smul_mk,smul_eq_mul]
  rfl

theorem foot_scale (a s : ℝ) (x : Plane) :
    (a*Real.cosh s) • foot (Real.cosh s)⁻¹ x = a • foot 1 x := by
  have := (Real.cosh_pos s).ne'
  simp only [foot,Prod.smul_mk,smul_eq_mul]
  congr 1 <;> field_simp

theorem middleQuad_foot (k t a : ℝ) (x : Plane) :
    middleQuad k t (a • foot 1 x) =
      a^2*(1/2*k*Real.cosh x.1^2*Real.cos (2*x.2))+1/4*t*(a*Real.cosh x.1)^2 := by
  simp only [middleQuad,foot,Prod.smul_mk,smul_eq_mul,one_mul,Real.cos_two_mul]
  linear_combination (-1/2*k*a^2*Real.cosh x.1^2+1/4*t*a^2*Real.cosh x.1^2)*
    Real.cos_sq_add_sin_sq x.2


end SteklovLean.Realization.Finite.BridgeCurvature
