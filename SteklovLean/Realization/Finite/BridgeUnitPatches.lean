module

public import SteklovLean.Realization.Finite.AnnulusGraphJacobiJet
public import SteklovLean.Realization.Finite.AnnulusGraphSheetHolder
public import SteklovLean.Realization.Finite.BridgeCatenoidVariation

@[expose] public section

/-! Unit patches of the neck, divided by the local scale.  All constants are
independent of the position along the neck, because the normalized pieces
depend smoothly on `(tanh σ₀, sech σ₀, σ₀ sech σ₀, φ₀)`, which stays compact. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeCurvature
open AnnulusGraph ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

/-- Uniform scaled Hölder bounds for translates of a smooth compact family. -/
theorem family_control {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set P} (hK : IsCompact K) {f : P × Plane → F}
    (hf : ∀ p ∈ K, ∀ y, ContDiffAt ℝ ∞ f (p,y)) (k : ℕ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ (x₀ : Plane) (g : Plane → F), (∀ y, g (x₀+y) = f (p,y)) →
      MemScaledHolder (ball x₀ 1) k α 1 g ∧ scaledHolderNorm (ball x₀ 1) k α 1 g ≤ B := by
  obtain ⟨M,hM,h⟩ := BoundaryCollar.compact_bounds (hK.prod (isCompact_closedBall (0:Plane) 1))
    (f := f) (fun z hz => hf z.1 hz.1 z.2) (k+1)
  have mp : 0 ≤ M := by linarith
  refine ⟨((k:ℝ)+1+(2:ℝ)^(1-α))*M,by positivity,?_⟩
  intro p hp x₀ g hg
  let L := ContinuousLinearMap.inr ℝ P Plane
  have he (y : Plane) : (p,(0:Plane))+L y = (p,y) := by ext <;> simp [L]
  have eq : (fun y => f ((p,(0:Plane))+L y)) = fun y => g (x₀+y) := by
    funext y; rw [he,hg]
  have hj (x : Plane) (hx : x ∈ ball x₀ 1) :
      ContDiffAt ℝ ∞ g x ∧ ∀ j ≤ k+1, ‖iteratedFDeriv ℝ j g x‖ ≤ M := by
    let y := x-x₀
    have hxy : x₀+y = x := add_sub_cancel _ _
    have hy : y ∈ closedBall (0:Plane) 1 := by
      rw [mem_closedBall,dist_zero_right,← dist_eq_norm]; exact (mem_ball.mp hx).le
    have hfy : ContDiffAt ℝ ∞ f ((p,(0:Plane))+L y) := by rw [he]; exact hf p hp y
    have hs : ContDiffAt ℝ ∞ (fun z => f ((p,(0:Plane))+z)) (L y) :=
      hfy.comp _ (f := fun z => (p,(0:Plane))+z) (by fun_prop)
    constructor
    · have hh := hs.comp y (f := L) L.contDiff.contDiffAt
      change ContDiffAt ℝ ∞ (fun y => f ((p,(0:Plane))+L y)) y at hh
      rw [eq] at hh
      have hs' : ContDiffAt ℝ ∞ (fun y => g (x₀+y)) (-x₀+x) := by
        rw [neg_add_eq_sub]; exact hh
      simpa only [Function.comp_def,add_neg_cancel_left] using hs'.comp x
        (f := fun y => -x₀+y) (by fun_prop)
    intro j hj
    have hh := linearPullback_iteratedFDeriv_norm_bound_at L j y hs
    rw [eq,iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left,he,hxy] at hh
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..))).trans
      (h (p,y) ⟨hp,hy⟩ j hj))
  refine scaled_holder_from_jets_uniform (convex_ball _ _) isOpen_ball ha ha1 one_pos mp ?_
    (fun x hx => ((hj x hx).1.of_le (by simp)).contDiffWithinAt) ?_
  · intro x hx y hy
    linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle_right x y x₀]
  · intro j hle x hx
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hx,one_pow,one_mul]
    exact (hj x hx).2 j hle

/-- Parameters `(tanh, sech, σ sech, φ)` of the centre of a unit patch. -/
abbrev Param := ℝ × ℝ × ℝ × ℝ
def centre (s t : ℝ) : Param := (Real.tanh s,(Real.cosh s)⁻¹,s*(Real.cosh s)⁻¹,t)
def paramSet : Set Param := Icc (-1) 1 ×ˢ Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-4) 4

theorem paramSet_compact : IsCompact paramSet :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem centre_mem (s : ℝ) {t : ℝ} (ht : |t| ≤ 4) : centre s t ∈ paramSet := by
  have c := Real.cosh_pos s
  have h := Real.abs_tanh_lt_one s
  have hs : |s*(Real.cosh s)⁻¹| ≤ 1 := by
    rw [abs_mul,abs_inv,abs_of_pos c,mul_inv_le_iff₀ c,one_mul]
    rw [← Real.cosh_abs s]
    exact (Real.self_le_sinh_iff.mpr (abs_nonneg s)).trans (Real.sinh_lt_cosh _).le
  exact ⟨⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩,
    ⟨(inv_pos.mpr c).le,inv_le_one_of_one_le₀ (Real.one_le_cosh s)⟩,abs_le.mp hs,abs_le.mp ht⟩

def growth (z : Param × Plane) := Real.cosh z.2.1+z.1.1*Real.sinh z.2.1
def slope (z : Param × Plane) := z.1.1*Real.cosh z.2.1+Real.sinh z.2.1
def angle (z : Param × Plane) := z.1.2.2.2+z.2.2

theorem growth_pos {z : Param × Plane} (h : |z.1.1| ≤ 1) : 0 < growth z := by
  have hs : |Real.sinh z.2.1| < Real.cosh z.2.1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq z.2.1,sq_abs (Real.sinh z.2.1),Real.cosh_pos z.2.1]
  have hm : |z.1.1*Real.sinh z.2.1| ≤ |Real.sinh z.2.1| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h
  unfold growth
  linarith [(abs_le.mp hm).1]

def famCat (z : Param × Plane) : E :=
  vec (growth z*Real.cos (angle z)) (growth z*Real.sin (angle z)) (z.1.2.2.1+z.1.2.1*z.2.1)
def famNor (z : Param × Plane) : E :=
  vec (-(z.1.2.1/growth z)*Real.cos (angle z)) (-(z.1.2.1/growth z)*Real.sin (angle z))
    (slope z/growth z)
def famGraph (z : Param × Plane) : E :=
  vec 0 0 (1/2*growth z^2*Real.cos (2*angle z)) +
    (z.1.2.1^2*(1/4*(slope z/growth z)*Real.cos (2*angle z))) • famNor z
def famSphere (z : Param × Plane) : E :=
  articleBridgeQuadraticTerm (famCat z) +
    (z.1.2.1*(articleBridgeHalfA (angle z)*growth z)+
      z.1.2.1^3*(articleBridgeHalfE (angle z)/growth z)) • famNor z

theorem fam_smooth {z : Param × Plane} (h : |z.1.1| ≤ 1) :
    ContDiffAt ℝ ∞ famCat z ∧ ContDiffAt ℝ ∞ famNor z ∧
    ContDiffAt ℝ ∞ famGraph z ∧ ContDiffAt ℝ ∞ famSphere z := by
  have hg : ContDiffAt ℝ ∞ growth z := by unfold growth; fun_prop
  have hs : ContDiffAt ℝ ∞ slope z := by unfold slope; fun_prop
  have hθ : ContDiffAt ℝ ∞ angle z := by unfold angle; fun_prop
  have hi : ContDiffAt ℝ ∞ (fun z => (growth z)⁻¹) z := hg.inv (growth_pos h).ne'
  have hc := Real.contDiff_cos.contDiffAt.comp z hθ
  have hs' := Real.contDiff_sin.contDiffAt.comp z hθ
  have hc2 := Real.contDiff_cos.contDiffAt.comp z (contDiffAt_const.mul hθ : ContDiffAt ℝ ∞ (fun z => 2*angle z) z)
  have hq : ContDiffAt ℝ ∞ (fun z : Param × Plane => z.1.2.1) z := by fun_prop
  have v {x y w : Param × Plane → ℝ} (hx : ContDiffAt ℝ ∞ x z) (hy : ContDiffAt ℝ ∞ y z)
      (hw : ContDiffAt ℝ ∞ w z) : ContDiffAt ℝ ∞ (fun t => vec (x t) (y t) (w t)) z :=
    ((hx.smul contDiffAt_const).add (hy.smul contDiffAt_const)).add (hw.smul contDiffAt_const)
  have k1 : ContDiffAt ℝ ∞ famCat z := v (hg.mul hc) (hg.mul hs') (by fun_prop)
  have k2 : ContDiffAt ℝ ∞ famNor z :=
    v ((hq.mul hi).neg.mul hc) ((hq.mul hi).neg.mul hs') (hs.mul hi)
  have hA : ContDiffAt ℝ ∞ (fun z => articleBridgeHalfA (angle z)) z := by
    unfold articleBridgeHalfA; exact hc.neg.sub (hθ.mul hs')
  have hE : ContDiffAt ℝ ∞ (fun z => articleBridgeHalfE (angle z)) z := by
    unfold articleBridgeHalfE
    exact ((contDiffAt_const.sub ((hθ.pow 2).div_const 2)).mul hc).add
      ((contDiffAt_const.mul hθ).mul hs')
  refine ⟨k1,k2,?_,?_⟩
  · exact (v contDiffAt_const contDiffAt_const ((contDiffAt_const.mul (hg.pow 2)).mul hc2)).add
      (((hq.pow 2).mul ((contDiffAt_const.mul (hs.mul hi)).mul hc2)).smul k2)
  · exact (quadratic_smooth.contDiffAt.comp z k1).add
      (((hq.mul (hA.mul hg)).add ((hq.pow 3).mul (hE.mul hi))).smul k2)

theorem growth_eq (s t : ℝ) (y : Plane) :
    growth (centre s t,y) = (Real.cosh s)⁻¹*Real.cosh (s+y.1) := by
  have := (Real.cosh_pos s).ne'
  simp only [growth,centre,Real.cosh_add,Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem slope_eq (s t : ℝ) (y : Plane) :
    slope (centre s t,y) = (Real.cosh s)⁻¹*Real.sinh (s+y.1) := by
  have := (Real.cosh_pos s).ne'
  simp only [slope,centre,Real.sinh_add,Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem famCat_eq (s t : ℝ) (y : Plane) :
    famCat (centre s t,y) = (Real.cosh s)⁻¹ • cat (s+y.1) (t+y.2) := by
  unfold famCat
  rw [growth_eq]
  simp only [cat,vec,smul_add,smul_smul,angle,centre]
  congr 2 <;> congr 1 <;> ring

theorem famNor_eq (s t : ℝ) (y : Plane) :
    famNor (centre s t,y) = nor (s+y.1) (t+y.2) := by
  have h := (Real.cosh_pos s).ne'
  have h' := (Real.cosh_pos (s+y.1)).ne'
  unfold famNor
  rw [growth_eq,slope_eq]
  simp only [nor,angle,centre,Real.tanh_eq_sinh_div_cosh]
  congr 1
  · field_simp
  · field_simp
  · field_simp

theorem famGraph_eq (s t : ℝ) (y : Plane) :
    famGraph (centre s t,y) = (Real.cosh s)⁻¹^2 • quadGraph (s+y.1,t+y.2) := by
  have h := (Real.cosh_pos s).ne'
  have h' := (Real.cosh_pos (s+y.1)).ne'
  simp only [famGraph,famNor_eq,quadGraph,smul_add,smul_smul]
  congr 1
  · rw [growth_eq]
    simp only [vec,angle,centre,smul_add,smul_smul]
    congr 2
    · simp
    · simp
    · ring
  · rw [growth_eq,slope_eq,Real.tanh_eq_sinh_div_cosh (s+y.1)]
    congr 1
    simp only [centre,angle]
    field_simp

theorem quadratic_homogeneous (q : ℝ) (Y : E) :
    articleBridgeQuadraticTerm (q • Y) = q^2 • articleBridgeQuadraticTerm Y := by
  simp only [articleBridgeQuadraticTerm,PiLp.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    smul_sub,smul_smul,smul_eq_mul]
  congr 1 <;> congr 1 <;> ring

theorem famSphere_eq (s t : ℝ) (y : Plane) :
    famSphere (centre s t,y) = (Real.cosh s)⁻¹^2 • quadSphere (s+y.1,t+y.2) := by
  have h := (Real.cosh_pos s).ne'
  have h' := (Real.cosh_pos (s+y.1)).ne'
  simp only [famSphere,famCat_eq,famNor_eq,quadratic_homogeneous,quadSphere,smul_add,smul_smul]
  congr 2
  rw [growth_eq]
  simp only [centre,angle,articleBridgeSphereCorrection]
  field_simp

/-- The four normalized pieces are bounded in `C^{k,α}` on every unit patch. -/
theorem patch_bounds (k : ℕ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x₀ : Plane), |x₀.2| ≤ 4 →
      let q := (Real.cosh x₀.1)⁻¹
      let T := ball x₀ 1
      let good := fun f : Plane → E => MemScaledHolder T k α 1 f ∧ scaledHolderNorm T k α 1 f ≤ B
      good (fun x => q • cat x.1 x.2) ∧ good (fun x => nor x.1 x.2) ∧
      good (q^2 • quadGraph) ∧ good (q^2 • quadSphere) := by
  have sm {p : Param} (hp : p ∈ paramSet) (y : Plane) := fam_smooth (z := (p,y)) (abs_le.mpr hp.1)
  obtain ⟨B₁,b₁,h₁⟩ := family_control paramSet_compact (f := famCat) (fun p hp y => (sm hp y).1) k ha ha1
  obtain ⟨B₂,b₂,h₂⟩ := family_control paramSet_compact (f := famNor) (fun p hp y => (sm hp y).2.1) k ha ha1
  obtain ⟨B₃,b₃,h₃⟩ := family_control paramSet_compact (f := famGraph) (fun p hp y => (sm hp y).2.2.1) k ha ha1
  obtain ⟨B₄,b₄,h₄⟩ := family_control paramSet_compact (f := famSphere) (fun p hp y => (sm hp y).2.2.2) k ha ha1
  refine ⟨B₁+B₂+B₃+B₄,by positivity,?_⟩
  rintro ⟨s,t⟩ ht q T good
  have hm := centre_mem s ht
  obtain ⟨m₁,n₁⟩ := h₁ _ hm (s,t) (fun x => q • cat x.1 x.2) (fun y => (famCat_eq s t y).symm)
  obtain ⟨m₂,n₂⟩ := h₂ _ hm (s,t) (fun x => nor x.1 x.2) (fun y => (famNor_eq s t y).symm)
  obtain ⟨m₃,n₃⟩ := h₃ _ hm (s,t) (q^2 • quadGraph) (fun y => (famGraph_eq s t y).symm)
  obtain ⟨m₄,n₄⟩ := h₄ _ hm (s,t) (q^2 • quadSphere) (fun y => (famSphere_eq s t y).symm)
  exact ⟨⟨m₁,by linarith⟩,⟨m₂,by linarith⟩,⟨m₃,by linarith⟩,⟨m₄,by linarith⟩⟩

theorem growth_lower {s : ℝ} {x : ℝ} (h : |x-s| ≤ 1) :
    1/4 ≤ (Real.cosh s)⁻¹*Real.cosh x := by
  have e : (Real.cosh s)⁻¹*Real.cosh x = Real.cosh (x-s)+Real.tanh s*Real.sinh (x-s) := by
    have := growth_eq s 0 (x-s,0)
    simpa [growth,centre] using this.symm
  rw [e]
  have ht := abs_lt.mp (Real.abs_tanh_lt_one s)
  have hb : Real.exp (-1) ≤ Real.cosh (x-s)-|Real.sinh (x-s)| := by
    rcases le_total 0 (Real.sinh (x-s)) with h0 | h0
    · rw [abs_of_nonneg h0,Real.cosh_sub_sinh]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).2])
    · rw [abs_of_nonpos h0,sub_neg_eq_add,Real.cosh_add_sinh]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).1])
  have hm : |Real.tanh s*Real.sinh (x-s)| ≤ |Real.sinh (x-s)| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one s).le
  have h4 : 1/4 ≤ Real.exp (-1) := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  linarith [(abs_le.mp hm).1]

/-- Curvature of a perturbed catenoid on a unit patch.  The part `u` of the
displacement has vanishing linearized curvature and enters quadratically; the
rest `v` enters linearly.  Both the size and the Hölder quotient are controlled,
uniformly along the neck. -/
theorem patch_curvature {α K : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (x₀ : Plane), |x₀.2| ≤ 4 →
      ∀ {S : Set Plane} {ρ c : ℝ} {u v : Plane → E}, IsOpen S → Convex ℝ S → S ⊆ ball x₀ 1 →
      MemScaledHolder S 2 α 1 u → scaledHolderNorm S 2 α 1 u ≤ K →
      (∀ x ∈ S, linear u x.1 x.2 = 0) →
      MemScaledHolder S 2 α 1 v → scaledHolderNorm S 2 α 1 v ≤ K →
      |ρ| ≤ ε → |c| ≤ ε →
      let X := fun x : Plane => (Real.cosh x₀.1)⁻¹ • cat x.1 x.2+ρ • u x+c • v x
      let H := fun x : Plane => jetTrace (jet (nor x.1 x.2) X x.1 x.2 1)
      (∀ x ∈ S, 0 < detJet (jet (nor x.1 x.2) X x.1 x.2 1) ∧
        |H x| ≤ C*(ρ^2+|c|)) ∧
      ∀ x ∈ S, ∀ y ∈ S, |H x-H y| ≤ C*(ρ^2+|c|)*dist x y^α := by
  obtain ⟨B,hB,hb⟩ := patch_bounds 2 ha ha1
  obtain ⟨δ,L,hδ,hL,h⟩ := split_trace_pair (B+1) (b := (1/4)^4) (by norm_num)
  obtain ⟨η,M,hη,_,hst⟩ := stable_trace (B+1) (b := (1/4)^4) (by norm_num)
  let D := 2*B+2
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨min (δ/K) (η/(4*K)),L*(K^2+K)*(D+1),by positivity,by positivity,?_⟩
  intro x₀ ht S ρ c u v ho hv hs hu hun hlin hw hwn hρ hc X H
  obtain ⟨⟨m₁,n₁⟩,⟨m₂,n₂⟩,_,_⟩ := hb x₀ ht
  let q := (Real.cosh x₀.1)⁻¹
  have hq : 0 < q := inv_pos.mpr (Real.cosh_pos _)
  have hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*(1:ℝ) := fun x hx y hy => by
    linarith [mem_ball.mp (hs hx),mem_ball.mp (hs hy),dist_triangle_right x y x₀]
  have sub {f : Plane → E} (hf : MemScaledHolder (ball x₀ 1) 2 α 1 f)
      (hn : scaledHolderNorm (ball x₀ 1) 2 α 1 f ≤ B) :
      MemScaledHolder S 2 α 1 f ∧ scaledHolderNorm S 2 α 1 f ≤ B :=
    ⟨memScaledHolder_subset ho.uniqueDiffOn isOpen_ball.uniqueDiffOn hs hf,
      (scaledHolderNorm_subset_le ho.uniqueDiffOn isOpen_ball.uniqueDiffOn hs hf).trans hn⟩
  obtain ⟨a₁,b₁⟩ := sub m₁ n₁
  obtain ⟨a₂,b₂⟩ := sub m₂ n₂
  have reg {f : Plane → E} (hf : MemScaledHolder S 2 α 1 f) (x) (hx : x ∈ S) :
      ContDiffAt ℝ 2 f x := hf.2.2.2.1.contDiffAt (ho.mem_nhds hx)
  have size {f : Plane → E} {A : ℝ} (hf : MemScaledHolder S 2 α 1 f)
      (hn : scaledHolderNorm S 2 α 1 f ≤ A) (x) (hx : x ∈ S) : ‖jet 0 f x.1 x.2 1‖ ≤ A := by
    have hj (j : ℕ) (hj : j ≤ 2) := (closed_jet_bound ho hf hj (subset_closure hx) (reg hf x hx)).trans hn
    simpa using jet_bound (reg hf x hx) one_pos (M := A) (by simpa using hj 1 (by decide)) (hj 2 le_rfl)
  have pair {f : Plane → E} {A : ℝ} (hf : MemScaledHolder S 2 α 1 f)
      (hn : scaledHolderNorm S 2 α 1 f ≤ A) (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖jet 0 f x.1 x.2 1-jet 0 f y.1 y.2 1‖ ≤ 2*A*dist x y^α := by
    simpa using closed_jet_pair ho hv hd hf hn (subset_closure hx) (subset_closure hy)
      (reg hf x hx) (reg hf y hy)
  let p := fun x : Plane => (catJet q x,K⁻¹ • jet 0 u x.1 x.2 1,K⁻¹ • jet 0 v x.1 x.2 1)
  have hX (x) (hx : x ∈ S) : jet (nor x.1 x.2) X x.1 x.2 1 =
      catJet q x+(ρ*K) • (p x).2.1+(c*K) • (p x).2.2 := by
    have r₁ := reg a₁ x hx
    have r₂ := reg hu x hx
    have r₃ := reg hw x hx
    have e₁ := affine_jet r₁ r₂ (nor x.1 x.2) ρ
    have e₂ := affine_jet (r₁.add (r₂.const_smul ρ)) r₃ (nor x.1 x.2) c
    have k₁ : (ρ*K) • (p x).2.1 = ρ • jet 0 u x.1 x.2 1 := by
      simp only [p,smul_smul,mul_assoc,mul_inv_cancel₀ hK.ne',mul_one]
    have k₂ : (c*K) • (p x).2.2 = c • jet 0 v x.1 x.2 1 := by
      simp only [p,smul_smul,mul_assoc,mul_inv_cancel₀ hK.ne',mul_one]
    rw [k₁,k₂]
    exact e₂.trans (congrArg (· + c • jet 0 v x.1 x.2 1) e₁)
  have aρ : |ρ*K| ≤ δ := by
    rw [abs_mul,abs_of_pos hK]; exact (le_div_iff₀ hK).mp (hρ.trans (min_le_left _ _))
  have ac : |c*K| ≤ δ := by
    rw [abs_mul,abs_of_pos hK]; exact (le_div_iff₀ hK).mp (hc.trans (min_le_left _ _))
  have base (x) (hx : x ∈ S) : ‖catJet q x‖ ≤ B+1 := by
    have h₁ := size a₁ b₁ x hx
    have h₂ : catJet q x = (nor x.1 x.2,(jet 0 (fun y => q • cat y.1 y.2) x.1 x.2 1).2) := rfl
    rw [Prod.norm_def,max_le_iff] at h₁
    rw [h₂,Prod.norm_def,max_le_iff]
    exact ⟨by rw [nor_unit]; linarith,by linarith [h₁.2]⟩
  have det (x) (hx : x ∈ S) : (1/4)^4 ≤ detJet (catJet q x) := by
    rw [(catJet_variation hq (0 : Plane → E) x).2.1]
    apply pow_le_pow_left₀ (by norm_num)
    apply growth_lower
    have h₁ := (mem_ball.mp (hs hx)).le
    exact (le_max_left _ _).trans h₁
  have unit {f : Plane → E} (hf : MemScaledHolder S 2 α 1 f) (hn : scaledHolderNorm S 2 α 1 f ≤ K)
      (x) (hx : x ∈ S) : ‖K⁻¹ • jet 0 f x.1 x.2 1‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hK]
    exact (inv_mul_le_iff₀ hK).mpr (by rw [mul_one]; exact size hf hn x hx)
  have mem (x) (hx : x ∈ S) : p x ∈ {p : SurfaceJet × SurfaceJet × SurfaceJet | ‖p.1‖ ≤ B+1 ∧
      regularJet p.1 ∧ (1/4)^4 ≤ detJet p.1 ∧ ‖p.2.1‖ ≤ 1 ∧ ‖p.2.2‖ ≤ 1 ∧ jetTrace p.1 = 0 ∧
      HasDerivAt (fun t : ℝ => jetTrace (p.1+t • p.2.1)) 0 0} := by
    obtain ⟨g₁,_,g₃,g₄⟩ := catJet_variation hq u x
    refine ⟨base x hx,g₁,det x hx,unit hu hun x hx,unit hw hwn x hx,g₃,?_⟩
    rw [hlin x hx,mul_zero] at g₄
    have g₄' : HasDerivAt (fun t : ℝ => jetTrace (catJet q x+t • jet 0 u x.1 x.2 1)) 0 (0*K⁻¹) := by
      rwa [zero_mul]
    simpa [Function.comp_def,p,smul_smul] using
      g₄'.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const K⁻¹)
  have hH (x) (hx : x ∈ S) : H x = jetTrace ((p x).1+(ρ*K) • (p x).2.1+(c*K) • (p x).2.2) :=
    congrArg jetTrace (hX x hx)
  obtain ⟨b,b'⟩ := h aρ ac
  have scale : L*((ρ*K)^2+|c*K|) ≤ L*(K^2+K)*(ρ^2+|c|) := by
    rw [mul_assoc L,abs_mul,abs_of_pos hK]
    apply mul_le_mul_of_nonneg_left _ hL
    nlinarith [mul_nonneg hK.le (sq_nonneg ρ),mul_nonneg (sq_nonneg K) (abs_nonneg c)]
  have hN : 0 ≤ L*(K^2+K)*(ρ^2+|c|) := by positivity
  constructor
  · intro x hx
    constructor
    · rw [hX x hx]
      refine (hst (catJet q x) (base x hx) (mem x hx).2.1 (det x hx) _ ?_).1
      rw [dist_eq_norm,add_assoc,add_sub_cancel_left]
      have w (a : ℝ) (ha : |a| ≤ η/(4*K)) (z : SurfaceJet) (hz : ‖z‖ ≤ 1) : ‖(a*K) • z‖ ≤ η/4 := by
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hK]
        refine (mul_le_of_le_one_right (by positivity) hz).trans ?_
        calc |a| *K ≤ η/(4*K)*K := mul_le_mul_of_nonneg_right ha hK.le
          _ = η/4 := by field_simp
      have w₁ := w ρ (hρ.trans (min_le_right _ _)) _ (mem x hx).2.2.2.1
      have w₂ := w c (hc.trans (min_le_right _ _)) _ (mem x hx).2.2.2.2.1
      linarith [norm_add_le ((ρ*K) • (p x).2.1) ((c*K) • (p x).2.2)]
    · rw [hH x hx]
      refine (b _ (mem x hx)).trans (scale.trans ?_)
      rw [mul_right_comm _ (D+1)]
      exact le_mul_of_one_le_right hN (by linarith)
  intro x hx y hy
  rw [hH x hx,hH y hy]
  have hdp : dist (p x) (p y) ≤ D*dist x y^α := by
    have d0 : 0 ≤ dist x y^α := by positivity
    have small {f : Plane → E} (hf : MemScaledHolder S 2 α 1 f)
        (hn : scaledHolderNorm S 2 α 1 f ≤ K) :
        dist (K⁻¹ • jet 0 f x.1 x.2 1) (K⁻¹ • jet 0 f y.1 y.2 1) ≤ D*dist x y^α := by
      rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hK]
      refine ((inv_mul_le_iff₀ hK).mpr ((pair hf hn x hx y hy).trans (le_of_eq ?_))).trans
        (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ D by unfold D; linarith) d0)
      ring
    have hc₁ : dist (catJet q x) (catJet q y) ≤ D*dist x y^α := by
      have h₁ := pair a₁ b₁ x hx y hy
      have h₂ := phase_value_pair ho hv hd a₂ b₂ (subset_closure hx) (subset_closure hy)
        (reg a₂ x hx).continuousAt (reg a₂ y hy).continuousAt
      have h₃ : 2*B*dist x y^α ≤ D*dist x y^α :=
        mul_le_mul_of_nonneg_right (by unfold D; linarith) d0
      rw [Prod.norm_def,max_le_iff] at h₁
      rw [dist_eq_norm,Prod.norm_def,max_le_iff]
      exact ⟨h₂.trans h₃,h₁.2.trans h₃⟩
    exact max_le hc₁ (max_le (small hu hun) (small hw hwn))
  refine (b' _ (mem x hx) _ (mem y hy)).trans ?_
  calc L*((ρ*K)^2+|c*K|)*dist (p x) (p y)
      ≤ L*(K^2+K)*(ρ^2+|c|)*(D*dist x y^α) := mul_le_mul scale hdp dist_nonneg hN
    _ ≤ L*(K^2+K)*(ρ^2+|c|)*((D+1)*dist x y^α) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hN
    _ = _ := by ring

end SteklovLean.Realization.Finite.BridgeCurvature
