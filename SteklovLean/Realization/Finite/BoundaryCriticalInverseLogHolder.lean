module

public import SteklovLean.Realization.Finite.BoundaryCriticalInverseComplexHolder
public import SteklovLean.Realization.Finite.BoundaryCriticalInverseQuadraticHolder
public import SteklovLean.Realization.Finite.BoundaryUniformComplexComposition

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Quadratic coordinate errors on real balls yield a uniform linear rate
for the imaginary logarithm of their relative complex error. -/
theorem uniform_coordinateErrors_relativeLog_holder {P : Type*}
    (A B : P → (ℝ × ℝ) → ℝ) (k : ℕ) {α δ C : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (hC : 0 < C)
    (hAB : ∀ p : P, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      MemScaledHolder (Metric.ball 0 ρ) (k+2) α ρ (A p) ∧
      scaledHolderNorm (Metric.ball 0 ρ) (k+2) α ρ (A p) ≤ C*ρ^2 ∧
      MemScaledHolder (Metric.ball 0 ρ) (k+2) α ρ (B p) ∧
      scaledHolderNorm (Metric.ball 0 ρ) (k+2) α ρ (B p) ≤ C*ρ^2) :
    let R : P → ℂ → ℂ := fun p z => Complex.mk (A p (z.re,z.im)) (B p (z.re,z.im))/z
    UniformPhysicalRateHolder k α (fun p z => A p (z.re,z.im)) (fun ρ => ρ^2) ∧
    UniformPhysicalRateHolder k α (fun p z => B p (z.re,z.im)) (fun ρ => ρ^2) ∧
    UniformPhysicalRateHolder k α (fun p z => (Complex.log (1+R p z)).im) (fun ρ => ρ) := by
  dsimp only
  let a : P → ℂ → ℝ := fun p z => A p (z.re,z.im)
  let b : P → ℂ → ℝ := fun p z => B p (z.re,z.im)
  let R : P → ℂ → ℂ := fun p z => Complex.mk (a p z) (b p z)/z
  let K := ((k+1:ℕ):ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α)
  have hK : 0 < K := by dsimp [K]; positivity
  have htopA : UniformPhysicalRateHolder (k+1) α a (fun ρ => ρ^2) := by
    refine ⟨δ/3,K*(9*C),by positivity,by positivity,?_⟩
    intro p ρ hρ hρδ
    have hh := hAB p (3*ρ) (by positivity) (by linarith)
    have ha := complexHalfAnnulus_coordinate_pullback_holder (A p) (k+1) hα hα1 hρ (by positivity) hh.1 hh.2.1
    have he : K*(C*(3*ρ)^2) = K*(9*C)*ρ^2 := by ring
    exact ⟨ha.1,by change _ ≤ K*(9*C)*ρ^2; rw [← he]; exact ha.2⟩
  have htopB : UniformPhysicalRateHolder (k+1) α b (fun ρ => ρ^2) := by
    refine ⟨δ/3,K*(9*C),by positivity,by positivity,?_⟩
    intro p ρ hρ hρδ
    have hh := hAB p (3*ρ) (by positivity) (by linarith)
    have hb := complexHalfAnnulus_coordinate_pullback_holder (B p) (k+1) hα hα1 hρ (by positivity) hh.2.2.1 hh.2.2.2
    have he : K*(C*(3*ρ)^2) = K*(9*C)*ρ^2 := by ring
    exact ⟨hb.1,by change _ ≤ K*(9*C)*ρ^2; rw [← he]; exact hb.2⟩
  have hbotA : UniformPhysicalRateHolder k α a (fun ρ => ρ^2) := by
    refine ⟨δ/3,((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*(27*C),by positivity,by positivity,?_⟩
    intro p ρ hρ hρδ
    have hh := hAB p (3*ρ) (by positivity) (by linarith)
    have hd : ∀ x ∈ Metric.ball (0:ℝ × ℝ) (3*ρ), ∀ y ∈ Metric.ball (0:ℝ × ℝ) (3*ρ), dist x y ≤ 2*(3*ρ) := by
      intro x hx y hy
      have ht := dist_triangle x (0:ℝ × ℝ) y
      rw [dist_comm (0:ℝ × ℝ) y] at ht
      change dist x 0 < 3*ρ at hx
      change dist y 0 < 3*ρ at hy
      linarith
    have hm := hh.1.of_order_le (by omega : k+1 ≤ k+2) (convex_ball _ _) Metric.isOpen_ball.uniqueDiffOn (by positivity : 0 < 2*(3*ρ)) hd
    have hn : scaledHolderNorm (Metric.ball 0 (3*ρ)) (k+1) α (3*ρ) (A p) ≤ 3*(C*(3*ρ)^2) :=
      (hh.1.norm_lower_order_le_three (by omega : k+1 < k+2) (convex_ball _ _) Metric.isOpen_ball.uniqueDiffOn hd).trans (mul_le_mul_of_nonneg_left hh.2.1 (by norm_num))
    have ha := complexHalfAnnulus_coordinate_pullback_holder (A p) k hα hα1 hρ (by positivity : 0 ≤ 3*(C*(3*ρ)^2)) hm hn
    refine ⟨ha.1,ha.2.trans ?_⟩
    ring_nf; exact le_rfl
  have hbotB : UniformPhysicalRateHolder k α b (fun ρ => ρ^2) := by
    refine ⟨δ/3,((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*(27*C),by positivity,by positivity,?_⟩
    intro p ρ hρ hρδ
    have hh := hAB p (3*ρ) (by positivity) (by linarith)
    have hd : ∀ x ∈ Metric.ball (0:ℝ × ℝ) (3*ρ), ∀ y ∈ Metric.ball (0:ℝ × ℝ) (3*ρ), dist x y ≤ 2*(3*ρ) := by
      intro x hx y hy
      have ht := dist_triangle x (0:ℝ × ℝ) y
      rw [dist_comm (0:ℝ × ℝ) y] at ht
      change dist x 0 < 3*ρ at hx
      change dist y 0 < 3*ρ at hy
      linarith
    have hm := hh.2.2.1.of_order_le (by omega : k+1 ≤ k+2) (convex_ball _ _) Metric.isOpen_ball.uniqueDiffOn (by positivity : 0 < 2*(3*ρ)) hd
    have hn : scaledHolderNorm (Metric.ball 0 (3*ρ)) (k+1) α (3*ρ) (B p) ≤ 3*(C*(3*ρ)^2) :=
      (hh.2.2.1.norm_lower_order_le_three (by omega : k+1 < k+2) (convex_ball _ _) Metric.isOpen_ball.uniqueDiffOn hd).trans (mul_le_mul_of_nonneg_left hh.2.2.2 (by norm_num))
    have hb := complexHalfAnnulus_coordinate_pullback_holder (B p) k hα hα1 hρ (by positivity : 0 ≤ 3*(C*(3*ρ)^2)) hm hn
    refine ⟨hb.1,hb.2.trans ?_⟩
    ring_nf; exact le_rfl
  have htop := uniformPhysicalQuadraticComplex_div_radius_holder a b (k+1) hα hα1 htopA htopB
  have hbot := uniformPhysicalQuadraticComplex_div_radius_holder a b k hα hα1 hbotA hbotB
  have hre : (fun p z => (R p z).re) = (fun p z => (a p z*z.re+b p z*z.im)*physicalRadiusSquaredReciprocal z) := by
    funext p z
    simp [R,physicalRadiusSquaredReciprocal,Complex.normSq_apply,Complex.sq_norm,div_eq_mul_inv]
    ring
  have him : (fun p z => (R p z).im) = (fun p z => (b p z*z.re-a p z*z.im)*physicalRadiusSquaredReciprocal z) := by
    funext p z
    simp [R,physicalRadiusSquaredReciprocal,Complex.normSq_apply,Complex.sq_norm,div_eq_mul_inv]
    ring
  have htopre : UniformPhysicalRateHolder (k+1) α (fun p z => (R p z).re) (fun ρ => ρ) := by rw [hre]; exact htop.1
  have htopim : UniformPhysicalRateHolder (k+1) α (fun p z => (R p z).im) (fun ρ => ρ) := by rw [him]; exact htop.2
  have hbotre : UniformPhysicalRateHolder k α (fun p z => (R p z).re) (fun ρ => ρ) := by rw [hre]; exact hbot.1
  have hbotim : UniformPhysicalRateHolder k α (fun p z => (R p z).im) (fun ρ => ρ) := by rw [him]; exact hbot.2
  have hR := uniformComplexPhysicalLinearRate_of_components R (k+1) htopre htopim
  have hs : ∃ η : ℝ, 0 < η ∧ ∀ p : P, ∀ z : ℂ, ‖z‖ < η → z ≠ 0 → ContDiffAt ℝ (k+1) (R p) z := by
    refine ⟨δ/2,by positivity,?_⟩
    intro p z hz hzne
    have hh := hAB p (δ/2) (by positivity) (by linarith)
    have hp : (z.re,z.im) ∈ Metric.ball (0:ℝ × ℝ) (δ/2) := by
      rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
      exact max_lt ((Complex.abs_re_le_norm z).trans_lt hz) ((Complex.abs_im_le_norm z).trans_lt hz)
    have hAa : ContDiffAt ℝ (k+1) (A p) (z.re,z.im) :=
      ((hh.1.2.2.2.1 _ hp).contDiffAt (Metric.isOpen_ball.mem_nhds hp)).of_le (by exact_mod_cast (show k+1 ≤ k+2 by omega))
    have hBb : ContDiffAt ℝ (k+1) (B p) (z.re,z.im) :=
      ((hh.2.2.1.2.2.2.1 _ hp).contDiffAt (Metric.isOpen_ball.mem_nhds hp)).of_le (by exact_mod_cast (show k+1 ≤ k+2 by omega))
    have ha : ContDiffAt ℝ (k+1) (a p) z := hAa.comp z Complex.equivRealProdCLM.contDiff.contDiffAt
    have hb : ContDiffAt ℝ (k+1) (b p) z := hBb.comp z Complex.equivRealProdCLM.contDiff.contDiffAt
    have hm : ContDiffAt ℝ (k+1) (fun z => Complex.mk (a p z) (b p z)) z := by
      have he : (fun z => Complex.mk (a p z) (b p z)) = Complex.equivRealProdCLM.symm ∘ (fun z => (a p z,b p z)) := by
        funext w; apply Complex.ext <;> simp
      rw [he]
      exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z (ha.prodMk hb)
    have hi : ContDiffAt ℝ (k+1) (fun z : ℂ => z⁻¹) z :=
      ((contDiffAt_id.inv hzne : ContDiffAt ℂ (k+1) (fun z : ℂ => z⁻¹) z)).restrict_scalars ℝ
    simpa [R,div_eq_mul_inv] using hm.mul hi
  exact ⟨hbotA,hbotB,uniform_complexLog_one_add_im_linearRate_holder R k hα hα1 hR hs hbotre hbotim⟩

/-- The literal relative complex error of the common critical-branch inverse
has an imaginary logarithm with uniform linear physical Hölder rate. -/
theorem criticalBranch_physical_inverse_relativeLog_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      let R := fun z : ℂ => ((c:ℂ)*Complex.mk (W (z.re,z.im)).1 (W (z.re,z.im)).2-z)/z
      ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => (Complex.log (1+R z)).im) ∧
        scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => (Complex.log (1+R z)).im) ≤ C*ρ ∧
        (∀ z ∈ complexHalfAnnulus ρ (2*ρ), ‖R z‖ < 1 ∧
          H (W (z.re,z.im)) = (z.re,z.im) ∧ (0 ≤ (W (z.re,z.im)).1 ↔ 0 ≤ z.re) ∧
          ‖W (z.re,z.im)‖ ≤ 4*‖(z.re,z.im)‖) ∧
        MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => c*(W (z.re,z.im)).1-z.re) ∧
        scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => c*(W (z.re,z.im)).1-z.re) ≤ C*ρ^2 ∧
        MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => c*(W (z.re,z.im)).2-z.im) ∧
        scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => c*(W (z.re,z.im)).2-z.im) ≤ C*ρ^2 := by
  obtain ⟨r,δ,C,hr,hδ,hC,hbound⟩ :=
    criticalBranch_physical_inverse_coordinateErrors_scaled_holder (k+2) hα hα1
  let P := {d : ℝ // 0 < d ∧ d ≤ 1/2} × Real.Angle
  let W (p : P) : ℝ × ℝ → ℝ × ℝ :=
    let c := realizationCriticalParameter p.1.1
    let H := nativeBoundaryHorizontal c p.2.toReal
    let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
    let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
    fun x => G (c⁻¹ • x)
  let A (p : P) (x : ℝ × ℝ) := realizationCriticalParameter p.1.1*(W p x).1-x.1
  let B (p : P) (x : ℝ × ℝ) := realizationCriticalParameter p.1.1*(W p x).2-x.2
  have hAB : ∀ p : P, ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      MemScaledHolder (Metric.ball 0 ρ) (k+2) α ρ (A p) ∧
      scaledHolderNorm (Metric.ball 0 ρ) (k+2) α ρ (A p) ≤ C*ρ^2 ∧
      MemScaledHolder (Metric.ball 0 ρ) (k+2) α ρ (B p) ∧
      scaledHolderNorm (Metric.ball 0 ρ) (k+2) α ρ (B p) ≤ C*ρ^2 := by
    intro p ρ hρ hρδ
    exact (hbound p.1.1 p.1.2.1 p.1.2.2 p.2).2 ρ hρ hρδ
  obtain ⟨⟨εA,KA,hεA,hKA,hAholder⟩,⟨εB,KB,hεB,hKB,hBholder⟩,⟨ε,K,hε,hK,hlog⟩⟩ :=
    uniform_coordinateErrors_relativeLog_holder A B k hα hα1 hδ hC hAB
  let e := min ε (min (δ/3) (min (1/(18*C+1)) (min εA εB)))
  let M := max K (max KA KB)
  refine ⟨r,e,M,hr,by dsimp [e]; positivity,lt_of_lt_of_le hK (le_max_left _ _),?_⟩
  intro d hd hdhalf φ
  dsimp only
  intro ρ hρ hρε
  let p : P := (⟨d,hd,hdhalf⟩,φ)
  have hρε₁ : ρ < ε := hρε.trans_le (min_le_left _ _)
  have hρA : ρ < εA := (((hρε.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hρB : ρ < εB := (((hρε.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hρδ : 3*ρ < δ := by
    have hx := (hρε.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    linarith
  have hρsmall : ρ < 1/(18*C+1) := ((hρε.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hh := hlog p ρ hρ hρε₁
  have he : (fun z : ℂ => Complex.mk (A p (z.re,z.im)) (B p (z.re,z.im))/z) =
      (fun z => ((realizationCriticalParameter d:ℂ)*Complex.mk (W p (z.re,z.im)).1 (W p (z.re,z.im)).2-z)/z) := by
    funext z
    congr 1
    apply Complex.ext <;> simp [A,B,p]
  change MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ
      (fun z => (Complex.log (1+(fun z => Complex.mk (A p (z.re,z.im)) (B p (z.re,z.im))/z) z)).im) ∧
    scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ
      (fun z => (Complex.log (1+(fun z => Complex.mk (A p (z.re,z.im)) (B p (z.re,z.im))/z) z)).im) ≤ K*ρ at hh
  rw [he] at hh
  have hAc := hAholder p ρ hρ hρA
  have hBc := hBholder p ρ hρ hρB
  refine ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.le),?_,
    hAc.1,hAc.2.trans (mul_le_mul_of_nonneg_right ((le_max_left KA KB).trans (le_max_right K _)) (sq_nonneg _)),
    hBc.1,hBc.2.trans (mul_le_mul_of_nonneg_right ((le_max_right KA KB).trans (le_max_right K _)) (sq_nonneg _))⟩
  intro z hz
  have hball : (z.re,z.im) ∈ Metric.ball (0:ℝ × ℝ) (3*ρ) := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt ((Complex.abs_re_le_norm z).trans_lt (by linarith [hz.1.2]))
      ((Complex.abs_im_le_norm z).trans_lt (by linarith [hz.1.2]))
  have hcoords := hAB p (3*ρ) (by positivity) hρδ
  have hAat : ContDiffAt ℝ 0 (A p) (z.re,z.im) :=
    ((hcoords.1.2.2.2.1 _ hball).contDiffAt (Metric.isOpen_ball.mem_nhds hball)).of_le (by simp)
  have hBat : ContDiffAt ℝ 0 (B p) (z.re,z.im) :=
    ((hcoords.2.2.1.2.2.2.1 _ hball).contDiffAt (Metric.isOpen_ball.mem_nhds hball)).of_le (by simp)
  have hA := (scaled_jet_le_norm_of_contDiffAt Metric.isOpen_ball.uniqueDiffOn hcoords.1
    (show 0 ≤ k+2 by omega) hball hAat).trans hcoords.2.1
  have hB := (scaled_jet_le_norm_of_contDiffAt Metric.isOpen_ball.uniqueDiffOn hcoords.2.2.1
    (show 0 ≤ k+2 by omega) hball hBat).trans hcoords.2.2.2
  simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hA hB
  have hnum : ‖Complex.mk (A p (z.re,z.im)) (B p (z.re,z.im))‖ ≤ 18*C*ρ^2 := by
    have hn := Complex.norm_le_abs_re_add_abs_im (Complex.mk (A p (z.re,z.im)) (B p (z.re,z.im)))
    change ‖Complex.mk (A p (z.re,z.im)) (B p (z.re,z.im))‖ ≤ |A p (z.re,z.im)|+|B p (z.re,z.im)| at hn
    nlinarith
  have hnormz : 0 < ‖z‖ := hρ.trans_le hz.1.1
  have hR : ‖Complex.mk (A p (z.re,z.im)) (B p (z.re,z.im))/z‖ ≤ 18*C*ρ := by
    rw [norm_div,div_le_iff₀ hnormz]
    nlinarith [mul_nonneg (show 0 ≤ 18*C*ρ by positivity) (sub_nonneg.mpr hz.1.1)]
  have hsmall : 18*C*ρ < 1 := by
    have hx := (lt_div_iff₀ (show 0 < 18*C+1 by positivity)).mp hρsmall
    nlinarith
  have hhR := hR.trans_lt hsmall
  have hhR' : ‖(fun z : ℂ => Complex.mk (A p (z.re,z.im)) (B p (z.re,z.im))/z) z‖ < 1 := hhR
  rw [he] at hhR'
  have hx : (z.re,z.im) ∈ Metric.closedBall (0:ℝ × ℝ) δ :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball hρδ.le hball)
  exact ⟨hhR',(hbound d hd hdhalf φ).1 _ hx⟩


/-- The actual inverse changes the principal angle by a uniformly linear
scaled Hölder amount throughout the closed physical half-annulus. -/
theorem criticalBranch_physical_inverse_argument_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
      let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
      let J := fun z : ℂ => Complex.arg (Complex.mk (W (z.re,z.im)).1 (W (z.re,z.im)).2)-Complex.arg z
      ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ J ∧
        scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ J ≤ C*ρ ∧
        (∀ z ∈ complexHalfAnnulus ρ (2*ρ),
          H (W (z.re,z.im)) = (z.re,z.im) ∧ (0 ≤ (W (z.re,z.im)).1 ↔ 0 ≤ z.re) ∧
          ‖W (z.re,z.im)‖ ≤ 4*‖(z.re,z.im)‖) ∧
        MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => c*(W (z.re,z.im)).1-z.re) ∧
        scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => c*(W (z.re,z.im)).1-z.re) ≤ C*ρ^2 ∧
        MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => c*(W (z.re,z.im)).2-z.im) ∧
        scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => c*(W (z.re,z.im)).2-z.im) ≤ C*ρ^2 := by
  obtain ⟨r,δ,C,hr,hδ,hC,hbound⟩ := criticalBranch_physical_inverse_relativeLog_holder k hα hα1
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let G := invFunOn (fun w => w+D w) (Metric.ball 0 r)
  let W := fun x : ℝ × ℝ => G (c⁻¹ • x)
  let R := fun z : ℂ => ((c:ℂ)*Complex.mk (W (z.re,z.im)).1 (W (z.re,z.im)).2-z)/z
  let J := fun z : ℂ => Complex.arg (Complex.mk (W (z.re,z.im)).1 (W (z.re,z.im)).2)-Complex.arg z
  have hc : 0 < c := by have hh := realizationCriticalParameter_ge_half hdhalf; linarith
  intro ρ hρ hρδ
  let S := complexHalfAnnulus ρ (2*ρ)
  have hb := hbound d hd hdhalf φ ρ hρ hρδ
  change MemScaledHolder S k α ρ (fun z => (Complex.log (1+R z)).im) ∧
    scaledHolderNorm S k α ρ (fun z => (Complex.log (1+R z)).im) ≤ C*ρ ∧
    (∀ z ∈ S, ‖R z‖ < 1 ∧ H (W (z.re,z.im)) = (z.re,z.im) ∧
      (0 ≤ (W (z.re,z.im)).1 ↔ 0 ≤ z.re) ∧
          ‖W (z.re,z.im)‖ ≤ 4*‖(z.re,z.im)‖) ∧
    MemScaledHolder S k α ρ (fun z => c*(W (z.re,z.im)).1-z.re) ∧
    scaledHolderNorm S k α ρ (fun z => c*(W (z.re,z.im)).1-z.re) ≤ C*ρ^2 ∧
    MemScaledHolder S k α ρ (fun z => c*(W (z.re,z.im)).2-z.im) ∧
    scaledHolderNorm S k α ρ (fun z => c*(W (z.re,z.im)).2-z.im) ≤ C*ρ^2 at hb
  have heq : EqOn (fun z => (Complex.log (1+R z)).im) J S := by
    intro z hz
    have hzne : z ≠ 0 := norm_pos_iff.mp (hρ.trans_le hz.1.1)
    have hsmall := (hb.2.2.1 z hz).1
    have honeRe : 0 < (1+R z).re := by
      have hh := Complex.abs_re_le_norm (R z)
      simp only [Complex.add_re,Complex.one_re]
      linarith [neg_abs_le (R z).re]
    have hone : 1+R z ≠ 0 := by
      intro he
      have hh : (1+R z).re = 0 := by rw [he]; rfl
      linarith
    have hA := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hz.2)
    have hB := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl honeRe))
    have hsum : Complex.arg z+Complex.arg (1+R z) ∈ Ioc (-Real.pi) Real.pi := by
      constructor <;> linarith [Real.pi_pos]
    have harg := Complex.arg_mul hzne hone hsum
    have he : z*(1+R z) = (c:ℂ)*Complex.mk (W (z.re,z.im)).1 (W (z.re,z.im)).2 := by
      dsimp [R]
      field_simp
      ring
    rw [he,Complex.arg_real_mul _ hc] at harg
    simp only [Complex.log_im]
    dsimp [J]
    linarith
  have hnorm := congrArg ENNReal.toReal (eScaledHolderNorm_congr S k α ρ heq)
  change scaledHolderNorm S k α ρ (fun z => (Complex.log (1+R z)).im) = scaledHolderNorm S k α ρ J at hnorm
  refine ⟨hb.1.congr heq,?_,fun z hz => (hb.2.2.1 z hz).2,hb.2.2.2⟩
  rw [← hnorm]
  exact hb.2.1


end SteklovLean.Realization.Finite
