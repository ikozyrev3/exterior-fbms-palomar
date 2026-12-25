module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ArticleForcedFullImmersion
public import SteklovLean.Realization.Finite.ArticleNormalPieces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The continuous unit normal of the core of a full bridge. The cylinder is cut into two
closed half cylinders, which have planar parametrizations. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
private abbrev Plane := ℝ × ℝ

theorem fullLift_periodic (χ : ℝ → ℝ) (a k b c : ℝ) (B : ℝ → ℝ → ℝ) {φ ψ : ℝ}
    (h : (φ : Real.Angle) = ψ) (s : ℝ) :
    fderiv ℝ (fullLift χ a k b c B) (s,φ) = fderiv ℝ (fullLift χ a k b c B) (s,ψ) := by
  let v : Plane := (0,φ-ψ)
  have hv : ((φ-ψ : ℝ) : Real.Angle) = 0 := by rw [Real.Angle.coe_sub,h,sub_self]
  have per : (fun p => fullLift χ a k b c B (p+v)) = fullLift χ a k b c B := by
    funext p
    unfold fullLift
    have e1 : (p+v).1 = p.1 := by simp [v]
    have e2 : (((p+v).2 : ℝ) : Real.Angle) = p.2 := by
      rw [Prod.snd_add,Real.Angle.coe_add]
      change _ + ((φ-ψ : ℝ) : Real.Angle) = _
      rw [hv,add_zero]
    rw [e1,e2]
  have e := fderiv_comp_add_right (𝕜 := ℝ) (f := fullLift χ a k b c B) (x := (s,ψ)) v
  rw [per] at e
  rw [e]
  congr 1
  simp [v]

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c R α ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (B : ℝ → ℝ → ℝ)
    (hB : ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R (Function.uncurry B))
    (hM : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64)
    (hz : fderiv ℝ (Function.uncurry B) 0 = 0) (hsize : 2*a ≤ ρ) (hmatch : R = 5/2*ρ)

/-- The part of the core over a closed interval of angles of length `π`. -/
def coreHalf (χ : ℝ → ℝ) (a k b c ρ t : ℝ) : Set Plane :=
  {p | (p.1,(p.2 : Real.Angle)) ∈ fullDomain χ a k b c ρ ∧ p.2 ∈ Icc t (t+Real.pi)}

include hc he hs hn hm ha hk hb hB hM hz hsize hmatch in
theorem coreHalf_unitNormal (emb : IsClosedEmbedding (fullCoreMap χ a k b c ρ B)) (t : ℝ) :
    IsClosed (fullLift χ a k b c B '' coreHalf χ a k b c ρ t) ∧
    ∃ ν, unitNormalOn (fullLift χ a k b c B '' coreHalf χ a k b c ρ t) ν ∧
      ∀ p ∈ coreHalf χ a k b c ρ t,
        ν (fullLift χ a k b c B p) = unitCross (fderiv ℝ (fullLift χ a k b c B) p) := by
  let K := coreHalf χ a k b c ρ t
  let q : Plane → ℝ × Real.Angle := fun p => (p.1,(p.2 : Real.Angle))
  have hq : Continuous q := continuous_fst.prodMk (Real.Angle.continuous_coe.comp continuous_snd)
  have reg (p : Plane) (hp : p ∈ K) :
      ContDiffAt ℝ 6 (fullLift χ a k b c B) p ∧
        Function.Injective (fderiv ℝ (fullLift χ a k b c B) p) :=
    fullCore_regular hc he hs hn hm ha hk hb B hB hM hz hsize hmatch hp.1
  have comp : IsCompact K := by
    have h1 := (fullDomain_compact hc he hs hn hm ha hk hb hsize hmatch).image continuous_fst
    refine (h1.prod (isCompact_Icc (a := t) (b := t+Real.pi))).of_isClosed_subset ?_ ?_
    · exact ((fullDomain_compact hc he hs hn hm ha hk hb hsize hmatch).isClosed.preimage hq).inter
        (isClosed_Icc.preimage continuous_snd)
    · intro p hp
      exact ⟨⟨q p,hp.1,rfl⟩,hp.2⟩
  have cont : ContinuousOn (fullLift χ a k b c B) K :=
    fun p hp => (reg p hp).1.continuousAt.continuousWithinAt
  have inj : InjOn (fullLift χ a k b c B) K := by
    intro x hx y hy e
    have h1 : (⟨q x,hx.1⟩ : fullDomain χ a k b c ρ) = ⟨q y,hy.1⟩ := emb.injective e
    have h2 : q x = q y := congrArg Subtype.val h1
    have h3 : ((x.2-y.2 : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub,show (x.2 : Real.Angle) = y.2 from congrArg Prod.snd h2,sub_self]
    have h4 : |x.2-y.2| ≤ Real.pi := abs_le.mpr ⟨by linarith [hx.2.1,hy.2.2],by linarith [hx.2.2,hy.2.1]⟩
    have h5 : x.2-y.2 = 0 := by
      obtain ⟨n,hn'⟩ := Real.Angle.coe_eq_zero_iff.mp h3
      rw [zsmul_eq_mul] at hn'
      have h6 : |(n:ℝ)| < 1 := by
        rw [← hn',abs_mul,abs_of_pos Real.two_pi_pos] at h4
        nlinarith [Real.pi_pos]
      have h7 : n = 0 := by
        have : |n| < 1 := by exact_mod_cast h6
        exact Int.abs_lt_one_iff.mp this
      rw [← hn',h7]
      simp
    exact Prod.ext (show x.1 = y.1 from congrArg (fun z : ℝ × Real.Angle => z.1) h2) (sub_eq_zero.mp h5)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp comp
  have em : IsEmbedding (K.domRestrict (fullLift χ a k b c B)) :=
    ((continuousOn_iff_continuous_domRestrict.mp cont).isClosedEmbedding
      (injOn_iff_injective.mp inj)).isEmbedding
  exact ⟨(comp.image_of_continuousOn cont).isClosed,
    unitNormalOn_image (K := K) (f := fullLift χ a k b c B) em
      (fun p hp => ((reg p hp).1.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun p hp => (reg p hp).2)
      (fun p hp => ((reg p hp).1.continuousAt_fderiv (by norm_num)).continuousWithinAt)⟩

include hc he hs hn hm ha hk hb hB hM hz hsize hmatch in
/-- The continuous unit normal of the core of a full bridge. -/
theorem fullCore_unitNormal (emb : IsClosedEmbedding (fullCoreMap χ a k b c ρ B)) :
    ∃ ν, unitNormalOn (range (fullCoreMap χ a k b c ρ B)) ν ∧
      ∀ (s φ : ℝ), (s,(φ : Real.Angle)) ∈ fullDomain χ a k b c ρ →
        ν (fullLift χ a k b c B (s,φ)) = unitCross (fderiv ℝ (fullLift χ a k b c B) (s,φ)) := by
  let f := fullLift χ a k b c B
  let T : Bool → ℝ := fun e => if e then 0 else -Real.pi
  have h (e : Bool) := coreHalf_unitNormal hc he hs hn hm ha hk hb B hB hM hz hsize hmatch emb (T e)
  choose cl ν hν val using h
  -- equal points of the image have equal derivatives
  have der {x y : Plane} (hx : (x.1,(x.2 : Real.Angle)) ∈ fullDomain χ a k b c ρ)
      (hy : (y.1,(y.2 : Real.Angle)) ∈ fullDomain χ a k b c ρ) (e : f x = f y) :
      fderiv ℝ f x = fderiv ℝ f y := by
    have h1 : (⟨(x.1,(x.2 : Real.Angle)),hx⟩ : fullDomain χ a k b c ρ) = ⟨(y.1,(y.2 : Real.Angle)),hy⟩ :=
      emb.injective e
    have h2 := congrArg Subtype.val h1
    have h3 : x.1 = y.1 := congrArg (fun z : ℝ × Real.Angle => z.1) h2
    have h4 : (x.2 : Real.Angle) = y.2 := congrArg (fun z : ℝ × Real.Angle => z.2) h2
    obtain ⟨x1,x2⟩ := x
    obtain ⟨y1,y2⟩ := y
    dsimp only at h3 h4
    subst h3
    exact fullLift_periodic χ a k b c B h4 x1
  obtain ⟨μ,hμ,vμ⟩ := unitNormalOn_glue cl ν hν (by
    rintro i j _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    rw [val i x hx]
    change _ = ν j (f x)
    rw [← show f y = f x from e]
    exact (congrArg unitCross (der hx.1 hy.1 (show f x = f y from e.symm))).trans (val j y hy).symm)
  -- every point of the core lies in one of the halves
  have cover (p : ℝ × Real.Angle) (hp : p ∈ fullDomain χ a k b c ρ) :
      ∃ (e : Bool) (x : Plane), x ∈ coreHalf χ a k b c ρ (T e) ∧ x.1 = p.1 ∧ (x.2 : Real.Angle) = p.2 := by
    have h1 : (p.1,((p.2.toReal : ℝ) : Real.Angle)) ∈ fullDomain χ a k b c ρ := by
      rw [Real.Angle.coe_toReal]
      exact hp
    rcases le_total 0 p.2.toReal with h0 | h0
    · exact ⟨true,(p.1,p.2.toReal),⟨h1,by simp only [T,ite_true]; exact
        ⟨h0,by linarith [Real.Angle.toReal_le_pi p.2]⟩⟩,rfl,Real.Angle.coe_toReal _⟩
    · exact ⟨false,(p.1,p.2.toReal),⟨h1,by simp only [T,Bool.false_eq_true,ite_false]; exact
        ⟨(Real.Angle.neg_pi_lt_toReal p.2).le,by linarith⟩⟩,rfl,Real.Angle.coe_toReal _⟩
  have eq : (⋃ e, f '' coreHalf χ a k b c ρ (T e)) = range (fullCoreMap χ a k b c ρ B) := by
    ext X
    simp only [mem_iUnion]
    constructor
    · rintro ⟨e,x,hx,rfl⟩
      exact ⟨⟨_,hx.1⟩,rfl⟩
    · rintro ⟨⟨p,hp⟩,rfl⟩
      obtain ⟨e,x,hx,h1,h2⟩ := cover p hp
      refine ⟨e,x,hx,?_⟩
      change fullPoint χ a k b c B (x.1,(x.2 : Real.Angle)) = fullPoint χ a k b c B p
      rw [h1,h2]
  refine ⟨μ,eq ▸ hμ,?_⟩
  intro s φ hp
  obtain ⟨e,x,hx,h1,h2⟩ := cover _ hp
  have h3 : f x = f (s,φ) := by
    change fullPoint χ a k b c B (x.1,(x.2 : Real.Angle)) = fullPoint χ a k b c B (s,(φ : Real.Angle))
    rw [h1,h2]
  change μ (f (s,φ)) = _
  rw [← h3,vμ e _ ⟨x,hx,rfl⟩,val e x hx]
  exact congrArg unitCross (der hx.1 hp h3)

end SteklovLean.Realization.Finite.BridgeScale
