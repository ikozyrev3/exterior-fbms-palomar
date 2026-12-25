module

public import SteklovLean.Realization.Finite.AnnulusGraphExp
public import SteklovLean.Realization.Finite.ArticleExactAuxiliaryNormalTube

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient

def Radial (z : (E × E) × ℝ) : Prop :=
  DifferentiableAt ℝ endpoint z ∧
  (‖z.1.1‖ = 1 → inner ℝ z.1.1 z.1.2 = 0 → ∀ k : ℝ,
    fderiv ℝ endpoint z ((-z.1.1,k • z.1.1 - z.1.2),0) =
      (k*z.2-1) • endpoint z)

theorem radial_near (p v : E) (hp : ‖p‖ = 1) (ht : inner ℝ p v = 0) :
    ∀ᶠ z in 𝓝 ((p,v),(0:ℝ)), Radial z := by
  obtain ⟨δ,α,hδ,hs,h0,hf,hj,_⟩ :=
    articleAuxiliaryAmbientGeodesicSpray_radialJacobi_variation_nearby p v hp ht
  let q := (p,v)
  have ho : IsOpen (ball q δ ×ˢ ball (0:ℝ) δ) := isOpen_ball.prod isOpen_ball
  have hm : (q,(0:ℝ)) ∈ ball q δ ×ˢ ball (0:ℝ) δ :=
    ⟨mem_ball_self hδ,mem_ball_self hδ⟩
  have hn := (hs.continuousOn.continuousAt (ho.mem_nhds hm)).fst.norm
  have hm' : ‖(α (q,0)).1‖ ∈ Ioo (1/2:ℝ) 2 := by
    rw [h0 q hm.1,hp]; norm_num
  obtain ⟨r,hr,hrb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds hm) (hn.preimage_mem_nhds (isOpen_Ioo.mem_nhds hm')))
  let U := ball q r ×ˢ ball (0:ℝ) (r/2)
  have hu : IsOpen U := isOpen_ball.prod isOpen_ball
  have hb (z : (E × E) × ℝ) (hz : z ∈ U) (s : ℝ) (hs' : s ∈ Ioo (-2:ℝ) 2) :
      (z.1,z.2*s) ∈ ball (q,(0:ℝ)) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨hz.1,?_⟩
    have hh : |z.2| < r/2 := by simpa [mem_ball] using hz.2
    rw [dist_zero_right,Real.norm_eq_abs,abs_mul]
    nlinarith [abs_nonneg z.2,abs_lt.mpr hs']
  have he (z : (E × E) × ℝ) (hz : z ∈ U) : endpoint z = (α z).1 := by
    apply (flow_endpoint (z := z) (g := fun s => α (z.1,s))
      (h0 _ (hrb (hb z hz 0 (by norm_num))).1.1) ?_).1
    intro s hst
    obtain ⟨⟨ha,hb'⟩,hl,hh⟩ := hrb (hb z hz s hst)
    refine ⟨norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 1/2) hl),?_⟩
    have heq := articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_cylinder_on_open_collar
      (α (z.1,z.2*s)).1 (α (z.1,z.2*s)).2 hl hh
    rw [heq]
    exact hf _ ha _ hb'
  filter_upwards [hu.mem_nhds (show (q,(0:ℝ)) ∈ U from
    ⟨mem_ball_self hr,mem_ball_self (half_pos hr)⟩)] with z hz
  have he' : endpoint =ᶠ[𝓝 z] fun w => (α w).1 :=
    Filter.Eventually.mono (hu.mem_nhds hz) he
  have hz' := (hrb (hb z hz 1 (by norm_num))).1
  rw [mul_one] at hz'
  have hd := (hs.contDiffAt (ho.mem_nhds hz')).differentiableAt (by simp)
  refine ⟨hd.fst.congr_of_eventuallyEq he',?_⟩
  intro hp' ht' k
  have hc := hd.hasFDerivAt.comp z.1
    ((hasFDerivAt_id (𝕜 := ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1 (𝕜 := ℝ)))
  have hj' := hj z.1 hz'.1 hp' ht' k z.2 hz'.2
  rw [he'.fderiv_eq,he'.eq_of_nhds,hd.hasFDerivAt.fst.fderiv]
  change (fderiv ℝ (α ∘ fun w => (id w,z.2)) z.1 _).1 = _ at hj'
  rw [hc.fderiv] at hj'
  exact hj'

theorem uniform_radial :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (p v : E) (h : ℝ), ‖p‖ = 1 → ‖v‖ = 1 →
      inner ℝ p v = 0 → |h| < ε → Radial ((p,v),h) := by
  let K := {q : E × E | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧ inner ℝ q.1 q.2 = 0}
  have hK : IsCompact K := by
    have hc : IsClosed K := (isClosed_eq continuous_fst.norm continuous_const).inter
      ((isClosed_eq continuous_snd.norm continuous_const).inter
        (isClosed_eq (continuous_fst.inner continuous_snd) continuous_const))
    apply (isCompact_closedBall (0 : E × E) 1).of_isClosed_subset hc
    intro q hq
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,hq.1,hq.2.1,max_self]
  have hi : K ×ˢ ({0} : Set ℝ) ⊆ interior {z | Radial z} := by
    rintro ⟨q,t⟩ ⟨hq,ht⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (radial_near q.1 q.2 hq.1 hq.2.2)
  obtain ⟨U,V,_,hv,hu,h0,hs⟩ := generalized_tube_lemma hK isCompact_singleton isOpen_interior hi
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨ε,hε,fun p v h hp hn ht hh => ?_⟩
  change ((p,v),h) ∈ {z | Radial z}
  exact interior_subset (hs (show ((p,v),h) ∈ U ×ˢ V from
    ⟨hu ⟨hp,hn,ht⟩,hb (by simpa [mem_ball] using hh)⟩))

theorem endpoint_scale (p v : E) (h s : ℝ) :
    endpoint ((p,Real.exp s • v),Real.exp (-s)*h) = endpoint ((p,v),h) := by
  have he : ExpEndpoint p (Real.exp s • v) (Real.exp (-s)*h) = ExpEndpoint p v h := by
    funext y
    unfold ExpEndpoint
    rw [velocity_eq,velocity_eq,smul_smul,Real.exp_neg,
      show (Real.exp s)⁻¹ * h * Real.exp s = h by field_simp]
  let chooseEnd := fun (P : E → Prop) => @dite E (∃ y, P y) (Classical.propDecidable _)
    (fun h => h.choose) (fun _ => p)
  exact congrArg chooseEnd he

theorem radial_graph {p v : ℝ → E} {u : ℝ → ℝ} {a c k : ℝ}
    (hp : ‖p a‖ = 1) (ht : inner ℝ (p a) (v a) = 0)
    (hr : Radial ((p a,v a),u a))
    (hdp : HasDerivAt p (c • p a) a)
    (hdv : HasDerivAt v (k • c • p a) a)
    (hdu : HasDerivAt u (c*u a) a) :
    HasDerivAt (fun t => endpoint ((p t,v t),u t))
      ((c*(1+k*u a)) • endpoint ((p a,v a),u a)) a := by
  let s := fun t : ℝ => c*(t-a)
  have hs : HasDerivAt s c a := by
    simpa [s] using ((hasDerivAt_id' a).sub_const a).const_mul c
  have h0 : s a = 0 := by simp [s]
  let z := fun t => ((p t,Real.exp (s t) • v t),Real.exp (-s t)*u t)
  have hz : z a = ((p a,v a),u a) := by simp [z,h0]
  have hd : HasDerivAt z ((-c) • ((-p a,(-k) • p a-v a),(0:ℝ))) a := by
    have hv := hs.exp.smul hdv
    have hu := hs.neg.exp.mul hdu
    rw [h0,Real.exp_zero] at hv
    rw [Pi.neg_apply,h0,neg_zero,Real.exp_zero] at hu
    convert (hdp.prodMk hv).prodMk hu using 1
    simp only [Prod.smul_mk,smul_zero,one_mul,one_smul]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · dsimp; module
    · dsimp; module
    · dsimp; ring
  have hc := (show DifferentiableAt ℝ endpoint (z a) by rw [hz]; exact hr.1).hasFDerivAt.comp_hasDerivAt a hd
  rw [hz,map_smul,hr.2 hp ht (-k),smul_smul,
    show -c * (-k*u a-1) = c*(1+k*u a) by ring] at hc
  simpa only [Function.comp_def,z,endpoint_scale] using hc

end SteklovLean.Realization.Finite.AnnulusGraph


