module

public import SteklovLean.Realization.Finite.ArticleFullGapLower

@[expose] public section

noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder FraserSargentProperEmbedding MazetMendesHalfCylinder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- One graph for all radii. Its parameter increments equal the inverse
used in the projected gap expansion on the whole disk of radius 3r. -/
theorem fullMiddle_physical {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ c : ℝ, 0 < c → c < 1 → ∀ p : HalfCylinder (Real.artanh c),
        dist (neckScale c) (neckScale (realizationCriticalParameter 0)) < η →
        dist (Real.tanh p.1) 1 < η → (annulusRadius c p.1)⁻¹ < η →
        let L := annulusRadius c p.1
        ∃ Q : ℝ × ℝ → ℝ × ℝ,
          let G := fun w => extChartAt (𝓡∂ 2) p p + increment (Q w)
          let B := fun w => height c p (G w)
          Q 0 = 0 ∧ B 0 = 0 ∧ fderiv ℝ B 0 = 0 ∧
          ∀ r : ℝ, 0 < r → r < η →
            let g := invFunOn (physicalRadiusNormalizedCoordinates p.1) (Metric.ball 0 (16*(r/L)))
            let S := Metric.ball (0:ℝ × ℝ) (3*r)
            (∀ w ∈ S, tangentProjection c p (G w) = w ∧ Q w = g (L⁻¹ • w) ∧ ‖Q w‖ < 1) ∧
            MemScaledHolder S 6 α (3*r) B ∧
            scaledHolderNorm S 6 α (3*r) B ≤ C*(3*r)^2 := by
  obtain ⟨g,ε,hε,hg⟩ := normalized_inverse 7
  let p₀ : ℝ × ℝ × ℝ := (neckScale (realizationCriticalParameter 0),1,0)
  have hv : ContDiff ℝ 7 (fun z : ℝ × (ℝ × ℝ) => vertical z.1 z.2) := by
    unfold vertical
    fun_prop
  have hf : ContDiffAt ℝ 7 (family g) (p₀,0) := by
    let T := fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => (z.1.2.1,z.1.2.2 • z.2)
    have hT : ContDiff ℝ 7 T := by unfold T; fun_prop
    have h0 : ContDiffAt ℝ 7 g (T (p₀,0)) := by
      simpa [T,p₀] using ((hg 1 (by simpa)).2 0 (Metric.mem_ball_self hε)).1
    exact contDiffAt_fst.fst.mul (hv.contDiffAt.comp _
      (contDiffAt_fst.snd.fst.prodMk (h0.comp _ hT.contDiffAt)))
  obtain ⟨δ,C,hδ,hC,hbound⟩ := flat_slices (family g) p₀ 6 (by decide) ha ha1 hf
  obtain ⟨_,t,_,ht,hinv⟩ := physicalRadius_projection_smooth_scaled_inverse 4 ha ha1
  let η := min (min δ (min ε 1)) t / 32
  have hη : 0 < η := by unfold η; positivity
  have hsmall : 32*η ≤ δ ∧ 32*η ≤ ε ∧ 32*η ≤ 1 ∧ 32*η ≤ t := by
    have he : 32*η = min (min δ (min ε 1)) t := by unfold η; ring
    simp [he]
  obtain ⟨hδ',hε',h1',ht'⟩ := hsmall
  refine ⟨η,C,hη,by positivity,?_⟩
  intro c hc hc1 p hn hb hL L
  let b := Real.tanh p.1
  let P := (neckScale c,b,L⁻¹)
  have hpos : 0 < L := annulusRadius_pos hc hc1 _
  have hP : P ∈ Metric.ball p₀ δ := by
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    change dist (neckScale c) (neckScale (realizationCriticalParameter 0)) < δ ∧
      dist (Real.tanh p.1) 1 < δ ∧ dist L⁻¹ 0 < δ
    rw [Real.dist_eq (L⁻¹),sub_zero,abs_of_pos (inv_pos.mpr hpos)]
    unfold L
    exact ⟨by linarith only [hn,hδ',hη],by linarith only [hb,hδ',hη],by linarith only [hL,hδ',hη]⟩
  have hb' : dist b 1 < ε := by unfold b; linarith only [hb,hε',hη]
  obtain ⟨h0,hg'⟩ := hg b hb'
  let Q := fun w : ℝ × ℝ => g (b,L⁻¹ • w)
  let G := fun w => extChartAt (𝓡∂ 2) p p + increment (Q w)
  let B := fun w => height c p (G w)
  have hq : Q 0 = 0 := by simp [Q,h0]
  have he : B = fun w => family g (P,w) := by
    funext w
    exact vertical_formula c hc hc1 p (Q w)
  have hB : B 0 = 0 := by
    rw [he]
    change neckScale c * vertical b (Q 0) = 0
    simp [hq,vertical]
  have hdB : fderiv ℝ B 0 = 0 := by
    rw [he]
    have hd : DifferentiableAt ℝ Q 0 := by
      have hsm : ContDiffAt ℝ 7 g (b,L⁻¹ • (0 : ℝ × ℝ)) := by
        rw [smul_zero]
        exact (hg' 0 (Metric.mem_ball_self hε)).1
      exact (hsm.differentiableAt (by norm_num)).comp 0
        (show DifferentiableAt ℝ (fun w : ℝ × ℝ => (b,L⁻¹ • w)) 0 by fun_prop)
    have hV : DifferentiableAt ℝ (vertical b) (Q 0) := by unfold vertical; fun_prop
    change fderiv ℝ (fun w => neckScale c * (vertical b ∘ Q) w) 0 = 0
    rw [((hV.hasFDerivAt.comp 0 hd.hasFDerivAt).const_mul (neckScale c)).fderiv,
      hq, vertical_flat]
    simp
  refine ⟨Q,hq,hB,hdB,?_⟩
  intro r hr hre g' S
  have hρ : 0 < r/L := by positivity
  have hle : r/L ≤ r := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_right hr.le (by unfold L; linarith only [hL,h1',hη])
  have hin := (hinv p.1 (16*(r/L)) (by positivity) (by linarith only [hle,hre,ht',hη])).1
  constructor
  · intro w hw
    let y := L⁻¹ • w
    have hy : ‖y‖ < 16*(r/L)/4 := by
      have hw' : ‖w‖ < 3*r := by simpa [S,mem_ball,dist_zero_right] using hw
      rw [show y = L⁻¹ • w from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
      rw [div_eq_mul_inv r]
      linarith only [mul_lt_mul_of_pos_left hw' (inv_pos.mpr hpos),mul_pos hr (inv_pos.mpr hpos)]
    obtain ⟨hmem,hproj,_⟩ := hin y (by rwa [mem_ball,dist_zero_right])
    have hmem' : g' y ∈ Metric.ball 0 ε :=
      ball_subset_ball (by linarith only [hle,hre,hη,hε'] : 16*(r/L) ≤ ε) hmem
    obtain ⟨_,hp,hu,huniq⟩ := hg' y (by rw [mem_ball,dist_zero_right]; linarith only [hy,hle,hre,hη,hε'])
    refine ⟨?_,(huniq _ hmem').mp ?_,hu⟩
    · change tangentProjection c p (extChartAt (𝓡∂ 2) p p + increment (Q w)) = w
      rw [projection_formula c hc hc1 p]
      change L • normalized (b,g (b,y)) = w
      rw [hp,smul_inv_smul₀ hpos.ne']
    · rw [normalized_eq_physical]
      exact hproj
  · change MemScaledHolder S 6 α (3*r) B ∧ scaledHolderNorm S 6 α (3*r) B ≤ C*(3*r)^2
    rw [he] at hB hdB ⊢
    exact hbound P hP (3*r) (by positivity) (by linarith only [hre,hη,hδ']) hB hdB

theorem fullMiddle_extension {r α C : ℝ} (hr : 0 < r) {B : ℝ × ℝ → ℝ}
    (hm : MemScaledHolder (ball 0 (3*r)) 6 α (3*r) B)
    (hn : scaledHolderNorm (ball 0 (3*r)) 6 α (3*r) B ≤ C*(3*r)^2) :
    ∃ H : ℝ × ℝ → ℝ, Continuous H ∧ EqOn B H (closedBall 0 (2*r)) ∧
      fderiv ℝ H 0 = fderiv ℝ B 0 ∧
      MemScaledHolder (ball 0 r) 6 α r H ∧
      scaledHolderNorm (ball 0 r) 6 α r H ≤ 9*C*r^2 ∧
      ∀ x ∈ closedBall 0 (2*r), |H x| ≤ 9*C*r^2 := by
  have hs : closedBall (0 : ℝ × ℝ) (2*r) ⊆ ball 0 (3*r) :=
    closedBall_subset_ball (by linarith)
  have hi : ball (0 : ℝ × ℝ) r ⊆ closedBall 0 (2*r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  let f : C(↥(closedBall (0 : ℝ × ℝ) (2*r)), ℝ) :=
    ⟨_,continuousOn_iff_continuous_domRestrict.mp (hm.2.2.2.1.continuousOn.mono hs)⟩
  obtain ⟨H,hH⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall f
  have he : EqOn B H (closedBall 0 (2*r)) := fun x hx =>
    (DFunLike.congr_fun hH ⟨x,hx⟩).symm
  have he' := he.mono hi
  have he0 : B =ᶠ[𝓝 0] H := Filter.eventuallyEq_iff_exists_mem.mpr ⟨_,ball_mem_nhds _ hr,he'⟩
  have hm' := memScaledHolder_subset isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn (hi.trans hs) hm
  refine ⟨H,H.continuous,he,he0.fderiv_eq.symm,(hm'.change_radius hr).congr he',?_,?_⟩
  · have h := scaledHolderNorm_radius_le hm' hr (Λ := 1) le_rfl (by linarith : r ≤ 1*(3*r))
    simp only [one_pow,one_mul] at h
    unfold scaledHolderNorm
    rw [← eScaledHolderNorm_congr _ _ _ _ he']
    exact h.trans ((scaledHolderNorm_subset_le isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn
      (hi.trans hs) hm).trans (hn.trans_eq (by ring)))
  · intro x hx
    rw [← he hx]
    exact (fullGraph_point_bound hm (hs hx)).trans (hn.trans_eq (by ring))

/-- On the entire moving strip the extension keeps the actual inverse
on the closed disk of twice the matching radius. -/
theorem fullMiddle_moving {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ p : HalfCylinder (Real.artanh c), |(p.1 : ℝ)-realizationCriticalHeight d| ≤ 1 →
      ∀ r : ℝ, 0 < r → r < η →
        let L := annulusRadius c p.1
        let Q := fun w : ℝ × ℝ => invFunOn (physicalRadiusNormalizedCoordinates p.1)
          (Metric.ball 0 (16*(r/L))) (L⁻¹ • w)
        let G := fun w => extChartAt (𝓡∂ 2) p p + increment (Q w)
        ∃ H : ℝ × ℝ → ℝ, Continuous H ∧ H 0 = 0 ∧ fderiv ℝ H 0 = 0 ∧
          MemScaledHolder (ball 0 r) 6 α r H ∧ scaledHolderNorm (ball 0 r) 6 α r H ≤ C*r^2 ∧
          ∀ w ∈ closedBall 0 (2*r), H w = height c p (G w) ∧ tangentProjection c p (G w) = w ∧
            0 < G w 0 ∧ |H w| ≤ C*r^2 := by
  obtain ⟨η,C,hη,hC,hbound⟩ := fullMiddle_physical ha ha1
  have hcont : Continuous (fun d => neckScale (realizationCriticalParameter d)) := by
    unfold neckScale realizationCriticalParameter
    fun_prop
  have hn := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine ⟨η,9*C,hη,by positivity,?_⟩
  filter_upwards [high_centres hη,small_inverse_radius hη,hn.eventually (Metric.ball_mem_nhds _ hη),
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with d hh hi hnear hd hd1
  intro c p hp r hr hre L Q G
  have hc := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd,hd1⟩
  obtain ⟨hu,hb,hL⟩ := hh p.1 hp
  obtain ⟨q,h0,hB,hD,hq⟩ := hbound c hc.1 hc.2 p hnear hb (hi _ hp)
  obtain ⟨hg,hm,hnorm⟩ := hq r hr hre
  obtain ⟨H,hH,he,hder,hmH,hnH,hval⟩ := fullMiddle_extension hr hm hnorm
  refine ⟨H,hH,(he (mem_closedBall_self (by positivity))).symm.trans hB,
    hder.trans hD,hmH,hnH,?_⟩
  intro w hw
  obtain ⟨hproj,heq,hsmall⟩ := hg w (closedBall_subset_ball (by linarith : 2*r < 3*r) hw)
  have hG : G w = extChartAt (𝓡∂ 2) p p + increment (q w) := by
    change q w = Q w at heq
    unfold G
    rw [heq]
  rw [hG]
  refine ⟨(he hw).symm,hproj,?_,hval w hw⟩
  have hfst : |(q w).1| < 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le _).trans_lt hsmall
  change 0 < (p.1 : ℝ) - Real.artanh (realizationCriticalParameter d) + (q w).1
  linarith only [hu,(abs_lt.mp hfst).1]

end SteklovLean.Realization.Finite.BridgeScale
