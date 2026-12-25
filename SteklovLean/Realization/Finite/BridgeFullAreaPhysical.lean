module

public import SteklovLean.Realization.Finite.BridgeFullAreaSlices
public import SteklovLean.Realization.Finite.BridgePhysicalHeight
public import SteklovLean.Realization.Finite.BridgeProjectionSmoothInverse
public import SteklovLean.Realization.Finite.ScaledHolderRadiusComparison

@[expose] public section

noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder FraserSargentProperEmbedding MazetMendesHalfCylinder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem normalized_eq_physical (t : ℝ) (z : ℝ × ℝ) :
    normalized (Real.tanh t,z) = physicalRadiusNormalizedCoordinates t z := by
  have hi : (Real.cosh t ^ 2)⁻¹ = 1 - Real.tanh t ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  simp only [normalized,physicalRadiusNormalizedCoordinates,div_eq_mul_inv,hi]
  ring_nf

/-- One graph for all radii. Its parameter increments equal the inverse
used in the projected gap expansion on the whole disk of radius 3r. -/
theorem fullBaseDensity_physical {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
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
            MemScaledHolder S 4 α r (fun x => fullBaseDensity B x - 1) ∧
            scaledHolderNorm S 4 α r (fun x => fullBaseDensity B x - 1) ≤ C*r^2 := by
  obtain ⟨g,ε,hε,hg⟩ := normalized_inverse 6
  let p₀ : ℝ × ℝ × ℝ := (neckScale (realizationCriticalParameter 0),1,0)
  have hv : ContDiff ℝ 6 (fun z : ℝ × (ℝ × ℝ) => vertical z.1 z.2) := by
    unfold vertical
    fun_prop
  have hf : ContDiffAt ℝ 6 (family g) (p₀,0) := by
    let T := fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => (z.1.2.1,z.1.2.2 • z.2)
    have hT : ContDiff ℝ 6 T := by unfold T; fun_prop
    have h0 : ContDiffAt ℝ 6 g (T (p₀,0)) := by
      simpa [T,p₀] using ((hg 1 (by simpa)).2 0 (Metric.mem_ball_self hε)).1
    exact contDiffAt_fst.fst.mul (hv.contDiffAt.comp _
      (contDiffAt_fst.snd.fst.prodMk (h0.comp _ hT.contDiffAt)))
  obtain ⟨δ,C,hδ,hC,hbound⟩ := fullBaseDensity_slices (family g) p₀ hf ha ha1
  obtain ⟨_,t,_,ht,hinv⟩ := physicalRadius_projection_smooth_scaled_inverse 4 ha ha1
  let η := min (min δ (min ε 1)) t / 32
  have hη : 0 < η := by unfold η; positivity
  have hsmall : 32*η ≤ δ ∧ 32*η ≤ ε ∧ 32*η ≤ 1 ∧ 32*η ≤ t := by
    have he : 32*η = min (min δ (min ε 1)) t := by unfold η; ring
    simp [he]
  obtain ⟨hδ',hε',h1',ht'⟩ := hsmall
  refine ⟨η,9*C,hη,by positivity,?_⟩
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
      have hsm : ContDiffAt ℝ 6 g (b,L⁻¹ • (0 : ℝ × ℝ)) := by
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
  · change MemScaledHolder S 4 α r (fun x => fullBaseDensity B x - 1) ∧
      scaledHolderNorm S 4 α r (fun x => fullBaseDensity B x - 1) ≤ 9*C*r^2
    rw [he] at hdB ⊢
    obtain ⟨hm,hn⟩ := hbound P hP (3*r) (by positivity) (by linarith only [hre,hη,hδ']) hdB
    refine ⟨hm.change_radius hr,?_⟩
    have h := scaledHolderNorm_radius_le hm hr (Λ := 1) le_rfl (by linarith only [hr] : r ≤ 1*(3*r))
    simp only [one_pow,one_mul] at h
    exact h.trans (hn.trans_eq (by ring))

end SteklovLean.Realization.Finite.BridgeScale
