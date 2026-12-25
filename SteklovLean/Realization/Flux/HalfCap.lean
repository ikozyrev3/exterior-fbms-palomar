module

public import SteklovLean.Realization.Finite.ArticleBridgeDefinitions
public import SteklovLean.Realization.Flux.HalfDensity

@[expose] public section

/-!
# The flux of a pair of graphs through a half cut

`half_cap` is the main formula of lem:flux at a half centre, for traces on the semicircle of radius `R`: the base jet `b`, at
distance `δ` from a symmetric one, and the increment
`v = a (log(2R/a) + R 𝔞(θ)) + β y + O(ΛaR)` with its gradient. The sum of the two fluxes minus twice the flux of the base is
`-2πaβ + O(a²R + a⁴/R³ + δa²/R)`, with a constant depending only on `Λ`, polynomially. `half_perturb` is the last statement of
lem:flux at a half centre.
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite

/-- The half circle of angles. -/
abbrev halfAngles : Set ℝ := Icc (-(Real.pi/2)) (Real.pi/2)

def cutNormal (θ : ℝ) : ℝ × ℝ := (Real.cos θ,Real.sin θ)

/-- The jet at the angle `θ` of the cut of radius `R`; `u` is the height with its gradient. -/
def cutJet (R : ℝ) (ax : ExteriorAmbient) (u : ℝ × (ℝ × ℝ)) (θ : ℝ) : Jet := (cutNormal θ,ax,R • cutNormal θ,u.1,u.2)

/-- The jet direction with height and gradient `u`. -/
def heightDir (u : ℝ × (ℝ × ℝ)) : Jet := (0,0,0,u.1,u.2)

/-- The even part of the leading increment: `a log(2r/a) + a r 𝔞(φ)` at `r = R`, with its gradient. -/
def evenPart (a R θ : ℝ) : ℝ × (ℝ × ℝ) :=
  (a*Real.log (2*R/a)+a*R*articleBridgeHalfA θ,
    (a/R*Real.cos θ-a*Real.cos θ^2,a/R*Real.sin θ-a*(θ+Real.sin θ*Real.cos θ)))

/-- The odd part of the leading increment: `β y`. -/
def oddPart (β R θ : ℝ) : ℝ × (ℝ × ℝ) := (β*(R*Real.sin θ),(0,β))

theorem heightDir_norm (u : ℝ × (ℝ × ℝ)) : ‖heightDir u‖ = ‖u‖ := by simp [heightDir,Prod.norm_def]

theorem heightDir_add (u v : ℝ × (ℝ × ℝ)) : heightDir u+heightDir v = heightDir (u+v) := by
  simp only [heightDir,Prod.mk_add_mk,add_zero]
  rfl

theorem heightDir_sub (u v : ℝ × (ℝ × ℝ)) : heightDir u-heightDir v = heightDir (u-v) := by
  simp only [heightDir,Prod.mk_sub_mk,sub_zero]
  rfl

theorem heightDir_neg (u : ℝ × (ℝ × ℝ)) : -heightDir u = heightDir (-u) := by
  simp only [heightDir,Prod.neg_mk,neg_zero]
  rfl

theorem heightDir_continuous : Continuous heightDir := by unfold heightDir; fun_prop

theorem cutJet_add (R : ℝ) (ax : ExteriorAmbient) (u v : ℝ × (ℝ × ℝ)) (θ : ℝ) :
    cutJet R ax u θ+heightDir v = cutJet R ax (u+v) θ := by
  simp only [cutJet,heightDir,Prod.mk_add_mk,add_zero]
  rfl

theorem cutJet_sub (R : ℝ) (ax : ExteriorAmbient) (u v : ℝ × (ℝ × ℝ)) (θ : ℝ) :
    cutJet R ax u θ-heightDir v = cutJet R ax (u-v) θ := by
  simp only [cutJet,heightDir,Prod.mk_sub_mk,sub_zero]
  rfl

theorem cutNormal_norm (θ : ℝ) : ‖cutNormal θ‖ ≤ 1 :=
  norm_prod_le_iff.mpr ⟨Real.abs_cos_le_one θ,Real.abs_sin_le_one θ⟩

theorem vec3_norm (h : ℝ) : ‖vec3 h 0 1‖ ≤ |h|+1 := by
  have e : ‖vec3 h 0 1‖^2 = h^2+1 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [e]
  nlinarith [sq_abs h,abs_nonneg h]

theorem cutJet_mem {R δ h : ℝ} {ax : ExteriorAmbient} {u : ℝ × (ℝ × ℝ)} (hR : 0 ≤ R) (hR1 : R ≤ 1/4)
    (hδ : δ ≤ 1) (hh : |h| ≤ 4) (hax : ‖ax-vec3 h 0 1‖ ≤ δ) (hu : ‖u‖ ≤ 1/4) (θ : ℝ) : cutJet R ax u θ ∈ smallJets := by
  have b : ‖R • cutNormal θ‖ ≤ 1/4 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
    nlinarith [cutNormal_norm θ,norm_nonneg (cutNormal θ)]
  have c : ‖ax‖ ≤ 8 := by
    have := norm_add_le (ax-vec3 h 0 1) (vec3 h 0 1)
    rw [sub_add_cancel] at this
    linarith [vec3_norm h]
  exact ⟨by simpa [cutJet] using cutNormal_norm θ,by simpa [cutJet] using c,by simpa [cutJet] using b,
    by simpa [cutJet] using (norm_fst_le u).trans hu,by simpa [cutJet] using ((norm_snd_le u).trans hu).trans (by norm_num)⟩

theorem centre_small {h : ℝ} (hh : |h| ≤ 4) (θ : ℝ) : centreJet (cutNormal θ) h ∈ smallJets := by
  have := cutJet_mem (R := 0) (δ := 0) (h := h) (ax := vec3 h 0 1) (u := 0) le_rfl (by norm_num) (by norm_num) hh
    (by simp) (by simp) θ
  simpa [cutJet,centreJet] using this

theorem cutJet_centre {R δ h ρ : ℝ} {ax : ExteriorAmbient} {u : ℝ × (ℝ × ℝ)} (hR : 0 ≤ R) (hRρ : R ≤ ρ) (hδ : δ ≤ ρ)
    (hax : ‖ax-vec3 h 0 1‖ ≤ δ) (hu : ‖u‖ ≤ ρ) (θ : ℝ) : ‖cutJet R ax u θ-centreJet (cutNormal θ) h‖ ≤ ρ := by
  have b : ‖R • cutNormal θ‖ ≤ ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
    nlinarith [cutNormal_norm θ,norm_nonneg (cutNormal θ)]
  have ρ0 : 0 ≤ ρ := hR.trans hRρ
  have e : cutJet R ax u θ-centreJet (cutNormal θ) h = (0,ax-vec3 h 0 1,R • cutNormal θ,u.1,u.2) := by
    simp [cutJet,centreJet]
  rw [e]
  exact norm_prod_le_iff.mpr ⟨by simpa using ρ0,norm_prod_le_iff.mpr ⟨hax.trans hδ,norm_prod_le_iff.mpr ⟨b,
    norm_prod_le_iff.mpr ⟨(norm_fst_le u).trans hu,(norm_snd_le u).trans hu⟩⟩⟩⟩

/-- The reflection of a height jet. -/
def heightMirror (u : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (u.1,(u.2.1,-u.2.2))

theorem mirror_heightDir (u : ℝ × (ℝ × ℝ)) : jetMirror (heightDir u) = heightDir (heightMirror u) := by
  have e : mirror 0 = 0 := by simpa using mirror_smul 0 0
  rw [jetMirror_apply]
  simp [heightDir,heightMirror,e]

theorem cutJet_mirror {R h : ℝ} {u : ℝ → ℝ × (ℝ × ℝ)} {θ : ℝ} (hu : u (-θ) = heightMirror (u θ)) :
    cutJet R (vec3 h 0 1) (u (-θ)) (-θ) = jetMirror (cutJet R (vec3 h 0 1) (u θ) θ) := by
  have e : mirror (vec3 h 0 1) = vec3 h 0 1 := by
    ext i
    fin_cases i <;> simp [mirror,vec3]
  rw [jetMirror_apply,hu]
  simp [cutJet,cutNormal,heightMirror,e]

theorem halfA_bound {θ : ℝ} (h : θ ∈ halfAngles) : |articleBridgeHalfA θ| ≤ 3 := by
  have p := Real.pi_lt_d2
  have t : |θ| ≤ 1.6 := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  unfold articleBridgeHalfA
  have h₁ := Real.abs_cos_le_one θ
  have h₂ := Real.abs_sin_le_one θ
  calc _ ≤ |Real.cos θ|+|θ| * |Real.sin θ| := by
        rw [← abs_mul,← abs_neg (Real.cos θ)]; exact abs_sub _ _
    _ ≤ 1+1.6*1 := by gcongr
    _ ≤ 3 := by norm_num

theorem evenPart_bounds {a R Λ θ : ℝ} (ha : 0 < a) (hR : 0 < R) (hR1 : R ≤ 1/4) (hΛ : 1 ≤ Λ)
    (hl : |Real.log (2*R/a)| ≤ Λ) (h : θ ∈ halfAngles) :
    ‖evenPart a R θ-(0,(a/R) • cutNormal θ)‖ ≤ 4*Λ*a ∧ ‖(a/R) • cutNormal θ‖ ≤ a/R := by
  have c := Real.abs_cos_le_one θ
  have s := Real.abs_sin_le_one θ
  have p := Real.pi_lt_d2
  have t : |θ| ≤ 1.6 := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have A := halfA_bound h
  constructor
  · have e : evenPart a R θ-(0,(a/R) • cutNormal θ) =
        (a*Real.log (2*R/a)+a*R*articleBridgeHalfA θ,(-(a*Real.cos θ^2),-(a*(θ+Real.sin θ*Real.cos θ)))) := by
      ext <;> simp [evenPart,cutNormal]
    rw [e]
    refine norm_prod_le_iff.mpr ⟨?_,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hR]
      have := mul_le_mul_of_nonneg_left hl ha.le
      have h₂ : a*R*|articleBridgeHalfA θ| ≤ a*(1/4)*3 := by gcongr
      nlinarith
    · change |_| ≤ _
      rw [abs_neg,abs_mul,abs_pow,abs_of_pos ha]
      have : |Real.cos θ|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) c
      nlinarith
    · change |_| ≤ _
      rw [abs_neg,abs_mul,abs_of_pos ha]
      have : |θ+Real.sin θ*Real.cos θ| ≤ 1.6+1*1 := (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
      nlinarith
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ha hR)]
    exact mul_le_of_le_one_right (div_pos ha hR).le (cutNormal_norm θ)

/-- **The cap flux at a half centre**, for traces on the cut. -/
theorem half_cap : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ {R a β δ h Λ : ℝ} {ax : ExteriorAmbient} {b bs v : ℝ → ℝ × (ℝ × ℝ)},
    0 < a → 0 < R → 1 ≤ Λ → Λ*R ≤ κ → Λ*(a/R) ≤ κ → 0 ≤ δ → δ ≤ κ → |h| ≤ 4 → ‖ax-vec3 h 0 1‖ ≤ δ →
    |Real.log (2*R/a)| ≤ Λ → |β| ≤ Λ*a →
    ContinuousOn b halfAngles → ContinuousOn bs halfAngles → ContinuousOn v halfAngles →
    (∀ θ ∈ halfAngles, ‖b θ‖ ≤ Λ*R ∧ ‖bs θ‖ ≤ Λ*R ∧ ‖b θ-bs θ‖ ≤ δ ∧ bs (-θ) = heightMirror (bs θ)) →
    (∀ θ ∈ halfAngles, ‖v θ-(evenPart a R θ+oddPart β R θ)‖ ≤ Λ*a*R) →
    |R*(∫ θ in -(Real.pi/2)..Real.pi/2, (halfDensity (cutJet R ax (b θ+v θ) θ)+halfDensity (cutJet R ax (b θ-v θ) θ)-
      2*halfDensity (cutJet R ax (b θ) θ)))+2*Real.pi*a*β| ≤ C*Λ^4*(a^2*R+a^4/R^3+δ*a^2/R) := by
  obtain ⟨M,hM,jb⟩ := halfDensity_bound
  refine ⟨20000*Real.pi*M,1/64,by positivity,by norm_num,?_⟩
  intro R a β δ h Λ ax b bs v ha hR hΛ hΛR hΛa hδ hδκ hh hax hl hβ cb cbs cv hb hv
  have hR1 : R ≤ 1/64 := by nlinarith
  have aR : 0 < a/R := div_pos ha hR
  have aaR : a ≤ a/R := by rw [le_div_iff₀ hR]; nlinarith
  have Λ0 : 0 < Λ := by linarith
  have β0 := abs_nonneg β
  have odd (θ : ℝ) : ‖oddPart β R θ-(0,((0:ℝ),β))‖ ≤ Λ*a*R ∧ ‖oddPart β R θ‖ ≤ Λ*a := by
    have s : |β*(R*Real.sin θ)| ≤ Λ*a*R := by
      rw [abs_mul,abs_mul,abs_of_pos hR]
      have := Real.abs_sin_le_one θ
      calc _ ≤ (Λ*a)*(R*1) := by gcongr
        _ = _ := by ring
    constructor
    · have e : oddPart β R θ-(0,((0:ℝ),β)) = (β*(R*Real.sin θ),(0,0)) := by ext <;> simp [oddPart]
      rw [e]
      exact norm_prod_le_iff.mpr ⟨s,by simpa using (by positivity : 0 ≤ Λ*a*R)⟩
    · refine norm_prod_le_iff.mpr ⟨s.trans ?_,norm_prod_le_iff.mpr ⟨by
        change |(0:ℝ)| ≤ _
        rw [abs_zero]
        positivity,hβ⟩⟩
      have : 0 < Λ*a := by positivity
      nlinarith
  have wb (θ) (hθ : θ ∈ halfAngles) : ‖evenPart a R θ‖ ≤ 7*Λ*(a/R) ∧ ‖v θ‖ ≤ 7*Λ*(a/R) := by
    obtain ⟨e₁,e₂⟩ := evenPart_bounds ha hR (by linarith) hΛ hl hθ
    have e₃ : ‖((0:ℝ),(a/R) • cutNormal θ)‖ ≤ a/R := norm_prod_le_iff.mpr ⟨by simpa using aR.le,e₂⟩
    have e₄ := norm_add_le (evenPart a R θ-(0,(a/R) • cutNormal θ)) (0,(a/R) • cutNormal θ)
    rw [sub_add_cancel] at e₄
    have t : Λ*a ≤ Λ*(a/R) := mul_le_mul_of_nonneg_left aaR Λ0.le
    have t' : a/R ≤ Λ*(a/R) := le_mul_of_one_le_left aR.le hΛ
    have e₅ : ‖evenPart a R θ‖ ≤ 5*Λ*(a/R) := by nlinarith
    have e₆ := norm_add_le (v θ-(evenPart a R θ+oddPart β R θ)) (evenPart a R θ+oddPart β R θ)
    rw [sub_add_cancel] at e₆
    have e₇ := norm_add_le (evenPart a R θ) (oddPart β R θ)
    have e₈ := hv θ hθ
    have e₉ := (odd θ).2
    have t'' : Λ*a*R ≤ Λ*a := by nlinarith [mul_pos Λ0 ha]
    exact ⟨by nlinarith,by nlinarith⟩
  have small {u : ℝ × (ℝ × ℝ)} (hu : ‖u‖ ≤ 1/4) (θ : ℝ) : cutJet R ax u θ ∈ smallJets :=
    cutJet_mem hR.le (by linarith) (by linarith) hh hax hu θ
  have cJ {ax : ExteriorAmbient} {u : ℝ → ℝ × (ℝ × ℝ)} (cu : ContinuousOn u halfAngles) :
      ContinuousOn (fun θ => cutJet R ax (u θ) θ) halfAngles := by
    have cn : Continuous cutNormal := by unfold cutNormal; fun_prop
    exact cn.continuousOn.prodMk (continuousOn_const.prodMk ((cn.const_smul R).continuousOn.prodMk
      ((continuous_fst.comp_continuousOn cu).prodMk (continuous_snd.comp_continuousOn cu))))
  have key := odd_cap smallJets_convex jb jetMirror halfDensity_odd
    (x := fun θ => cutJet R ax (b θ) θ) (xs := fun θ => cutJet R (vec3 h 0 1) (bs θ) θ)
    (x₀ := fun θ => centreJet (cutNormal θ) h) (w := fun θ => heightDir (v θ))
    (we := fun θ => heightDir (evenPart a R θ)) (wo := fun θ => heightDir (oddPart β R θ))
    (pn := fun θ => slopeDir ((a/R) • cutNormal θ)) (po := fun θ => slopeDir (0,β)) (q := -2*(a/R)*β)
    (W := 7*Λ*(a/R)) (V := Λ*a) (E := Λ*a*R) (δ := δ) (η := Λ*R) (P := 4*Λ*a) (Q := Λ*a*R)
    (cJ cb) (cJ cbs) (heightDir_continuous.comp_continuousOn cv)
    (heightDir_continuous.comp_continuousOn (by unfold evenPart articleBridgeHalfA; fun_prop))
    (heightDir_continuous.comp_continuousOn (by unfold oddPart; fun_prop)) (fun θ hθ => ?_) (fun θ hθ => ?_)
    (fun θ hθ => ?_) (fun θ hθ => ?_) (fun θ hθ => ?_)
  · simp only [cutJet_add,cutJet_sub] at key
    have e : R*(∫ θ in -(Real.pi/2)..Real.pi/2, (halfDensity (cutJet R ax (b θ+v θ) θ)+
        halfDensity (cutJet R ax (b θ-v θ) θ)-2*halfDensity (cutJet R ax (b θ) θ)))+2*Real.pi*a*β =
        R*((∫ θ in -(Real.pi/2)..Real.pi/2, (halfDensity (cutJet R ax (b θ+v θ) θ)+
        halfDensity (cutJet R ax (b θ-v θ) θ)-2*halfDensity (cutJet R ax (b θ) θ)))-Real.pi*(-2*(a/R)*β)) := by
      field_simp
      ring
    rw [e,abs_mul,abs_of_pos hR]
    refine (mul_le_mul_of_nonneg_left key hR.le).trans ?_
    have E₁ : R*(Real.pi*(2*M*(7*Λ*(a/R))^4+M*δ*(7*Λ*(a/R))^2+M*(Λ*a*R)*(2*(7*Λ*(a/R))+Λ*a)+
        2*M*(Λ*R*(7*Λ*(a/R))*(Λ*a)+4*Λ*a*(Λ*a)+7*Λ*(a/R)*(Λ*a*R)))) =
        Real.pi*M*(4802*Λ^4*(a^4/R^3)+49*Λ^2*(δ*a^2/R)+Λ^2*(14*(a^2*R)+a^2*R*R)+
          2*(7*Λ^3*(a^2*R)+4*Λ^2*(a^2*R)+7*Λ^2*(a^2*R))) := by
      field_simp
      ring
    rw [E₁]
    have p₂ : Λ^2 ≤ Λ^4 := pow_le_pow_right₀ hΛ (by norm_num)
    have p₃ : Λ^3 ≤ Λ^4 := pow_le_pow_right₀ hΛ (by norm_num)
    have q₁ : 0 ≤ a^2*R := by positivity
    have q₂ : 0 ≤ a^4/R^3 := by positivity
    have q₃ : 0 ≤ δ*a^2/R := by positivity
    have q₄ : a^2*R*R ≤ a^2*R := mul_le_of_le_one_right q₁ (by linarith)
    have L4 : 0 < Λ^4 := by positivity
    rw [show 20000*Real.pi*M*Λ^4*(a^2*R+a^4/R^3+δ*a^2/R) = Real.pi*M*(20000*Λ^4*(a^2*R+a^4/R^3+δ*a^2/R)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have r₁ := mul_le_mul_of_nonneg_right p₂ q₁
    have r₂ := mul_le_mul_of_nonneg_right p₃ q₁
    have r₃ := mul_le_mul_of_nonneg_right p₂ q₃
    have r₄ : Λ^2*(a^2*R*R) ≤ Λ^4*(a^2*R) := by gcongr
    have z₁ := mul_nonneg L4.le q₁
    have z₂ := mul_nonneg L4.le q₂
    have z₃ := mul_nonneg L4.le q₃
    linarith
  · obtain ⟨b₁,b₂,_,_⟩ := hb θ hθ
    obtain ⟨_,w₂⟩ := wb θ hθ
    simp only [cutJet_add,cutJet_sub]
    have n₁ := norm_add_le (b θ) (v θ)
    have n₂ := norm_sub_le (b θ) (v θ)
    exact ⟨small (by linarith) θ,small (by linarith) θ,small (by linarith) θ,
      cutJet_mem hR.le (by linarith) (show (0:ℝ) ≤ 1 by norm_num) hh (by simp) (by linarith) θ,centre_small hh θ⟩
  · obtain ⟨_,_,_,b₄⟩ := hb θ hθ
    refine ⟨cutJet_mirror b₄,?_,?_⟩
    · rw [mirror_heightDir]
      congr 1
      simp [evenPart,heightMirror,articleBridgeHalfA]
      ring
    · rw [mirror_heightDir,heightDir_neg]
      congr 1
      simp [oddPart,heightMirror]
  · rw [hess_centre (centre_small hh θ)]
    simp only [cutNormal,Prod.smul_mk,smul_eq_mul]
    linear_combination (-2*(a/R)*β)*Real.sin_sq_add_cos_sq θ
  · obtain ⟨w₁,w₂⟩ := wb θ hθ
    have e₂ := (evenPart_bounds ha hR (by linarith) hΛ hl hθ).2
    simp only [heightDir_norm]
    refine ⟨w₂,w₁,?_,(odd θ).2⟩
    have e : ‖slopeDir ((a/R) • cutNormal θ)‖ = ‖(a/R) • cutNormal θ‖ := by
      change ‖heightDir (0,(a/R) • cutNormal θ)‖ = _
      rw [heightDir_norm,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hΛ aR.le]
  · obtain ⟨b₁,b₂,b₃,_⟩ := hb θ hθ
    have sl (p : ℝ × ℝ) : slopeDir p = heightDir (0,p) := rfl
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [heightDir_add,heightDir_sub,heightDir_norm]
      exact hv θ hθ
    · have e : cutJet R ax (b θ) θ-cutJet R (vec3 h 0 1) (bs θ) θ =
          (0,ax-vec3 h 0 1,0,(b θ-bs θ).1,(b θ-bs θ).2) := by
        simp only [cutJet,Prod.mk_sub_mk,sub_self]
        rfl
      rw [e]
      exact norm_prod_le_iff.mpr ⟨by simpa using hδ,norm_prod_le_iff.mpr ⟨hax,norm_prod_le_iff.mpr ⟨by simpa using hδ,
        norm_prod_le_iff.mpr ⟨(norm_fst_le _).trans b₃,(norm_snd_le _).trans b₃⟩⟩⟩⟩
    · exact cutJet_centre (δ := 0) hR.le (le_mul_of_one_le_left hR.le hΛ) (by positivity) (by simp) b₂ θ
    · rw [sl,heightDir_sub,heightDir_norm]
      exact (evenPart_bounds ha hR (by linarith) hΛ hl hθ).1
    · rw [sl,heightDir_sub,heightDir_norm]
      exact (odd θ).1

/-- **The flux of a symmetric base vanishes.** -/
theorem half_base_symm {R h : ℝ} {b : ℝ → ℝ × (ℝ × ℝ)} (hb : ∀ θ ∈ halfAngles, b (-θ) = heightMirror (b θ)) :
    ∫ θ in -(Real.pi/2)..Real.pi/2, halfDensity (cutJet R (vec3 h 0 1) (b θ) θ) = 0 := by
  have h₁ : ∫ θ in -(Real.pi/2)..Real.pi/2, halfDensity (cutJet R (vec3 h 0 1) (b (-θ)) (-θ)) =
      ∫ θ in -(Real.pi/2)..Real.pi/2, halfDensity (cutJet R (vec3 h 0 1) (b θ) θ) := by
    rw [integral_comp_neg (fun θ => halfDensity (cutJet R (vec3 h 0 1) (b θ) θ)),neg_neg]
  have h₂ : ∫ θ in -(Real.pi/2)..Real.pi/2, halfDensity (cutJet R (vec3 h 0 1) (b (-θ)) (-θ)) =
      ∫ θ in -(Real.pi/2)..Real.pi/2, -halfDensity (cutJet R (vec3 h 0 1) (b θ) θ) := by
    refine integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by linarith [symm_cube])] at hθ
    change halfDensity (cutJet R (vec3 h 0 1) (b (-θ)) (-θ)) = _
    rw [cutJet_mirror (hb θ hθ),halfDensity_odd]
  rw [h₂,intervalIntegral.integral_neg] at h₁
  linarith

/-- **Perturbation of a trace at a half centre.** -/
theorem half_perturb : ∃ C : ℝ, 0 < C ∧ ∀ {R ρ δ h ε : ℝ} {ax : ExteriorAmbient} {u e : ℝ → ℝ × (ℝ × ℝ)},
    0 < R → R ≤ ρ → δ ≤ ρ → ρ ≤ 1/8 → 0 ≤ ε → ε/R ≤ 1/8 → |h| ≤ 4 → ‖ax-vec3 h 0 1‖ ≤ δ →
    ContinuousOn u halfAngles → ContinuousOn (fun θ => u θ+e θ) halfAngles →
    (∀ θ ∈ halfAngles, ‖u θ‖ ≤ ρ ∧ |(e θ).1| ≤ ε ∧ ‖(e θ).2‖ ≤ ε/R) →
    |R*(∫ θ in -(Real.pi/2)..Real.pi/2, halfDensity (cutJet R ax (u θ+e θ) θ))-
      R*(∫ θ in -(Real.pi/2)..Real.pi/2, halfDensity (cutJet R ax (u θ) θ))| ≤ C*(ρ*ε+ε^2/R) := by
  obtain ⟨M,hM,jb⟩ := halfDensity_bound
  refine ⟨2*Real.pi*M,by positivity,?_⟩
  intro R ρ δ h ε ax u e hR hRρ hδ hρ hε hεR hh hax cu cue hu
  have R1 : R ≤ 1 := by linarith
  have εR : ε ≤ ε/R := by rw [le_div_iff₀ hR]; nlinarith
  have hI : uIcc (-(Real.pi/2)) (Real.pi/2) = halfAngles := uIcc_of_le (by linarith [symm_cube])
  have en (θ) (hθ : θ ∈ halfAngles) : ‖e θ‖ ≤ ε/R :=
    norm_prod_le_iff.mpr ⟨(hu θ hθ).2.1.trans εR,(hu θ hθ).2.2⟩
  have m₁ (θ) (hθ : θ ∈ halfAngles) : cutJet R ax (u θ) θ ∈ smallJets :=
    cutJet_mem hR.le (by linarith) (by linarith) hh hax (by linarith [(hu θ hθ).1]) θ
  have m₂ (θ) (hθ : θ ∈ halfAngles) : cutJet R ax (u θ+e θ) θ ∈ smallJets :=
    cutJet_mem hR.le (by linarith) (by linarith) hh hax ((norm_add_le _ _).trans (by linarith [(hu θ hθ).1,en θ hθ])) θ
  have cJ {u : ℝ → ℝ × (ℝ × ℝ)} (cu : ContinuousOn u halfAngles) :
      ContinuousOn (fun θ => cutJet R ax (u θ) θ) halfAngles := by
    have cn : Continuous cutNormal := by unfold cutNormal; fun_prop
    exact cn.continuousOn.prodMk (continuousOn_const.prodMk ((cn.const_smul R).continuousOn.prodMk
      ((continuous_fst.comp_continuousOn cu).prodMk (continuous_snd.comp_continuousOn cu))))
  have cG : ContinuousOn halfDensity smallJets := fun y hy => (jb.smooth y hy).continuousAt.continuousWithinAt
  have i₁ : IntervalIntegrable (fun θ => halfDensity (cutJet R ax (u θ) θ)) volume (-(Real.pi/2)) (Real.pi/2) :=
    ContinuousOn.intervalIntegrable (by rw [hI]; exact cG.comp (cJ cu) m₁)
  have i₂ : IntervalIntegrable (fun θ => halfDensity (cutJet R ax (u θ+e θ) θ)) volume (-(Real.pi/2)) (Real.pi/2) :=
    ContinuousOn.intervalIntegrable (by rw [hI]; exact cG.comp (cJ cue) m₂)
  have point (θ) (hθ : θ ∈ halfAngles) :
      |halfDensity (cutJet R ax (u θ+e θ) θ)-halfDensity (cutJet R ax (u θ) θ)| ≤ M*(ε+(ρ+ε/R)*(ε/R)) := by
    have k := jb.first_order smallJets_convex (m₁ θ hθ) (centre_small hh θ) (u := heightDir (e θ))
      (by rw [cutJet_add]; exact m₂ θ hθ)
    rw [cutJet_add,heightDir_norm] at k
    have d : heightDir (e θ) = heightDir ((e θ).1,0)+slopeDir (e θ).2 := by simp [heightDir,slopeDir]
    have z : |fderiv ℝ halfDensity (centreJet (cutNormal θ) h) (heightDir (e θ))| ≤ M*ε := by
      rw [d,map_add,fderiv_centre (centre_small hh θ),add_zero]
      refine (ContinuousLinearMap.le_opNorm (fderiv ℝ halfDensity (centreJet (cutNormal θ) h)) _).trans ?_
      refine mul_le_mul (jb.first _ (centre_small hh θ)) ?_ (norm_nonneg _) hM.le
      rw [heightDir_norm]
      exact norm_prod_le_iff.mpr ⟨(hu θ hθ).2.1,by simpa using hε⟩
    have c := cutJet_centre hR.le hRρ hδ hax (hu θ hθ).1 θ
    have k₂ : M*(‖cutJet R ax (u θ) θ-centreJet (cutNormal θ) h‖+‖e θ‖)*‖e θ‖ ≤ M*(ρ+ε/R)*(ε/R) := by
      have := en θ hθ
      have ρ0 : 0 < ρ := by linarith
      have q0 : 0 ≤ ε/R := by positivity
      gcongr
    rw [abs_le] at *
    constructor <;> nlinarith
  rw [← mul_sub,← intervalIntegral.integral_sub i₂ i₁,abs_mul,abs_of_pos hR]
  have := norm_integral_le_of_norm_le_const (a := -(Real.pi/2)) (b := Real.pi/2)
    (f := fun θ => halfDensity (cutJet R ax (u θ+e θ) θ)-halfDensity (cutJet R ax (u θ) θ))
    (C := M*(ε+(ρ+ε/R)*(ε/R))) fun θ h => by
      rw [uIoc_of_le (by linarith [symm_cube])] at h
      exact point θ ⟨h.1.le,h.2⟩
  rw [Real.norm_eq_abs,show Real.pi/2-(-(Real.pi/2)) = Real.pi by ring,abs_of_pos Real.pi_pos] at this
  refine (mul_le_mul_of_nonneg_left this hR.le).trans ?_
  have e₁ : R*(M*(ε+(ρ+ε/R)*(ε/R))*Real.pi) = Real.pi*M*(R*ε+ρ*ε+ε^2/R) := by
    field_simp
    ring
  rw [e₁]
  have s₁ : R*ε ≤ ρ*ε := mul_le_mul_of_nonneg_right hRρ hε
  have s₂ : 0 ≤ ε^2/R := by positivity
  rw [show 2*Real.pi*M*(ρ*ε+ε^2/R) = Real.pi*M*(2*(ρ*ε+ε^2/R)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end SteklovLean.Realization.Flux
