module

public import SteklovLean.Realization.Flux.TailTrace

@[expose] public section

/-!
# The actual force at one bridge

`fullActualForce`, `halfActualForce`: the forces `-λ/(4πa²) F_K` and `-c/(2πa²) F_K` of the corrected surface, cut at the horizontal
radius `R`, as defined before prop:forcemap. `full_actual`, `half_actual`: they differ from the prescribed force of the bridge by the
errors of lem:flux divided by `a²`. `force_table`: these errors are `O(Λ^m √τ)`, the table in the proof of prop:forcemap.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- The two components of the actual force at a full centre; `g₁`, `g₂` are the two cuts. -/
def fullActualForce (lam : ℝ) (β : Phase × ℝ → Phase) (ν : E3 → E3) (w : E3 → ℝ) (T : FullBridge) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3)
    (g₁ g₂ : ℝ → ℝ) (i : Fin 2) : ℝ :=
  -lam/(4*Real.pi*T.a^2)*
    (curveFlux (tangentTranslation L (EuclideanSpace.single i 1)) (graphOver β ν w ∘ fun y => p+L (flatGraph (T.f 1) y)) univ g₁ Real.pi+
      curveFlux (tangentTranslation L (EuclideanSpace.single i 1)) (graphOver β ν w ∘ fun y => p+L (flatGraph (T.f (-1)) y)) univ g₂
        Real.pi)

/-- The actual force at a half centre; `g₁`, `g₂` are the two cuts. -/
def halfActualForce (c₀ : ℝ) (β : Phase × ℝ → Phase) (ν : E3 → E3) (w : E3 → ℝ) (T : StackHalfBridge) (ρ : ℝ) (L : E3 ≃ₗᵢ[ℝ] E3)
    (g₁ g₂ : ℝ → ℝ) : ℝ :=
  -c₀/(2*Real.pi*T.a^2)*
    (curveFlux (rotationField c₀) (graphOver β ν w ∘ fun y => 0+L (collarGraph T ρ 1 y)) halfPlane g₁ (Real.pi/2)+
      curveFlux (rotationField c₀) (graphOver β ν w ∘ fun y => 0+L (collarGraph T ρ (-1) y)) halfPlane g₂ (Real.pi/2))

/-- The two cuts of horizontal radius `R` exist, and the actual force on them is `E`-close to `F`. -/
def fullActualNear (lam : ℝ) (β : Phase × ℝ → Phase) (ν : E3 → E3) (w : E3 → ℝ) (T : FullBridge) (p : E3) (L : E3 ≃ₗᵢ[ℝ] E3)
    (ρ R : ℝ) (F : Fin 2 → ℝ) (E : ℝ) : Prop :=
  (∀ d, d = 1 ∨ d = -1 → ∃ g, levelCurve univ (fullTailRadius β ν w T p L d) ρ (4*ρ) R g) ∧
  ∀ r₁, r₁ ≤ ρ → ∀ g₁ g₂, levelCurve univ (fullTailRadius β ν w T p L 1) r₁ (4*ρ) R g₁ →
    levelCurve univ (fullTailRadius β ν w T p L (-1)) r₁ (4*ρ) R g₂ → ∀ i, |fullActualForce lam β ν w T p L g₁ g₂ i-F i| ≤ E

/-- The two cuts of horizontal radius `R` exist, and the actual force on them is `E`-close to `F`. -/
def halfActualNear (c₀ : ℝ) (β : Phase × ℝ → Phase) (ν : E3 → E3) (w : E3 → ℝ) (T : StackHalfBridge) (L : E3 ≃ₗᵢ[ℝ] E3)
    (ρ R F E : ℝ) : Prop :=
  (∀ d, d = 1 ∨ d = -1 → ∃ g, levelCurve halfAngles (halfTailRadius β ν w T ρ L d) ρ (4*ρ) R g) ∧
  ∀ r₁, r₁ ≤ ρ → ∀ g₁ g₂, levelCurve halfAngles (halfTailRadius β ν w T ρ L 1) r₁ (4*ρ) R g₁ →
    levelCurve halfAngles (halfTailRadius β ν w T ρ L (-1)) r₁ (4*ρ) R g₂ → |halfActualForce c₀ β ν w T ρ L g₁ g₂-F| ≤ E

/-- Division of the flux by its leading coefficient. -/
theorem divide_flux {lam a k X F e : ℝ} (hl : 0 < lam) (ha : 0 < a) (hk : 0 < k) (h : |X+k*a*(a/lam*F)| ≤ e) :
    |-lam/(k*a^2)*X-F| ≤ lam/(k*a^2)*e := by
  have q : -lam/(k*a^2)*X-F = -(lam/(k*a^2)*(X+k*a*(a/lam*F))) := by field_simp; ring
  rw [q,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < lam/(k*a^2))]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **The actual force at a full centre.** -/
theorem full_actual {C : ℝ} (hC : 1 ≤ C) : ∃ c E : ℝ, 0 < c ∧ 0 < E ∧
    ∀ {T : FullBridge} {ρ : ℝ}, 0 < T.a → 0 < ρ → 4*ρ ≤ 1 →
    ∀ {M : Set E3} {ν : E3 → E3} {r w : E3 → ℝ} {μ η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, unitNormalOn M ν →
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η → 0 ≤ μ → μ ≤ c*ρ →
    ∀ {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3},
      sideCharted M r (fun d y => p+L (flatGraph (T.f d) y)) univ (univ ∩ ring ρ (4*ρ)) C → ∀ {R : ℝ}, 2*ρ < R → R < 3*ρ →
      ∀ {lam Fr Fa e cs : ℝ}, 0 < lam → T.b = T.a/lam*Fr → T.c = T.a/lam*Fa →
      (∀ k : E2, ‖k‖ ≤ 1 → |fullCapFlux (tangentTranslation L k) p L T R+4*Real.pi*T.a*(T.b*k.ofLp 0+T.c*k.ofLp 1)| ≤ e ∧
        fullStable (tangentTranslation L k) p L T R cs) →
      fullActualNear lam β ν w T p L ρ R ![Fr,Fa] (lam/(4*Real.pi*T.a^2)*(e+cs*(R*(E*μ)+T.a*(E*μ)/R+(E*μ)^2/R))) := by
  obtain ⟨c₁,E,hc₁,hE,tr⟩ := full_trace hC
  obtain ⟨c₂,K₀,hc₂,hK₀,cut⟩ := full_corrected hC
  refine ⟨min c₁ (min (c₂/(1+2*C)) (1/(4*K₀))),E,by positivity,hE,?_⟩
  intro T ρ a0 h₀ hr M ν r w μ η V β hν ext hV fl sm hw hη μ0 hμ p L side R hR hR' lam Fr Fa e cs hl hb hc flux
  have m₁ : μ ≤ c₁*ρ := hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h₀.le)
  have m₂ : μ*(1+2*C) ≤ c₂*ρ := by
    have := mul_le_mul_of_nonneg_right (hμ.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) h₀.le))
      (show 0 ≤ 1+2*C by linarith)
    calc μ*(1+2*C) ≤ c₂/(1+2*C)*ρ*(1+2*C) := this
      _ = _ := by field_simp
  have m₃ : 4*(K₀*μ) ≤ ρ := by
    have := mul_le_mul_of_nonneg_left (hμ.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) h₀.le))
      (show 0 ≤ 4*K₀ by positivity)
    calc 4*(K₀*μ) = 4*K₀*μ := by ring
      _ ≤ 4*K₀*(1/(4*K₀)*ρ) := this
      _ = ρ := by field_simp
  refine ⟨fun d hd => (cut h₀ (by linarith) hr hν ext hV fl sm hw hη m₂ side hd).1 R (by linarith) (by linarith),
    fun r₁ hr₁ g₁ g₂ l₁ l₂ i => ?_⟩
  obtain ⟨f₁,n₁,e₁⟩ := tr h₀ hr hν ext hV fl sm hw hη μ0 m₁ side hr₁ hR hR' 1 (.inl rfl)
  obtain ⟨f₂,n₂,e₂⟩ := tr h₀ hr hν ext hV fl sm hw hη μ0 m₁ side hr₁ hR hR' (-1) (.inr rfl)
  obtain ⟨b₁,b₂⟩ := flux (EuclideanSpace.single i 1) (by simp)
  let g : ℝ → Plane → ℝ := fun d => if d = 1 then f₁ else f₂
  have q₁ : g 1 = f₁ := if_pos rfl
  have q₂ : g (-1) = f₂ := if_neg (by norm_num)
  have st := b₂ g (E*μ) (by positivity) fun d hd => by
    rcases hd with rfl | rfl
    · rw [q₁]; exact n₁
    · rw [q₂]; exact n₂
  rw [q₁,q₂,← e₁ (tangentTranslation_killing L _) l₁,← e₂ (tangentTranslation_killing L _) l₂] at st
  have ek : T.b*(EuclideanSpace.single i (1:ℝ) : E2).ofLp 0+T.c*(EuclideanSpace.single i (1:ℝ) : E2).ofLp 1 = T.a/lam*(![Fr,Fa] i) := by
    rw [hb,hc]
    fin_cases i <;> simp
  rw [ek] at b₁
  refine divide_flux hl a0 (by positivity) ?_
  have t := (abs_add_le _ _).trans (add_le_add st b₁)
  rw [show ∀ x y z : ℝ, x-y+(y+z) = x+z by intros; ring] at t
  exact t.trans (add_comm _ _).le

/-- **The actual force at a half centre.** -/
theorem half_actual {C : ℝ} (hC : 1 ≤ C) : ∃ c E : ℝ, 0 < c ∧ 0 < E ∧
    ∀ {T : StackHalfBridge} {ρ : ℝ}, T.valid ρ → ρ ≤ 1/400 → T.a*(Real.cosh 1+1) ≤ ρ → 0 < ρ →
    ∀ {M : Set E3} {ν : E3 → E3} {r w : E3 → ℝ} {μ η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, unitNormalOn M ν →
      (∀ X ∈ M, 1 ≤ ‖X‖) → normalPhases M V → auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
      heightOn M r μ w → μ < η → 0 ≤ μ → μ ≤ c*ρ → freeBoundary M → (∀ X ∈ M, ‖X‖ = 1 → sphereCurve M X) →
    ∀ {L : E3 ≃ₗᵢ[ℝ] E3},
      sideCharted M r (fun d y => 0+L (collarGraph T ρ d y)) halfPlane (halfPlane ∩ ring ρ (4*ρ)) C →
      (∀ d, d = 1 ∨ d = -1 → ∀ x ∈ halfPlane ∩ ring ρ (4*ρ), x.1 = 0 → ‖0+L (collarGraph T ρ d x)‖ = 1) →
      ∀ {R : ℝ}, 2*ρ < R → R < 3*ρ → ∀ {c₀ F e cs : ℝ}, 0 < c₀ → T.c = T.a*F/c₀ →
      |halfCapFlux (rotationField c₀) L T ρ R+2*Real.pi*T.a*T.c| ≤ e → halfStable (rotationField c₀) L T ρ R cs →
      halfActualNear c₀ β ν w T L ρ R F (c₀/(2*Real.pi*T.a^2)*(e+cs*(R*(E*μ)+T.a*(E*μ)/R+(E*μ)^2/R))) := by
  obtain ⟨c₁,E,hc₁,hE,tr⟩ := half_trace hC
  obtain ⟨c₂,K₀,hc₂,hK₀,cut⟩ := half_corrected hC
  refine ⟨min (min c₁ (1/(8*E))) (min (c₂/(1+2*C)) (1/(4*K₀))),E,by positivity,hE,?_⟩
  intro T ρ hv hρ1 ha₀ h₀ M ν r w μ η V β hν ext hV fl sm hw hη μ0 hμ free curve L side sph R hR hR' c₀ F e cs hl hc b₁ b₂
  have a0 : 0 < T.a := hv.2.1.1
  have m₁ : μ ≤ c₁*ρ := hμ.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) h₀.le)
  have m₂ : μ*(1+2*C) ≤ c₂*ρ := by
    have := mul_le_mul_of_nonneg_right (hμ.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) h₀.le))
      (show 0 ≤ 1+2*C by linarith)
    calc μ*(1+2*C) ≤ c₂/(1+2*C)*ρ*(1+2*C) := this
      _ = _ := by field_simp
  have m₃ : 4*(K₀*μ) ≤ ρ := by
    have := mul_le_mul_of_nonneg_left (hμ.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) h₀.le))
      (show 0 ≤ 4*K₀ by positivity)
    calc 4*(K₀*μ) = 4*K₀*μ := by ring
      _ ≤ 4*K₀*(1/(4*K₀)*ρ) := this
      _ = ρ := by field_simp
  have m₄ : 8*(E*μ) ≤ ρ := by
    have := mul_le_mul_of_nonneg_left (hμ.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) h₀.le))
      (show 0 ≤ 8*E by positivity)
    calc 8*(E*μ) = 8*E*μ := by ring
      _ ≤ 8*E*(1/(8*E)*ρ) := this
      _ = ρ := by field_simp
  refine ⟨fun d hd => (cut hv hρ1 h₀ (by linarith) le_rfl ha₀ hν ext hV fl sm hw hη m₂ free curve side sph hd).1 R (by linarith)
    (by linarith),fun r₁ hr₁ g₁ g₂ l₁ l₂ => ?_⟩
  obtain ⟨f₁,n₁,e₁⟩ := tr hv hρ1 ha₀ h₀ hν ext hV fl sm hw hη μ0 m₁ free curve side sph hr₁ hR hR' 1 (.inl rfl)
  obtain ⟨f₂,n₂,e₂⟩ := tr hv hρ1 ha₀ h₀ hν ext hV fl sm hw hη μ0 m₁ free curve side sph hr₁ hR hR' (-1) (.inr rfl)
  let g : ℝ → Plane → ℝ := fun d => if d = 1 then f₁ else f₂
  have q₁ : g 1 = f₁ := if_pos rfl
  have q₂ : g (-1) = f₂ := if_neg (by norm_num)
  have st := b₂ g (E*μ) (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith) fun d hd => by
    rcases hd with rfl | rfl
    · rw [q₁]; exact n₁
    · rw [q₂]; exact n₂
  rw [q₁,q₂,← e₁ (rotationField_killing _) l₁,← e₂ (rotationField_killing _) l₂] at st
  rw [show T.c = T.a/c₀*F by rw [hc]; ring] at b₁
  refine divide_flux hl a0 (by positivity) ?_
  have t := (abs_add_le _ _).trans (add_le_add st b₁)
  rw [show ∀ x y z : ℝ, x-y+(y+z) = x+z by intros; ring] at t
  exact t.trans (add_comm _ _).le

/-- **The table of the errors divided by `a²`.** The constant is chosen before `τ`. -/
theorem force_table {m C G : ℝ} (hm : 0 < m) (hC : 0 < C) (hG : 0 < G) (k N : ℕ) : ∃ C' : ℝ, 0 < C' ∧
    ∀ {Λ τ a R P e cs ε : ℝ}, 1 ≤ Λ → 0 < τ → τ ≤ 1 → 0 < a → τ ≤ m*a → a ≤ m*τ → 2*Real.sqrt τ < R → R ≤ 5/2*Real.sqrt τ →
      0 ≤ P → P ≤ m*Λ^k/a^2 → e ≤ C*Λ^12*(a^2*R+a^4/R^3+τ*a^2/R+τ^2*R^2) → 0 ≤ cs → cs ≤ C*Λ^12 → 0 ≤ ε → ε ≤ G*Λ^N*τ^2 →
      P*(e+cs*(R*ε+a*ε/R+ε^2/R)) ≤ C'*(Λ^(k+12+2*N)*Real.sqrt τ) := by
  let Q := 5/2*m^2+m^4+m^2+25/4+(5/2*G+m*G+G^2)
  have hQ : 0 < Q := by positivity
  refine ⟨m^3*C*Q,by positivity,?_⟩
  intro Λ τ a R P e cs ε hΛ ht ht1 ha a₁ a₂ R₁ R₂ hP hP' he hcs hcs' hε hε'
  set s := Real.sqrt τ
  have s0 : 0 < s := Real.sqrt_pos.mpr ht
  have es : τ = s^2 := (Real.sq_sqrt ht.le).symm
  have s1 : s ≤ 1 := Real.sqrt_le_one.mpr ht1
  have R0 : 0 < R := by linarith
  have a₂' : a ≤ m*s^2 := by rw [← es]; exact a₂
  let U := Λ^N
  have U1 : 1 ≤ U := one_le_pow₀ hΛ
  have ε₁ : ε ≤ G*U*s^4 := by
    calc ε ≤ G*Λ^N*τ^2 := hε'
      _ = _ := by rw [es]; ring
  have Rs : s ≤ R := by linarith
  have UU : U ≤ U^2 := by nlinarith
  have s5 : 0 < s^5 := by positivity
  have t₁ : a^2*R ≤ 5/2*m^2*s^5 := by
    calc a^2*R ≤ (m*s^2)^2*(5/2*s) := by gcongr
      _ = _ := by ring
  have t₂ : a^4/R^3 ≤ m^4*s^5 := by
    rw [div_le_iff₀ (by positivity)]
    calc a^4 ≤ (m*s^2)^4 := by gcongr
      _ = m^4*s^5*s^3 := by ring
      _ ≤ m^4*s^5*R^3 := by gcongr
  have t₃ : τ*a^2/R ≤ m^2*s^5 := by
    rw [div_le_iff₀ R0]
    calc τ*a^2 ≤ s^2*(m*s^2)^2 := by rw [es]; gcongr
      _ = m^2*s^5*s := by ring
      _ ≤ m^2*s^5*R := by gcongr
  have t₄ : τ^2*R^2 ≤ 25/4*s^5 := by
    calc τ^2*R^2 ≤ (s^2)^2*(5/2*s)^2 := by rw [es]; gcongr
      _ = 25/4*s^5*s := by ring
      _ ≤ 25/4*s^5*1 := by gcongr
      _ = _ := by ring
  have t₅ : R*ε ≤ 5/2*G*U^2*s^5 := by
    calc R*ε ≤ 5/2*s*(G*U*s^4) := by gcongr
      _ = 5/2*G*U*s^5 := by ring
      _ ≤ _ := by gcongr
  have t₆ : a*ε/R ≤ m*G*U^2*s^5 := by
    rw [div_le_iff₀ R0]
    calc a*ε ≤ m*s^2*(G*U*s^4) := by gcongr
      _ = m*G*U*s^5*s := by ring
      _ ≤ m*G*U^2*s^5*R := by gcongr
  have t₇ : ε^2/R ≤ G^2*U^2*s^5 := by
    rw [div_le_iff₀ R0]
    calc ε^2 ≤ (G*U*s^4)^2 := by gcongr
      _ = G^2*U^2*s^5*s*s^2 := by ring
      _ ≤ G^2*U^2*s^5*R*1 := by gcongr; exact pow_le_one₀ s0.le s1
      _ = _ := by ring
  have sum : e+cs*(R*ε+a*ε/R+ε^2/R) ≤ C*Λ^12*(Q*U^2*s^5) := by
    have x : a^2*R+a^4/R^3+τ*a^2/R+τ^2*R^2 ≤ (5/2*m^2+m^4+m^2+25/4)*U^2*s^5 := by
      calc _ ≤ (5/2*m^2+m^4+m^2+25/4)*1*s^5 := by linarith
        _ ≤ _ := by gcongr; exact one_le_pow₀ U1
    have y : R*ε+a*ε/R+ε^2/R ≤ (5/2*G+m*G+G^2)*U^2*s^5 := by linarith
    calc _ ≤ C*Λ^12*((5/2*m^2+m^4+m^2+25/4)*U^2*s^5)+C*Λ^12*((5/2*G+m*G+G^2)*U^2*s^5) :=
          add_le_add (he.trans (mul_le_mul_of_nonneg_left x (by positivity))) (mul_le_mul hcs' y (by positivity) (by positivity))
      _ = _ := by unfold Q; ring
  have inv : m*Λ^k/a^2 ≤ m^3*Λ^k/s^4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : s^4 ≤ (m*a)^2 := by
      calc s^4 = τ^2 := by rw [es]; ring
        _ ≤ _ := by gcongr
    calc m*Λ^k*s^4 ≤ m*Λ^k*(m*a)^2 := by gcongr
      _ = _ := by ring
  calc _ ≤ P*(C*Λ^12*(Q*U^2*s^5)) := mul_le_mul_of_nonneg_left sum hP
    _ ≤ m^3*Λ^k/s^4*(C*Λ^12*(Q*U^2*s^5)) := mul_le_mul_of_nonneg_right (hP'.trans inv) (by positivity)
    _ = m^3*C*Q*(Λ^k*Λ^12*U^2*s) := by field_simp
    _ = _ := by simp only [U]; rw [pow_add,pow_add,pow_mul']

end SteklovLean.Realization.Flux
