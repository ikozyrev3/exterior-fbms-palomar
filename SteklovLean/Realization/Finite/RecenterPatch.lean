module

public import SteklovLean.Realization.Finite.RecenterFamily

@[expose] public section

/-!
# Recentered graphs on one patch

The scaled expansion of the recentered graph of `B+m+v` on a patch.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.Recenter
open AuxGraph ScaledHolder AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Coordinates of the recentered graph of `f` over the old horizontal point `x`. -/
def moved (half : Bool) (q : Shift) (f : Plane → ℝ) (x : Plane) : Plane × ℝ :=
  sphereChartGraphCoordinates (recenter half q (emb x (f x)))

/-- The displacement of the centre and its slope. -/
def shiftOf (m : Plane → ℝ) : Shift := (m 0,grad m 0)

theorem norm_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set Plane} {k : ℕ}
    {a r c : ℝ} {f h : Plane → F} (e : EqOn f h S) (n : scaledHolderNorm S k a r f ≤ c) :
    scaledHolderNorm S k a r h ≤ c :=
  (congrArg ENNReal.toReal (eScaledHolderNorm_congr S k a r e)).symm.trans_le n

/-- The first-order horizontal motion has the size of the base height. -/
theorem drift_norm (half : Bool) (k : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {ρ H : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {q : Shift} (hq : ‖q‖ ≤ 1) {x₀ : Plane} (hx : ‖x₀‖ ≤ 8*ρ) {b : Plane → ℝ}
    (hb : MemScaledHolder (ball 0 ρ) (k+1) a ρ b) (hbn : scaledHolderNorm (ball 0 ρ) (k+1) a ρ b ≤ H) :
    MemScaledHolder (ball 0 ρ) (k+1) a ρ (fun s => b s • drift half q (x₀+s)) ∧
      scaledHolderNorm (ball 0 ρ) (k+1) a ρ (fun s => b s • drift half q (x₀+s)) ≤
        11*productConstant (k+1)*H := by
  have hS : IsOpen (ball (0:Plane) ρ) := isOpen_ball
  have H0 : 0 ≤ H := ENNReal.toReal_nonneg.trans hbn
  let c : ℝ := if half then q.1/2 else 0
  have hc : |c| ≤ 1 := by
    have := (norm_fst_le q).trans hq
    rw [Real.norm_eq_abs] at this
    unfold c
    split
    · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
    · simp
  have e : (fun s => drift half q (x₀+s)) = fun s => (q.2-c • x₀)+(-c) • s := by
    funext s
    unfold drift c
    cases half
    · simp
    · simp only [ite_true]; module
  have c₀ := scaledHolder_const_bound (ball (0:Plane) ρ) hS.uniqueDiffOn (k+1) ha ha1 hρ (q.2-c • x₀)
  have i₀ := scaledHolder_id_bound hS (k+1) ha ha1 hρ hρ.le (fun x hx => by
    simpa using (mem_ball_zero_iff.mp hx).le)
  have i₁ := i₀.1.const_smul hS.uniqueDiffOn (-c)
  have i₂ := scaledHolderNorm_smul _ hS.uniqueDiffOn i₀.1 (-c)
  have nc : ‖q.2-c • x₀‖ ≤ 9 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    nlinarith [(norm_snd_le q).trans hq,abs_nonneg c,norm_nonneg x₀]
  have g₁ : MemScaledHolder (ball 0 ρ) (k+1) a ρ (fun s => drift half q (x₀+s)) := by
    rw [e]; exact c₀.1.add i₁ hS.uniqueDiffOn
  have g₂ : scaledHolderNorm (ball 0 ρ) (k+1) a ρ (fun s => drift half q (x₀+s)) ≤ 11 := by
    rw [e]
    refine (scaledHolderNorm_add_le hS.uniqueDiffOn c₀.1 i₁).trans ?_
    have h₁ : scaledHolderNorm (ball (0:Plane) ρ) (k+1) a ρ ((-c) • (id : Plane → Plane)) ≤ 2 := by
      refine i₂.trans_le ?_
      rw [norm_neg,Real.norm_eq_abs]
      have := i₀.2
      simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false] at this
      nlinarith [abs_nonneg c,scaledHolderNorm_nonneg (ball (0:Plane) ρ) (k+1) a ρ (id : Plane → Plane)]
    linarith [c₀.2.trans nc]
  refine ⟨memScaledHolder_bilinear (convex_ball _ _) hS.uniqueDiffOn (by linarith : 0 < 2*ρ)
    ball_diam (k+1) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane) hb g₁,?_⟩
  refine (scaledHolderNorm_bilinear_le (convex_ball _ _) hS.uniqueDiffOn (k+1)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane) hb g₁ ball_diam).trans ?_
  have l : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have n₁ := scaledHolderNorm_nonneg (ball (0:Plane) ρ) (k+1) a ρ b
  have n₂ := scaledHolderNorm_nonneg (ball (0:Plane) ρ) (k+1) a ρ (fun s => drift half q (x₀+s))
  calc _ ≤ (productConstant (k+1) : ℝ)*1*H*11 := by gcongr
    _ = _ := by ring

/-- A displacement of size `ε` on a fixed ball, in `C^{k+3,α}`. -/
structure SmallOrder (k : ℕ) (α r₀ ε : ℝ) (half : Bool) (m : Plane → ℝ) : Prop where
  mem : MemScaledHolder (ball 0 r₀) (k+3) α 1 m
  norm : scaledHolderNorm (ball 0 r₀) (k+3) α 1 m ≤ ε
  edge : half = true → (grad m 0).ofLp 0 = 0


theorem SmallOrder.shift {k : ℕ} {α r₀ ε : ℝ} {half : Bool} {m : Plane → ℝ} (h : SmallOrder k α r₀ ε half m)
    (hr : 0 < r₀) : ‖shiftOf m‖ ≤ ε := by
  have h₀ := scaled_field_iteratedFDeriv_bound isOpen_ball h.mem h.norm (j := 0) (by omega) 0
    (mem_ball_self hr)
  have h₁ := scaled_field_iteratedFDeriv_bound isOpen_ball h.mem h.norm (j := 1) (by omega) 0
    (mem_ball_self hr)
  rw [norm_iteratedFDeriv_zero,pow_zero,div_one] at h₀
  rw [norm_iteratedFDeriv_one,one_pow,div_one] at h₁
  exact max_le h₀ ((gradL.norm_map (fderiv ℝ m 0)).trans_le h₁)

theorem translate_ball (x₀ : Plane) (ρ : ℝ) : (fun s : Plane => x₀+s) ⁻¹' ball x₀ ρ = ball 0 ρ := by
  ext s; simp [mem_ball,dist_eq_norm]

theorem patch_expansion_order (k : ℕ) (hk : k ≤ 3) (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (B m v : Plane → ℝ) (x₀ : Plane) (ρ ε : ℝ), BaseJets (k+5) K r₀ B →
      0 < ρ → ρ ≤ δ → 0 < ε → ε ≤ δ → SmallOrder k α r₀ ε half m → ‖x₀‖ ≤ 8*ρ →
      MemScaledHolder (ball 0 ρ) (k+3) α ρ (fun s => v (x₀+s)) →
      scaledHolderNorm (ball 0 ρ) (k+3) α ρ (fun s => v (x₀+s)) ≤ ε →
      let P := fun (f : Plane → ℝ) (s : Plane) => moved half (shiftOf m) f (x₀+s)
      (MemScaledHolder (ball 0 ρ) (k+3) α ρ (fun s => (P (fun x => B x+m x+v x) s).1-(x₀+s)) ∧
        scaledHolderNorm (ball 0 ρ) (k+3) α ρ (fun s => (P (fun x => B x+m x+v x) s).1-(x₀+s)) ≤
          C*(ε*ρ^2+ε^2)) ∧
      (MemScaledHolder (ball 0 ρ) (k+3) α ρ (fun s => (P (fun x => B x+m x) s).1-(x₀+s)) ∧
        scaledHolderNorm (ball 0 ρ) (k+3) α ρ (fun s => (P (fun x => B x+m x) s).1-(x₀+s)) ≤
          C*(ε*ρ^2+ε^2)) ∧
      (MemScaledHolder (ball 0 ρ) (k+3) α ρ
          (fun s => P (fun x => B x+m x+v x) s-P (fun x => B x+m x) s-(0,v (x₀+s))) ∧
        scaledHolderNorm (ball 0 ρ) (k+3) α ρ
          (fun s => P (fun x => B x+m x+v x) s-P (fun x => B x+m x) s-(0,v (x₀+s))) ≤ C*ε^2) ∧
      MemScaledHolder (ball 0 ρ) (k+3) α ρ (fun s => (P (fun x => B x+m x) s).2) ∧
        scaledHolderNorm (ball 0 ρ) (k+3) α ρ (fun s => (P (fun x => B x+m x) s).2) ≤ C*(ρ^2+ε) := by
  obtain ⟨δ₁,C₁,hδ₁,hC₁,hfam⟩ := family_quadratic half (k+2) (a := α) (M := 13+2430*K) ha ha1
    (by positivity)
  let D : ℝ := 11*productConstant (k+2+1)*(2430*K)
  have hD : 0 ≤ D := by unfold D; positivity
  let δ := min (min δ₁ (r₀/10)) (1/(1000*(K+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have l₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : δ ≤ r₀/10 := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : δ*(1000*(K+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have l₄ : δ ≤ 1/1000 := by nlinarith [mul_nonneg hδ.le hK]
  refine ⟨δ,D+2*C₁+2430*K,hδ,by positivity,?_⟩
  intro B m v x₀ ρ ε hB hρ hρδ hε hεδ hm hx hv hvn P
  let T := ball (0:Plane) ρ
  have hT : IsOpen T := isOpen_ball
  have uT : UniqueDiffOn ℝ T := hT.uniqueDiffOn
  have hρ1 : ρ ≤ 1 := by linarith
  obtain ⟨⟨b₁,b₂⟩,_⟩ := base_norms_order k hk ha ha1 hB hρ hρ1 hx (by linarith)
  have b₆ := scaledHolder_open_lower (convex_ball _ _) hT b₁ (by omega : k+3 ≤ k+4) ball_diam
  have bn : scaledHolderNorm T (k+3) α ρ (fun s => B (x₀+s)) ≤ 2430*K*ρ^2 := by linarith [b₆.2]
  have hn (s) (hs : s ∈ T) : ‖x₀+s‖ ≤ 9*ρ ∧ x₀+s ∈ ball (0:Plane) r₀ := by
    have h₁ := norm_add_le x₀ s
    have h₂ : ‖s‖ < ρ := by simpa [T] using hs
    exact ⟨by linarith,by rw [mem_ball_zero_iff]; linarith⟩
  -- the displacement on the patch
  have m₆ : MemScaledHolder T (k+3) α ρ (fun s => m (x₀+s)) ∧
      scaledHolderNorm T (k+3) α ρ (fun s => m (x₀+s)) ≤ ε := by
    have sub : ball x₀ ρ ⊆ ball (0:Plane) r₀ := fun x hx' => by
      have := norm_add_le x₀ (x-x₀)
      rw [mem_ball,dist_eq_norm] at hx'
      rw [add_sub_cancel] at this
      rw [mem_ball_zero_iff]; linarith
    have a₁ := hm.mem.restrict_open isOpen_ball isOpen_ball sub
    have a₂ := (scaledHolderNorm_restrict_le isOpen_ball isOpen_ball sub hm.mem).trans hm.norm
    have a₃ := scaledHolderNorm_radius_le a₁ hρ (le_refl (1:ℝ)) (by linarith : ρ ≤ 1*1)
    rw [one_pow,one_mul] at a₃
    have a₄ := a₁.change_radius hρ
    have a₅ := (memScaledHolder_translation_iff (ball x₀ ρ) m x₀ (k+3) α ρ).mpr a₄
    have a₆ := scaledHolderNorm_translation (ball x₀ ρ) m x₀ (k+3) α ρ a₄
    rw [translate_ball] at a₅ a₆
    exact ⟨a₅,a₆.trans_le (a₃.trans a₂)⟩
  let q : Shift := (ε⁻¹:ℝ) • shiftOf m
  have qe : ε • q = shiftOf m := by unfold q; rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
  have qn : ‖q‖ ≤ 1 := by
    unfold q
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hm.shift hr₀) (by positivity)).trans
      (inv_mul_cancel₀ hε.ne').le
  have q0 : half = true → q.2.ofLp 0 = 0 := fun h => by
    change ε⁻¹*(grad m 0).ofLp 0 = 0
    rw [hm.edge h,mul_zero]
  let p (u : Plane → ℝ) (s : Plane) : Data := (q,x₀+s,B (x₀+s),ε⁻¹*u s)
  have Bs (s) (hs : s ∈ T) : |B (x₀+s)| < 1/16 := by
    obtain ⟨h₁,h₂⟩ := hn s hs
    have h₃ := (hB.zeroth h₂).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) hK)
    have h₄ : K*ρ ≤ 1/1000 := by nlinarith [mul_nonneg hK hδ.le,mul_le_mul_of_nonneg_left hρδ hK]
    nlinarith
  -- one displacement `u` with norm at most `2ε`
  have one (u : Plane → ℝ) (hu : MemScaledHolder T (k+3) α ρ u) (hun : scaledHolderNorm T (k+3) α ρ u ≤ 2*ε) :
      (MemScaledHolder T (k+3) α ρ (fun s => fam half (p u s,ε)-(x₀+s,B (x₀+s))-ε • slope half (p u s)) ∧
        scaledHolderNorm T (k+3) α ρ
          (fun s => fam half (p u s,ε)-(x₀+s,B (x₀+s))-ε • slope half (p u s)) ≤ C₁*ε^2) ∧
      (MemScaledHolder T (k+3) α ρ (fun s => (fam half (p u s,ε)).2-B (x₀+s)) ∧
        scaledHolderNorm T (k+3) α ρ (fun s => (fam half (p u s,ε)).2-B (x₀+s)) ≤ C₁*ε) ∧
      ∀ s ∈ T, |ε⁻¹*u s| < 3 := by
    have u₁ := hu.const_smul uT ε⁻¹
    have u₂ : scaledHolderNorm T (k+3) α ρ (ε⁻¹ • u) ≤ 2 := by
      rw [scaledHolderNorm_smul T uT hu,Real.norm_of_nonneg (by positivity)]
      calc ε⁻¹*_ ≤ ε⁻¹*(2*ε) := mul_le_mul_of_nonneg_left hun (by positivity)
        _ = 2 := by field_simp
    have us (s) (hs : s ∈ T) : |ε⁻¹*u s| < 3 := by
      have := scaled_field_iteratedFDeriv_bound hT u₁ u₂ (j := 0) (by omega) s hs
      rw [norm_iteratedFDeriv_zero,pow_zero,div_one] at this
      exact lt_of_le_of_lt this (by norm_num)
    have c₀ := scaledHolder_const_bound T uT (k+3) ha ha1 hρ x₀
    have i₀ := scaledHolder_id_bound hT (k+3) ha ha1 hρ hρ.le (fun x hx => by
      simpa using (mem_ball_zero_iff.mp hx).le)
    have p₁ : MemScaledHolder T (k+3) α ρ (fun s : Plane => x₀+s) ∧
        scaledHolderNorm T (k+3) α ρ (fun s : Plane => x₀+s) ≤ 10*ρ :=
      ⟨c₀.1.add i₀.1 uT,(scaledHolderNorm_add_le uT c₀.1 i₀.1).trans (by
        have := i₀.2; norm_num at this; linarith [c₀.2])⟩
    have cq := scaledHolder_const_bound T uT (k+3) ha ha1 hρ q
    have p₂ := scaledHolder_pair uT b₆.1 u₁
    have p₃ := scaledHolder_pair uT p₁.1 p₂.1
    have p₄ := scaledHolder_pair uT cq.1 p₃.1
    have := hfam (p u) (convex_ball _ _) hT hρ hρ1 ball_diam hε (hεδ.trans l₁) p₄.1 (by
        have : 2430*K*ρ^2 ≤ 2430*K*1 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        refine p₄.2.trans ?_
        linarith [p₃.2,p₂.2,p₁.2,cq.2]) (fun s hs => by
        refine ⟨?_,?_,?_,?_⟩
        · exact mem_ball_zero_iff.mpr (qn.trans_lt (by norm_num))
        · exact mem_ball_zero_iff.mpr ((hn s hs).1.trans_lt (by linarith))
        · exact mem_ball_zero_iff.mpr (Bs s hs)
        · exact mem_ball_zero_iff.mpr (us s hs))
    exact ⟨this.1,this.2,us⟩
  have mv : MemScaledHolder T (k+3) α ρ (fun s => m (x₀+s)+v (x₀+s)) ∧
      scaledHolderNorm T (k+3) α ρ (fun s => m (x₀+s)+v (x₀+s)) ≤ 2*ε :=
    ⟨m₆.1.add hv uT,(scaledHolderNorm_add_le uT m₆.1 hv).trans (by linarith [m₆.2])⟩
  obtain ⟨⟨x₁,x₂⟩,_,xs⟩ := one _ mv.1 mv.2
  obtain ⟨⟨y₁,y₂⟩,⟨z₁,z₂⟩,ys⟩ := one _ m₆.1 (m₆.2.trans (by linarith))
  have F₁ (s) : fam half (p (fun s => m (x₀+s)+v (x₀+s)) s,ε) = P (fun x => B x+m x+v x) s := by
    simp only [fam,p,P,moved,qe]
    rw [← mul_assoc,mul_inv_cancel₀ hε.ne',one_mul,add_assoc]
  have F₀ (s) : fam half (p (fun s => m (x₀+s)) s,ε) = P (fun x => B x+m x) s := by
    simp only [fam,p,P,moved,qe]
    rw [← mul_assoc,mul_inv_cancel₀ hε.ne',one_mul]
  have sl (s) (hs : s ∈ T) := slope_spec half q0 (x := x₀+s) (b := B (x₀+s)) (fun n hn' =>
    ⟨mem_ball_zero_iff.mpr (qn.trans_lt (by norm_num)),
      mem_ball_zero_iff.mpr ((hn s hs).1.trans_lt (by linarith)),
      mem_ball_zero_iff.mpr ((Bs s hs).trans (by norm_num)),mem_ball_zero_iff.mpr hn'⟩)
  obtain ⟨g₁,g₂⟩ := drift_norm half (k+2) ha ha1 hρ hρ1 qn hx b₆.1 bn
  have g₃ := g₁.const_smul uT ε
  have g₄ : scaledHolderNorm T (k+3) α ρ (ε • fun s => B (x₀+s) • drift half q (x₀+s)) ≤ D*(ε*ρ^2) := by
    rw [scaledHolderNorm_smul T uT g₁,Real.norm_of_nonneg hε.le]
    refine (mul_le_mul_of_nonneg_left g₂ hε.le).trans (le_of_eq ?_)
    unfold D; ring
  have hor (u : Plane → ℝ) (us : ∀ s ∈ T, |ε⁻¹*u s| < 3)
      (w₁ : MemScaledHolder T (k+3) α ρ
        (fun s => fam half (p u s,ε)-(x₀+s,B (x₀+s))-ε • slope half (p u s)))
      (w₂ : scaledHolderNorm T (k+3) α ρ
        (fun s => fam half (p u s,ε)-(x₀+s,B (x₀+s))-ε • slope half (p u s)) ≤ C₁*ε^2) :
      MemScaledHolder T (k+3) α ρ (fun s => (fam half (p u s,ε)).1-(x₀+s)) ∧
        scaledHolderNorm T (k+3) α ρ (fun s => (fam half (p u s,ε)).1-(x₀+s)) ≤
          (D+2*C₁+2430*K)*(ε*ρ^2+ε^2) := by
    have h₁ := memScaledHolder_linear_post uT (ContinuousLinearMap.fst ℝ Plane ℝ) w₁
    have h₂ := scaledHolderNorm_linear_post_le uT (ContinuousLinearMap.fst ℝ Plane ℝ) w₁
    have h₃ := scaledHolderNorm_nonneg T (k+3) α ρ
      (fun s => fam half (p u s,ε)-(x₀+s,B (x₀+s))-ε • slope half (p u s))
    have h₄ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ℝ Plane ℝ) h₃
    have e : EqOn (fun s => ((ContinuousLinearMap.fst ℝ Plane ℝ) ∘ fun s =>
        fam half (p u s,ε)-(x₀+s,B (x₀+s))-ε • slope half (p u s)) s+
          (ε • fun s => B (x₀+s) • drift half q (x₀+s)) s)
        (fun s => (fam half (p u s,ε)).1-(x₀+s)) T := by
      intro s hs
      obtain ⟨g,ge,gn⟩ := sl s hs
      have := gn (ε⁻¹*u s) ((us s hs).trans (by norm_num))
      change slope half (p u s) = _ at this
      simp [this,ge]
    refine ⟨(h₁.add g₃ uT).congr e,norm_congr e ((scaledHolderNorm_add_le uT h₁ g₃).trans ?_)⟩
    have : 0 ≤ ε*ρ^2 := by positivity
    have : 0 ≤ ε^2 := by positivity
    have : 0 ≤ K*(ε*ρ^2) := by positivity
    have : 0 ≤ K*ε^2 := by positivity
    have : 0 ≤ C₁*(ε*ρ^2) := by positivity
    have : 0 ≤ C₁*ε^2 := by positivity
    have : 0 ≤ D*ε^2 := by positivity
    nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · have := hor _ xs x₁ x₂
    simpa only [F₁] using this
  · have := hor _ ys y₁ y₂
    simpa only [F₀] using this
  · have y₃ := y₁.const_smul uT (-1)
    have y₄ := scaledHolderNorm_smul T uT y₁ (-1)
    have e : EqOn (fun s => (fam half (p (fun s => m (x₀+s)+v (x₀+s)) s,ε)-(x₀+s,B (x₀+s))-
        ε • slope half (p (fun s => m (x₀+s)+v (x₀+s)) s))+((-1:ℝ) • fun s =>
          fam half (p (fun s => m (x₀+s)) s,ε)-(x₀+s,B (x₀+s))-
            ε • slope half (p (fun s => m (x₀+s)) s)) s)
        (fun s => P (fun x => B x+m x+v x) s-P (fun x => B x+m x) s-(0,v (x₀+s))) T := by
      intro s hs
      obtain ⟨g,ge,gn⟩ := sl s hs
      have t₁ := gn (ε⁻¹*(m (x₀+s)+v (x₀+s))) ((xs s hs).trans (by norm_num))
      have t₂ := gn (ε⁻¹*m (x₀+s)) ((ys s hs).trans (by norm_num))
      change slope half (p (fun s => m (x₀+s)+v (x₀+s)) s) = _ at t₁
      change slope half (p (fun s => m (x₀+s)) s) = _ at t₂
      simp only [Pi.smul_apply]
      rw [t₁,t₂,F₁,F₀]
      have w : ((0:Plane),v (x₀+s)) = ε • (((0:Plane),ε⁻¹*(m (x₀+s)+v (x₀+s)))-
          ((0:Plane),ε⁻¹*m (x₀+s))) := by
        ext i
        · simp
        · simp only [Prod.smul_snd,Prod.snd_sub,smul_eq_mul]; field_simp; ring
      rw [w]; module
    refine ⟨(x₁.add y₃ uT).congr e,norm_congr e ((scaledHolderNorm_add_le uT x₁ y₃).trans ?_)⟩
    rw [y₄]; norm_num
    have : 0 ≤ K*ε^2 := by positivity
    have : 0 ≤ D*ε^2 := by positivity
    nlinarith
  · have e : EqOn (fun s => ((fam half (p (fun s => m (x₀+s)) s,ε)).2-B (x₀+s))+B (x₀+s))
        (fun s => (P (fun x => B x+m x) s).2) T := fun s _ => by
      change _-_+_ = _
      rw [sub_add_cancel,F₀]
    refine ⟨(z₁.add b₆.1 uT).congr e,norm_congr e ((scaledHolderNorm_add_le uT z₁ b₆.1).trans ?_)⟩
    have : 0 ≤ K*ε := by positivity
    have : 0 ≤ C₁*ε := by positivity
    have : 0 ≤ D*ε := by positivity
    have : 0 ≤ (D+2*C₁)*ρ^2 := by positivity
    nlinarith


end SteklovLean.Realization.Finite.Recenter
