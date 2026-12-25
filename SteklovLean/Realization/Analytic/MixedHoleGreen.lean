module

public import SteklovLean.Realization.Analytic.SheetEndGreen
public import SteklovLean.Realization.Analytic.SideFlux

@[expose] public section

/-! Green's formula on the sheet with full and half holes, for fields with continuous traces on the cuts. -/

noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic

/-- The flux `∫ ρ (u ∂_r v - v ∂_r u) S dφ` over the side `σ` of the circle of radius `S` around `(t₀, c)`. -/
def sideCircleFlux (ρ : ℝ → ℝ) (a t0 c σ S : ℝ) (u v : ℝ × ℝ → ℝ) : ℝ :=
  S * ∫ φ in (-(Real.pi / 2))..(Real.pi / 2), sideFlux ρ (crossRadial a u v) (crossAngular u v) t0 c σ (S * Real.cos φ, S * Real.sin φ)

/-- **Green's formula on the sheet with full and half holes.** The holes have centres `(τ j, c j)`; the fields are regular at
distance at least `S j` from all centres; `u` is homogeneous and bounded at the end; the source `g` of `v` vanishes within
`S₀ j` of the centres and for `t ≥ T₁`. -/
theorem mixed_green_cuts {ι : Type*} [Fintype ι] {d T1 : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
    (hT1 : filledDoublingA d + 12 < T1) {τ c S S0 : ι → ℝ} {σs : ι → Finset ℝ}
    (hσ : ∀ j, IsHoleSides (filledDoublingA d) (τ j) (S0 j) (σs j)) (hT : ∀ j, τ j + S0 j ≤ T1)
    (hS : ∀ j, 0 < S j) (hSS : ∀ j, S j < S0 j) (hπ : ∀ j, S0 j < Real.pi)
    (hsep : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ S0 i → S0 j ≤ holeDist (τ j) (c j) p)
    {u v g : ℝ × ℝ → ℝ}
    (hreg : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → (∀ j, S j ≤ holeDist (τ j) (c j) p) →
      RegularAt (filledDoublingA d) u p ∧ RegularAt (filledDoublingA d) v p ∧
        ContinuousWithinAt g {q | filledDoublingA d ≤ q.1} p)
    (heq : ∀ p : ℝ × ℝ, filledDoublingA d < p.1 → (∀ j, S j ≤ holeDist (τ j) (c j) p) →
      filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p = 0 ∧
        (filledDoublingScale d p.1) ^ 2 * filledDoublingNativeGlobalConjugatedJacobi hd0 hd v p = g p)
    (hbd : ∀ θ, (∀ j, S j ≤ holeDist (τ j) (c j) (filledDoublingA d, θ)) →
      radialD (filledDoublingA d) u (filledDoublingA d, θ) = 0 ∧ radialD (filledDoublingA d) v (filledDoublingA d, θ) = 0)
    (hup : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) (hvp : ∀ t θ, v (t, θ + 2 * Real.pi) = v (t, θ)) {Mu Mv : ℝ}
    (hu : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |u p| ≤ Mu) (hv : ∀ p : ℝ × ℝ, T1 ≤ p.1 → |v p| ≤ Mv)
    (hvt : ∀ ε : ℝ, 0 < ε → ∃ T, ∀ p : ℝ × ℝ, T ≤ p.1 → |radialD (filledDoublingA d) v p| ≤ ε)
    (hg : ∀ p : ℝ × ℝ, T1 ≤ p.1 → g p = 0)
    (hgh : ∀ p : ℝ × ℝ, (∃ j, holeDist (τ j) (c j) p ≤ S0 j) → g p = 0) :
    ∑ j, ∑ σ ∈ σs j, sideCircleFlux (sheetWeight d) (filledDoublingA d) (τ j) (c j) σ (S j) u v +
      ∫ t in (filledDoublingA d)..T1, ∫ θ in 0..(2 * Real.pi), sheetWeight d t * (u (t, θ) * g (t, θ)) = 0 := by
  classical
  have hπp := Real.pi_pos
  set a := filledDoublingA d with ha
  set ρ := sheetWeight d with hρd
  have haT : a ≤ T1 := by linarith
  have hρc : Continuous ρ := continuous_iff_continuousAt.mpr fun t => (sheetWeight_hasDerivAt hd0 hd t).continuousAt
  have hS0 (j : ι) : S j ≤ S0 j := (hSS j).le
  have hFc (j : ι) (σ : ℝ) (hj : σ ∈ σs j) :
      ContinuousOn (sideFlux ρ (crossRadial a u v) (crossAngular u v) (τ j) (c j) σ) (halfAnnulus (S j) (S0 j)) := by
    refine sideFlux_continuousOn (a := a) hρc (hS j) fun z hz => ?_
    obtain ⟨hp, hD⟩ := (hσ j).point (c := c j) (hπ j) hj hz
    obtain ⟨h1, h2, -⟩ := hreg _ hp fun i => by
      by_cases hij : j = i
      · subst hij
        rw [hD]
        exact hz.2.1
      · exact (hS0 i).trans (hsep j i hij _ (by rw [hD]; exact hz.2.2))
    exact ⟨hp, (h1.value.mul h2.radial).sub (h2.value.mul h1.radial), (h1.value.mul h2.angular).sub (h2.value.mul h1.angular)⟩
  -- the source term
  have hgc : ContinuousOn (fun q : ℝ × ℝ => ρ q.1 * (u q * g q)) {q | a ≤ q.1} := by
    intro p hp
    by_cases h : ∀ j, S j ≤ holeDist (τ j) (c j) p
    · obtain ⟨h1, -, h3⟩ := hreg p hp h
      exact (hρc.comp continuous_fst).continuousWithinAt.mul (h1.value.mul h3)
    · obtain ⟨j, hj⟩ := not_forall.mp h
      have hev : ∀ᶠ q in 𝓝 p, g q = 0 :=
        ((continuous_holeDist (τ j) (c j)).continuousAt.eventually (gt_mem_nhds (not_le.mp hj))).mono
          fun q hq => hgh q ⟨j, (le_of_lt hq).trans (hS0 j)⟩
      exact (continuousAt_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
        (nhdsWithin_le_nhds (hev.mono fun q hq => by simp [hq])) (by simp [hev.self_of_nhds])
  -- the identity for one cutoff
  have key (ε : ℝ) (hε : 0 < ε) (hεS : ∀ j, S j + ε < S0 j) :
      ∑ j, ∑ σ ∈ σs j, (∫ z in {z : ℝ × ℝ | 0 < z.1}, shellWeight (S j) ε (√(z.1 ^ 2 + z.2 ^ 2)) *
        sideFlux ρ (crossRadial a u v) (crossAngular u v) (τ j) (c j) σ z) +
      ∫ t in a..T1, ∫ θ in 0..(2 * Real.pi), ρ t * (u (t, θ) * g (t, θ)) = 0 := by
    have hcut (j : ι) : ContDiff ℝ 1 (holeCut (S j) ε (τ j) (c j)) := holeCut_contDiff (hS j) hε ((hεS j).trans (hπ j))
    let ζ : ℝ × ℝ → ℝ := fun q => 1 - ∑ j, (1 - holeCut (S j) ε (τ j) (c j) q)
    have hζ : ContDiff ℝ 1 ζ := contDiff_const.sub (ContDiff.sum fun j _ => contDiff_const.sub (hcut j))
    have hζf (q e : ℝ × ℝ) : fderiv ℝ ζ q e = ∑ j, fderiv ℝ (holeCut (S j) ε (τ j) (c j)) q e := by
      have h : HasFDerivAt ζ (∑ j, fderiv ℝ (holeCut (S j) ε (τ j) (c j)) q) q := by
        have h1 : HasFDerivAt (fun q => ∑ j, (1 - holeCut (S j) ε (τ j) (c j) q)) (∑ j, -fderiv ℝ (holeCut (S j) ε (τ j) (c j)) q) q :=
          HasFDerivAt.fun_sum fun j _ => (((hcut j).differentiable (by norm_num) q).hasFDerivAt).const_sub 1
        refine (h1.const_sub 1).congr_fderiv ?_
        rw [Finset.sum_neg_distrib, neg_neg]
      rw [h.fderiv, ContinuousLinearMap.sum_apply]
    have hζ0 {q : ℝ × ℝ} {j : ι} (hj : holeDist (τ j) (c j) q ≤ S j) : ζ q = 0 := by
      have : ∑ i, (1 - holeCut (S i) ε (τ i) (c i) q) = 1 := by
        rw [Finset.sum_eq_single j]
        · rw [holeCut_zero hε hj, sub_zero]
        · intro i _ hij
          rw [holeCut_one hε ((hεS i).le.trans (hsep j i (Ne.symm hij) q (hj.trans (hS0 j)))), sub_self]
        · exact fun h => absurd (Finset.mem_univ j) h
      simp only [ζ, this, sub_self]
    have hζ1 {q : ℝ × ℝ} (h : ∀ j, S0 j ≤ holeDist (τ j) (c j) q) : ζ q = 1 := by
      have : ∑ i, (1 - holeCut (S i) ε (τ i) (c i) q) = 0 := Finset.sum_eq_zero fun i _ => by
        rw [holeCut_one hε ((hεS i).le.trans (h i)), sub_self]
      simp only [ζ, this, sub_zero]
    have hdich (p : ℝ × ℝ) : (∀ᶠ q in 𝓝 p, ζ q = 0) ∨ ∀ j, S j ≤ holeDist (τ j) (c j) p := by
      by_cases h : ∀ j, S j ≤ holeDist (τ j) (c j) p
      · exact Or.inr h
      · obtain ⟨j, hj⟩ := not_forall.mp h
        exact Or.inl (((continuous_holeDist (τ j) (c j)).continuousAt.eventually (gt_mem_nhds (not_le.mp hj))).mono
          fun q hq => hζ0 (le_of_lt hq))
    have hG := sheet_end_green hd0 hd hT1 (ζ := ζ) (u := u) (v := v) (g := g) hζ
      (fun t θ ht => hζ1 fun j => by
        refine le_trans ?_ ((le_abs_self _).trans (abs_height_le_holeDist (τ j) (c j) (t, θ)))
        change S0 j ≤ t - τ j
        linarith [hT j])
      (fun p hp => (hdich p).imp id fun h => hreg p hp h)
      (fun p hp => (hdich p).imp (fun h => h.self_of_nhds) fun h => heq p hp h)
      (fun θ => (hdich (a, θ)).imp (fun h => h.self_of_nhds) fun h => hbd θ h)
      (fun t θ => by simp only [ζ, holeCut_periodic]) hup hvp hu hv hvt hg
    -- every term is continuous
    have hterm (j : ι) : ContinuousOn (fun q : ℝ × ℝ => ρ q.1 * (fderiv ℝ (holeCut (S j) ε (τ j) (c j)) q (1, 0) * crossRadial a u v q +
        fderiv ℝ (holeCut (S j) ε (τ j) (c j)) q (0, 1) * crossAngular u v q)) {q | a ≤ q.1} := by
      intro p hp
      have hflat (k : ℝ) (h : holeCut (S j) ε (τ j) (c j) =ᶠ[𝓝 p] fun _ => k) : ContinuousWithinAt (fun q : ℝ × ℝ =>
          ρ q.1 * (fderiv ℝ (holeCut (S j) ε (τ j) (c j)) q (1, 0) * crossRadial a u v q +
            fderiv ℝ (holeCut (S j) ε (τ j) (c j)) q (0, 1) * crossAngular u v q)) {q | a ≤ q.1} p := by
        have hz : ∀ᶠ q in 𝓝 p, fderiv ℝ (holeCut (S j) ε (τ j) (c j)) q = 0 := by
          filter_upwards [h.eventually_nhds] with q hq
          have hq' : holeCut (S j) ε (τ j) (c j) =ᶠ[𝓝 q] fun _ => k := hq
          rw [hq'.fderiv_eq]
          simp
        exact (continuousAt_const (y := (0 : ℝ))).continuousWithinAt.congr_of_eventuallyEq
          (nhdsWithin_le_nhds (hz.mono fun q hq => by simp [hq])) (by simp [hz.self_of_nhds])
      rcases lt_or_ge (holeDist (τ j) (c j) p) (S j) with h | h
      · exact hflat 0 (((continuous_holeDist (τ j) (c j)).continuousAt.eventually (gt_mem_nhds h)).mono
          fun q hq => holeCut_zero hε (le_of_lt hq))
      rcases lt_or_ge (S j + ε) (holeDist (τ j) (c j) p) with h' | h'
      · exact hflat 1 (((continuous_holeDist (τ j) (c j)).continuousAt.eventually (lt_mem_nhds h')).mono
          fun q hq => holeCut_one hε (le_of_lt hq))
      obtain ⟨h1, h2, -⟩ := hreg p hp fun i => by
        by_cases hij : j = i
        · exact hij ▸ h
        · exact (hS0 i).trans (hsep j i hij p (h'.trans (hεS j).le))
      have hd (e : ℝ × ℝ) : ContinuousWithinAt (fun q => fderiv ℝ (holeCut (S j) ε (τ j) (c j)) q e) {q | a ≤ q.1} p :=
        (((hcut j).continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousWithinAt
      exact (hρc.comp continuous_fst).continuousWithinAt.mul
        (((hd _).mul ((h1.value.mul h2.radial).sub (h2.value.mul h1.radial))).add
          ((hd _).mul ((h1.value.mul h2.angular).sub (h2.value.mul h1.angular))))
    have hflux (j : ι) := cutGradient_sides (hσ j) (c := c j) (T1 := T1) (hS j) hε (hεS j).le (hπ j) (hT j) (ρ := ρ)
      (crossRadial_periodic (a := a) hup hvp) (crossAngular_periodic hup hvp) (hFc j) (hterm j)
    have hbox (j : ι) := box_integral (L := 2 * Real.pi) haT (by positivity) (hterm j)
    have hboxg := box_integral (L := 2 * Real.pi) haT (by positivity) hgc
    rw [Finset.sum_congr rfl fun j _ => (hflux j).symm.trans (hbox j).2, hboxg.2,
      ← integral_finset_sum _ fun j _ => (hbox j).1, ← integral_add (integrable_finset_sum _ fun j _ => (hbox j).1) hboxg.1]
    have hsum : ContinuousOn (fun q : ℝ × ℝ => (∑ j, ρ q.1 * (fderiv ℝ (holeCut (S j) ε (τ j) (c j)) q (1, 0) * crossRadial a u v q +
        fderiv ℝ (holeCut (S j) ε (τ j) (c j)) q (0, 1) * crossAngular u v q)) + ρ q.1 * (u q * g q)) {q | a ≤ q.1} :=
      (continuousOn_finset_sum _ fun j _ => hterm j).add hgc
    rw [← (box_integral (L := 2 * Real.pi) haT (by positivity) hsum).2]
    refine Eq.trans (intervalIntegral.integral_congr fun t _ => intervalIntegral.integral_congr fun θ _ => ?_) hG
    have hzg : ζ (t, θ) * (u (t, θ) * g (t, θ)) = u (t, θ) * g (t, θ) := by
      by_cases h : ∃ j, holeDist (τ j) (c j) (t, θ) ≤ S0 j
      · rw [hgh _ h]
        ring
      · rw [hζ1 fun j => le_of_lt (not_le.mp fun hj => h ⟨j, hj⟩), one_mul]
    simp only
    rw [hzg, hζf, hζf, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    ring
  -- the limit
  have hlim : Tendsto (fun ε => ∑ j, ∑ σ ∈ σs j, (∫ z in {z : ℝ × ℝ | 0 < z.1}, shellWeight (S j) ε (√(z.1 ^ 2 + z.2 ^ 2)) *
      sideFlux ρ (crossRadial a u v) (crossAngular u v) (τ j) (c j) σ z) +
      ∫ t in a..T1, ∫ θ in 0..(2 * Real.pi), ρ t * (u (t, θ) * g (t, θ))) (𝓝[>] 0)
      (𝓝 (∑ j, ∑ σ ∈ σs j, sideCircleFlux ρ a (τ j) (c j) σ (S j) u v +
        ∫ t in a..T1, ∫ θ in 0..(2 * Real.pi), ρ t * (u (t, θ) * g (t, θ)))) :=
    (tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun σ hj => halfShell_tendsto (hS j) (hSS j) (hFc j σ hj)).add_const _
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, ε < S0 j - S j :=
    eventually_all.mpr fun j => nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr (hSS j)))
  filter_upwards [hev, self_mem_nhdsWithin] with ε h1 h2
  exact (key ε h2 fun j => by linarith [h1 j]).symm


end Steklov.Realization.Analytic
