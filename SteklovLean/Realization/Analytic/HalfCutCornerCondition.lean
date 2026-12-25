module

public import Mathlib.Topology.Order.Filter
public import SteklovLean.Realization.Analytic.HalfLiftHeightNorm

@[expose] public section

/-! The corner condition for the value traces on half cuts. If a function on the sheet `t ≥ a` satisfies the Neumann
condition at the two endpoints of a half cut around `(a, θ₁)`, and is `C²` up to the boundary in log-polar coordinates,
then the angular derivative of its trace vanishes at both endpoints: the trace belongs to the Neumann trace space. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_35b49f62_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The straight path into the sheet from the endpoint of the half cut, in log-polar coordinates. -/
def cornerPath (x0 ε η : ℝ) : ℝ × ℝ := (x0 + Real.log (Real.cos η), ε * (Real.pi / 2 - η))

theorem hasDerivAt_cornerPath (x0 ε : ℝ) : HasDerivAt (cornerPath x0 ε) (0, -ε) 0 := by
  have h1 : HasDerivAt (fun η : ℝ => x0 + Real.log (Real.cos η)) 0 0 := by
    have h := ((Real.hasDerivAt_cos 0).log (by simp)).const_add x0
    simpa using h
  have h2 : HasDerivAt (fun η : ℝ => ε * (Real.pi / 2 - η)) (-ε) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_sub (Real.pi / 2)).const_mul ε
    simpa using h
  exact h1.prodMk h2

theorem centrePolar_cornerPath (a θ1 x0 : ℝ) {ε η : ℝ} (hε : ε = 1 ∨ ε = -1) (hη : 0 < Real.cos η) :
    centrePolar a θ1 (cornerPath x0 ε η) = (a + Real.exp (-x0) * Real.tan η, θ1 + ε * Real.exp (-x0)) := by
  have he : Real.exp (-(x0 + Real.log (Real.cos η))) = Real.exp (-x0) / Real.cos η := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hη, div_eq_mul_inv]
  have hc : Real.cos (ε * (Real.pi / 2 - η)) = Real.sin η := by
    rcases hε with rfl | rfl
    · rw [one_mul, Real.cos_pi_div_two_sub]
    · rw [neg_one_mul, Real.cos_neg, Real.cos_pi_div_two_sub]
  have hs : Real.sin (ε * (Real.pi / 2 - η)) = ε * Real.cos η := by
    rcases hε with rfl | rfl
    · rw [one_mul, one_mul, Real.sin_pi_div_two_sub]
    · rw [neg_one_mul, Real.sin_neg, Real.sin_pi_div_two_sub, neg_one_mul]
  unfold centrePolar cornerPath
  dsimp only
  rw [he, hc, hs, Real.tan_eq_sin_div_cos]
  refine Prod.ext ?_ ?_
  · dsimp only
    ring
  · dsimp only
    field_simp

/-- The angular derivative vanishes at the endpoints of the half cut. -/
theorem patchJet_angular_corner {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {G : Fin 6 → ℝ × ℝ → ℝ} {a θ1 x0 ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hG : IsPatchJet D (fun z => u (centrePolar a θ1 z)) G)
    (hD : ∀ᶠ η in 𝓝[Ici (0 : ℝ)] 0, cornerPath x0 ε η ∈ D)
    (hN : HasDerivWithinAt (fun s => u (s, θ1 + ε * Real.exp (-x0))) 0 (Ici a) a) :
    G 2 (x0, ε * (Real.pi / 2)) = 0 := by
  have h0 : cornerPath x0 ε 0 = (x0, ε * (Real.pi / 2)) := by simp [cornerPath]
  have h0D : cornerPath x0 ε 0 ∈ D := hD.self_of_nhdsWithin (mem_Ici.mpr le_rfl)
  set T : Set ℝ := {η | η ∈ Ici (0 : ℝ) ∧ cornerPath x0 ε η ∈ D} with hT
  have hTn : T ∈ 𝓝[Ici (0 : ℝ)] 0 := by
    filter_upwards [self_mem_nhdsWithin, hD] with η h1 h2 using ⟨h1, h2⟩
  have h1 : HasDerivWithinAt (fun η => G 0 (cornerPath x0 ε η))
      (realCoordinateDifferential (G 1 (cornerPath x0 ε 0)) (G 2 (cornerPath x0 ε 0)) (0, -ε)) T 0 :=
    (hG.2.1 _ h0D).comp_hasDerivWithinAt (0 : ℝ) (hasDerivAt_cornerPath x0 ε).hasDerivWithinAt (fun η hη => hη.2)
  have h1' := h1.mono_of_mem_nhdsWithin hTn
  have htan : HasDerivAt (fun η : ℝ => a + Real.exp (-x0) * Real.tan η) (Real.exp (-x0)) 0 := by
    have h := ((Real.hasDerivAt_tan (x := 0) (by simp)).const_mul (Real.exp (-x0))).const_add a
    simpa using h
  have hcos : ∀ᶠ η in 𝓝[Ici (0 : ℝ)] 0, η ∈ Ico 0 (Real.pi / 2) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2))]
      with η h2 h3 using ⟨h2, h3⟩
  have h2 : HasDerivWithinAt (fun η => u (a + Real.exp (-x0) * Real.tan η, θ1 + ε * Real.exp (-x0)))
      (0 * Real.exp (-x0)) (Ico 0 (Real.pi / 2)) 0 := by
    have hN' : HasDerivWithinAt (fun s => u (s, θ1 + ε * Real.exp (-x0))) 0 (Ici a)
        (a + Real.exp (-x0) * Real.tan 0) := by simpa using hN
    refine hN'.comp (0 : ℝ) htan.hasDerivWithinAt ?_
    intro η hη
    exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hη.1 hη.2.le))
  have h2' := h2.mono_of_mem_nhdsWithin hcos
  have he : (fun η => G 0 (cornerPath x0 ε η)) =ᶠ[𝓝[Ici (0 : ℝ)] 0]
      fun η => u (a + Real.exp (-x0) * Real.tan η, θ1 + ε * Real.exp (-x0)) := by
    filter_upwards [hD, hcos] with η h3 h4
    exact (hG.1 _ h3).trans (congrArg u (centrePolar_cornerPath a θ1 x0 hε
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [h4.1, Real.pi_pos], h4.2⟩)))
  have h3 := h2'.congr_of_eventuallyEq he (he.self_of_nhdsWithin (mem_Ici.mpr le_rfl))
  have h4 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1' h3
  rw [h0] at h4
  have h5 : realCoordinateDifferential (G 1 (x0, ε * (Real.pi / 2))) (G 2 (x0, ε * (Real.pi / 2))) (0, -ε) =
      -(ε * G 2 (x0, ε * (Real.pi / 2))) := by
    simp [realCoordinateDifferential]
    ring
  rw [h5, zero_mul, neg_eq_zero] at h4
  rcases hε with h | h <;> rw [h] at h4 ⊢ <;> simpa using h4

/-- The value trace belongs to the Neumann trace space if the angular derivative vanishes at the two endpoints. -/
theorem halfCut_value_mem_neumann_of_corner {α : ℝ≥0} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {M a θ1 x0 c : ℝ}
    (hu : PatchC2Bound α D (fun z => u (centrePolar a θ1 z)) M)
    (harc : ∀ x : NeckHalfAngle, (x0, x.val) ∈ D)
    (hcorner : ∀ G, IsPatchJet D (fun z => u (centrePolar a θ1 z)) G → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      G 2 (x0, ε * (Real.pi / 2)) = 0)
    (V : HalfIntervalC2Jet α) (hV : ∀ x : NeckHalfAngle, V.val.1 x = u (centrePolar a θ1 (x0, x.val)) - c) :
    V ∈ halfNeumannC2Submodule α := by
  obtain ⟨G, hG, -, -⟩ := hu
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hlt : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hinner : ∀ y ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), jetFirst V y = G 2 (x0, y) := by
    intro y hy
    have hyc := Ioo_subset_Icc_self hy
    have h1 : HasDerivWithinAt (jetFunction V) (jetFirst V y) (Icc (-(Real.pi / 2)) (Real.pi / 2)) y :=
      (hasDerivAt_jetFunction V hy).hasDerivWithinAt
    have hl : HasDerivAt (fun y : ℝ => ((x0, y) : ℝ × ℝ)) (0, 1) y :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 : HasDerivWithinAt (fun y : ℝ => G 0 (x0, y))
        (realCoordinateDifferential (G 1 (x0, y)) (G 2 (x0, y)) (0, 1)) (Icc (-(Real.pi / 2)) (Real.pi / 2)) y :=
      (hG.2.1 _ (harc ⟨y, hyc⟩)).comp_hasDerivWithinAt y hl.hasDerivWithinAt (fun w hw => harc ⟨w, hw⟩)
    have he : ∀ w ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), jetFunction V w = G 0 (x0, w) - c := by
      intro w hw
      rw [hG.1 _ (harc ⟨w, hw⟩), ← hV ⟨w, hw⟩]
      exact intervalExtension_on_interval hle V.val.1 ⟨w, hw⟩
    have h3 := (h2.sub_const c).congr he (he _ hyc)
    rw [(uniqueDiffOn_Icc hlt y hyc).eq_deriv _ h1 h3]
    simp [realCoordinateDifferential]
  have hcont : ContinuousOn (fun y : ℝ => G 2 (x0, y)) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro y hy
    have h1 : ContinuousWithinAt (G 2) D (x0, y) := (hG.2.2.2 _ (harc ⟨y, hy⟩)).continuousWithinAt
    exact h1.comp (by fun_prop) (fun w hw => harc ⟨w, hw⟩)
  have key : ∀ x : NeckHalfAngle, V.val.2.1 x = G 2 (x0, x.val) := by
    intro x
    have h1 : EqOn (jetFirst V) (fun y => G 2 (x0, y)) (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
      EqOn.of_subset_closure hinner (continuous_intervalExtension hle V.val.2.1).continuousOn hcont Ioo_subset_Icc_self
        (closure_Ioo hlt.ne).ge
    exact (intervalExtension_on_interval hle V.val.2.1 x).symm.trans (h1 x.property)
  rw [mem_halfNeumannC2Submodule_iff]
  intro right
  rw [key]
  cases right
  · have h := hcorner G hG _ (Or.inr rfl)
    rw [neg_one_mul] at h
    exact h
  · have h := hcorner G hG _ (Or.inl rfl)
    rw [one_mul] at h
    exact h

/-- **The corner condition.** The value trace on a half cut, minus a constant, belongs to the Neumann trace space. -/
theorem halfCut_value_mem_neumann {α : ℝ≥0} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {M a θ1 x0 c : ℝ}
    (hu : PatchC2Bound α D (fun z => u (centrePolar a θ1 z)) M)
    (harc : ∀ x : NeckHalfAngle, (x0, x.val) ∈ D)
    (hD : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ᶠ η in 𝓝[Ici (0 : ℝ)] 0, cornerPath x0 ε η ∈ D)
    (hN : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → HasDerivWithinAt (fun s => u (s, θ1 + ε * Real.exp (-x0))) 0 (Ici a) a)
    (V : HalfIntervalC2Jet α) (hV : ∀ x : NeckHalfAngle, V.val.1 x = u (centrePolar a θ1 (x0, x.val)) - c) :
    V ∈ halfNeumannC2Submodule α :=
  halfCut_value_mem_neumann_of_corner hu harc (fun _ hG ε hε => patchJet_angular_corner hε hG (hD ε hε) (hN ε hε)) V hV


end Steklov.Realization.Analytic
