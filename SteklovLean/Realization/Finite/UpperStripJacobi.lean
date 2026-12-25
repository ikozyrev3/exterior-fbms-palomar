module

public import SteklovLean.Realization.Finite.AnnulusGraphEndJet
public import SteklovLean.Realization.Finite.ArticleAuxiliaryOmegaAngularDerivative
public import SteklovLean.Realization.Finite.StripJacobiField
public import SteklovLean.Realization.Finite.UpperStripField

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.UpperStrip
open StripJacobi (translated)
set_option backward.isDefEq.respectTransparency false

variable {I J : Type*} [Fintype I] [Fintype J]

theorem native {d : ℝ} (hd : 0 < d) (hd1 : d < 1/2)
    (A : FiniteDoublingData (realizationCriticalParameter d) I J)
    (hA : ∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1)
    (t θ : ℝ) (ht : Real.artanh (realizationCriticalParameter d) < t) :
    translated d A (t,θ) = normalizedFiniteDoublingField d A (⟨t,ht.le⟩,(θ : AddCircle (2*Real.pi))) := by
  let T := realizationCriticalHeight d
  have hh : Real.artanh (realizationCriticalParameter d) < T + ((-T,(0:ℝ))+(t,θ)).1 := by
    simpa using ht
  rw [translated,WholeStrip.overlap hd hd1 A hA _ hh,finiteDoublingNormalizedFieldChartLift,
    WholeStrip.target _ hh.le]
  simp [T]

theorem jets (n : ℕ) :
    ∃ U B C D : ℝ, 0 < U ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c I J,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      ∀ t : ℝ, realizationCriticalHeight d + 3 ≤ t → ∀ x : ℝ × ℝ, |x.1-t| < 1 →
        AnnulusGraph.EndJacobiAt c t (translated d A) x ∧
        ‖iteratedFDeriv ℝ n (translated d A) x‖ ≤
          |A.background|/d*U*(1+x.1) + (∑ j, |A.boundaryWeight j|)*(B/(2*d)+C) +
          (∑ i, |A.fullWeight i|)*(D*(1+x.1)) := by
  obtain ⟨U,B,C,D,hu,hb,hc,hD,h⟩ := bound (I := I) (J := J) n
  refine ⟨U,B,C,D,hu,hb,hc,hD,?_⟩
  filter_upwards [h, StripJacobi.translated_solution (I := I) (J := J),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with d hh hj hd hd1
  intro c A hA t ht x hx
  change 0 < d at hd
  change d < 1/2 at hd1
  have hp : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hT : Real.artanh c ≤ realizationCriticalHeight d := by
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))))
  have hxt : realizationCriticalHeight d + 2 < x.1 := by linarith [(abs_lt.mp hx).1]
  have hlow : Real.artanh c < x.1 := by linarith
  have hsol := hj A hA x.1 x.2 hlow (fun i => Or.inl (by linarith [(abs_le.mp (hA i)).2]))
  have ha := hh A (fun i => by linarith [(abs_le.mp (hA i)).1])
    (fun i => by linarith [(abs_le.mp (hA i)).2])
  refine ⟨⟨hsol.1.of_le (by simp),(realizationCriticalParameter_ge_half hd1.le).trans
    (annulusRadius_ge_boundary_radius hp.1 hp.2 hlow.le),hx.le,?_⟩,?_⟩
  · have he := hsol.2
    unfold cylinderJacobi at he
    rw [inv_pow]
    convert he using 1; ring
  · have he : translated d A =ᶠ[𝓝 x] LowerStrip.field d A := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hxt] with y hy
      have hl : Real.artanh c < y.1 := by linarith
      exact (native hd hd1 A hA y.1 y.2 hl).trans (ha y.1 y.2 hl.le hy.le).1.symm
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    exact (ha x.1 x.2 hlow.le hxt.le).2.2


