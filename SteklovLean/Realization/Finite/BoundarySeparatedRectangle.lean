module

public import SteklovLean.Realization.Finite.BoundaryCubicSeventhJointJets
public import SteklovLean.Realization.Finite.BoundarySeparatedPrincipalJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Uniform estimates for the original boundary pole through order five,
including the straight edge and retaining its criticality loss. -/
theorem boundaryCylinderPolePullback_separated_rectangle_jets {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 2*Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ v : AddCircle (2*Real.pi),
      let c := realizationCriticalParameter d
      let S := Icc (0:ℝ) 1 ×ˢ Icc a b
      let F := fun q : ℝ × ℝ => boundaryCylinderPolePullback c v (Real.artanh c+q.1) q.2
      ContDiffOn ℝ 5 F S ∧ ∀ q ∈ S, ∀ j ≤ 5, ‖iteratedFDerivWithin ℝ j F S q‖ ≤ C/d := by
  choose A hA hP using separatedPrincipal_uniform_jets ha hab hb
  have hbound (i : Fin 6) : ∃ B : ℝ, 0 < B ∧ ∀ c : ℝ, 1/2 ≤ c → c < 1 →
      ∀ q : ℝ × ℝ, 0 ≤ q.1 → ‖iteratedFDerivWithin ℝ (i:ℕ)
        (fun y : ℝ × ℝ => boundaryPoleCubicSeventhResidual c y.1 y.2)
        {x | 0 ≤ x.1} q‖ ≤ B :=
    boundaryPoleCubicSeventhResidual_closed_frechet_jet_uniform_bound i (by omega)
  choose B hB hR using hbound
  let C := (∑ i : Fin 6, (A i+B i))+1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (add_pos (hA i) (hB i)).le) one_pos
  refine ⟨C,hC,?_⟩
  intro d hd hdhalf v c S F
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hdhalf
  have hc' : c ≤ 3/4 := by
    have hh : c^2 = (1-d)/2 := Real.sq_sqrt (by linarith)
    nlinarith
  have hc1 : c < 1 := by linarith
  have hcrit : criticality c = d := realizationCriticalParameter_criticality (by linarith)
  let P := fun q => separatedPrincipal ((c,Real.artanh c),q)
  let R := fun q : ℝ × ℝ => boundaryPoleCubicSeventhResidual c q.1 q.2
  let U := {q : ℝ × ℝ | 0 ≤ q.1}
  have hu : UniqueDiffOn ℝ U := by
    rw [show U = Ici (0:ℝ) ×ˢ (univ : Set ℝ) by ext; simp [U]]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hab)
  have hsub : S ⊆ U := fun q hq => hq.1.1
  have hp : ContDiffOn ℝ 5 P S := (hP 0 c ⟨hc,hc'⟩).1.of_le (by simp)
  have hr : ContDiffOn ℝ 5 R U := boundaryPoleCubicSeventhResidual_closed_contDiffOn_five hc hc1
  have ht : ContDiffOn ℝ 5 (d⁻¹ • P) S := hp.const_smul (d⁻¹)
  have he : EqOn F ((d⁻¹ • P)+R) S := by
    intro q hq
    have hh := separatedPrincipal_identity hc hc1 (hcrit.trans_ne hd.ne') v q hq.1.1
      (separatedAngle_nonzero ha hb hq.2)
    rw [hcrit] at hh
    change d*F q = P q + d*R q at hh
    change F q = d⁻¹*P q + R q
    field_simp
    linarith
  refine ⟨(ht.add (hr.mono hsub)).congr he,?_⟩
  intro q hq j hj
  let i : Fin 6 := ⟨j,by omega⟩
  have hj' : (j:ℕ∞ω) ≤ 5 := by exact_mod_cast hj
  have hle : A j+B i ≤ C :=
    (Finset.single_le_sum (f := fun l : Fin 6 => A l+B l)
      (fun l _ => (add_pos (hA l) (hB l)).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right one_pos.le)
  rw [iteratedFDerivWithin_congr he hq,iteratedFDerivWithin_add_apply
    ((ht.of_le hj') q hq) (((hr.mono hsub).of_le hj') q hq) hs hq,
    iteratedFDerivWithin_const_smul_apply ((hp.of_le hj') q hq) hs hq,
    iteratedFDerivWithin_subset hsub hs hu (hr.of_le hj') hq]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
  apply (add_le_add (mul_le_mul_of_nonneg_left ((hP j c ⟨hc,hc'⟩).2 q hq)
    (inv_nonneg.mpr hd.le)) (hR i c hc hc1 q hq.1.1)).trans
  rw [inv_mul_eq_div,div_add',div_le_div_iff_of_pos_right hd] <;> first
    | exact hd.ne'
    | nlinarith [hB i]


end SteklovLean.Realization.Finite
