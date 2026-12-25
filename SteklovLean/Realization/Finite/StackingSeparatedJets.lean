module

public import SteklovLean.Realization.Finite.BoundaryCubicSeventhJointJets
public import SteklovLean.Realization.Finite.BoundarySeparatedPrincipalJets
public import SteklovLean.Realization.Finite.NativeCenteredQuadratic

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- At fixed noncritical c the signed criticality is divided out before
taking norms. In particular this applies to the negative value at 4/5. -/
theorem fixedAnnulus_separated_rectangle_jets {c a b : ℝ}
    (hc : 1/2 ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (ha : 0 < a) (hab : a < b) (hb : b < 2*Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : AddCircle (2*Real.pi),
      let S := Icc (0:ℝ) 1 ×ˢ Icc a b
      let F := fun q : ℝ × ℝ => boundaryCylinderPolePullback c v (Real.artanh c+q.1) q.2
      ContDiffOn ℝ 5 F S ∧ ∀ q ∈ S, ∀ j ≤ 5, ‖iteratedFDerivWithin ℝ j F S q‖ ≤ C := by
  let S := Icc (0:ℝ) 1 ×ˢ Icc a b
  let P := fun q => separatedPrincipal ((c,Real.artanh c),q)
  let R := fun q : ℝ × ℝ => boundaryPoleCubicSeventhResidual c q.1 q.2
  let G := (criticality c)⁻¹ • P + R
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hab)
  have hk : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hp : ContDiffOn ℝ ∞ P S :=
    (separatedPrincipal_smooth ha hb).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun x hx => ⟨mem_univ _,hx⟩)
  have hr : ContDiffOn ℝ 5 R S :=
    (boundaryPoleCubicSeventhResidual_closed_contDiffOn_five hc hc1).mono (fun _ h => h.1.1)
  have hg : ContDiffOn ℝ 5 G S := ((hp.of_le (by simp)).const_smul (criticality c)⁻¹).add hr
  have hj (i : Fin 6) := hk.exists_bound_of_continuousOn
    (hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast (show i.val ≤ 5 by omega) :
      (i.val : ℕ∞ω) ≤ 5) hs)
  choose B hB using hj
  let C := (∑ i, |B i|)+1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro v S' F
  have he : EqOn F G S := by
    intro q hq
    have hh := separatedPrincipal_identity hc hc1 hd v q hq.1.1
      (separatedAngle_nonzero ha hb hq.2)
    change criticality c * F q = P q + criticality c * R q at hh
    change F q = (criticality c)⁻¹ * P q + R q
    field_simp
    linarith
  refine ⟨hg.congr he,?_⟩
  intro q hq j hj
  rw [iteratedFDerivWithin_congr he hq]
  let i : Fin 6 := ⟨j,by omega⟩
  exact (hB i q hq).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun l => |B l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right one_pos.le)))

/-- Joint derivatives of the other boundary sources on one closed
half-disk. The radius only depends on the angular separation. -/
theorem fixedAnnulus_separated_disk_jets {c a b : ℝ}
    (hc : 1/2 ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (ha : 0 < a) (hb : b < 2*Real.pi) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ {J : Type} [Fintype J] (θ : AddCircle (2*Real.pi)) (v : J → AddCircle (2*Real.pi))
        (ψ z : J → ℝ), (∀ j, v j+(ψ j : AddCircle (2*Real.pi)) = θ) →
        (∀ j, ψ j ∈ Icc a b) →
      let S := Metric.closedBall (0:ℝ × ℝ) ρ ∩ {q | 0 ≤ q.1}
      let F := nativeSeparatedBoundarySum (c := c) θ v z
      ContDiffOn ℝ 5 F S ∧ ∀ q ∈ S, ∀ i ≤ 5,
        ‖iteratedFDerivWithin ℝ i F S q‖ ≤ C*(∑ j, |z j|) := by
  let ρ := min 1 (min (a/2) ((2*Real.pi-b)/2))
  have hρ : 0 < ρ := by unfold ρ; have := sub_pos.mpr hb; positivity
  let l := min (a/2) (Real.pi/2)
  let u := max ((2*Real.pi+b)/2) Real.pi
  have hl : 0 < l := by unfold l; positivity
  have hlu : l < u := (min_le_right _ _).trans_lt
    ((by linarith [Real.pi_pos] : Real.pi/2 < Real.pi).trans_le (le_max_right _ _))
  have hu : u < 2*Real.pi := max_lt (by linarith) (by linarith [Real.pi_pos])
  obtain ⟨C,hC,hpole⟩ := fixedAnnulus_separated_rectangle_jets hc hc1 hd hl hlu hu
  refine ⟨ρ,C,hρ,hC,?_⟩
  intro J _ θ v ψ z hphase hsep S F
  let P : J → ℝ × ℝ → ℝ := fun j u => boundaryCylinderPolePullback c (v j)
    (Real.artanh c+u.1) (ψ j+u.2)
  have hval (u : ℝ × ℝ) (hu : 0 ≤ u.1) : nativeSeparatedBoundarySum (c := c) θ v z u =
      ∑ j, z j*P j u := by
    rw [nativeSeparatedBoundarySum,dite_eq_left hu]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [P]
    congr 1
    rw [boundaryCylinderPolePullback, dite_eq_left (show Real.artanh c ≤ Real.artanh c+u.1 by linarith)]
    congr 1
    apply Prod.ext
    · exact Subtype.ext rfl
    · change θ+(u.2 : AddCircle (2*Real.pi)) = v j+((ψ j+u.2 : ℝ) : AddCircle (2*Real.pi))
      rw [AddCircle.coe_add,← add_assoc,hphase]
  let U := Icc (0:ℝ) 1 ×ˢ Icc l u
  let t := fun j => ((0:ℝ),ψ j)
  let Q := fun j (x : ℝ × ℝ) => boundaryCylinderPolePullback c (v j) (Real.artanh c+x.1) x.2
  have hs : UniqueDiffOn ℝ S := nativeClosedHalfDisk_uniqueDiffOn hρ
  have hU : UniqueDiffOn ℝ U := (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hlu)
  have hm (j : J) : MapsTo (fun x => t j+x) S U := by
    intro x hx
    have hn : ‖x‖ ≤ ρ := by simpa [Metric.mem_closedBall] using hx.1
    have h1 : x.1 ≤ ‖x‖ := (le_abs_self _).trans (by simpa using norm_fst_le x)
    have h2 : |x.2| ≤ ρ := (show |x.2| ≤ ‖x‖ by simpa using norm_snd_le x).trans hn
    have hr := le_min_iff.mp (show ρ ≤ min (a/2) ((2*Real.pi-b)/2) from min_le_right _ _)
    have hr1 : ρ ≤ 1 := min_le_left _ _
    simp only [t,U,mem_prod,Prod.fst_add,Prod.snd_add,zero_add,mem_Icc]
    exact ⟨⟨hx.2,h1.trans (hn.trans hr1)⟩, (min_le_left _ _).trans
      (by linarith [(hsep j).1,(abs_le.mp h2).1,hr.1]),
      le_trans (by linarith [(hsep j).2,(abs_le.mp h2).2,hr.2]) (le_max_left _ _)⟩
  have htrans (j : J) : P j = fun x => Q j (t j+x) := by
    funext x
    simp [P,Q,t]
  have hP (j : J) : ContDiffOn ℝ 5 (P j) S := by
    rw [htrans]
    exact (hpole (v j)).1.comp (contDiffOn_const.add contDiffOn_id) (hm j)
  let G := fun j (x : ℝ × ℝ) => z j • P j x
  have hG (j : J) : ContDiffOn ℝ 5 (G j) S := (hP j).const_smul (z j)
  have he : EqOn F (fun x => ∑ j, G j x) S := fun x hx => hval x hx.2
  refine ⟨(ContDiffOn.sum (fun j _ => hG j)).congr he,?_⟩
  intro x hx i hi
  have hi' : (i:ℕ∞ω) ≤ 5 := by exact_mod_cast hi
  rw [iteratedFDerivWithin_congr he hx,iteratedFDerivWithin_fun_sum_apply hs hx
    (fun j _ => ((hG j).of_le hi') x hx),Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have hj : ‖iteratedFDerivWithin ℝ i (P j) S x‖ ≤ C := by
    let V := (fun y => t j+y) ⁻¹' U
    have hv : UniqueDiffOn ℝ V := (uniqueDiffOn_translation_iff U (t j)).mpr hU
    have hq : ContDiffOn ℝ 5 (Q j) U := (hpole (v j)).1
    have ht : ContDiffOn ℝ 5 (fun y => Q j (t j+y)) V :=
      hq.comp (contDiffOn_const.add contDiffOn_id) (mapsTo_preimage _ _)
    have hsub : S ⊆ V := fun _ h => hm j h
    rw [htrans,iteratedFDerivWithin_subset hsub hs hv (ht.of_le hi') hx]
    unfold V
    rw [iteratedFDerivWithin_translation]
    exact (hpole (v j)).2 _ (hm j hx) i hi
  change ‖iteratedFDerivWithin ℝ i (z j • P j) S x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply (((hP j).of_le hi') x hx) hs hx,
    norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)


end SteklovLean.Realization.Finite
