module

public import SteklovLean.Realization.Finite.InteriorBoundaryStripJets
public import SteklovLean.Realization.Finite.NativeFiniteBoundaryQuadratic
public import SteklovLean.Realization.Finite.ScaledHolderTranslation

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Uniform joint jets for the literal finite interior field. The constant
does not depend on the number of poles or on their angular lifts. -/
theorem nativeInteriorBoundarySum_far_strip_jets (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, (1/2:ℝ) ≤ c → c < 1 →
      ∀ {I : Type} [Fintype I] (θ : AddCircle (2*Real.pi))
        (p : I → InteriorCylinderPole c) (z : I → ℝ),
        (∀ i, Real.artanh c+1 ≤ ((p i).1.1 : ℝ)) →
      let S := Icc (0:ℝ) (1/2) ×ˢ (univ : Set ℝ)
      let F := nativeInteriorBoundarySum (c := c) θ p z
      ContDiffOn ℝ k F S ∧ ∀ x ∈ S, ∀ j ≤ k,
        ‖iteratedFDerivWithin ℝ j F S x‖ ≤
          C*(∑ i, |z i| * Real.exp (-(((p i).1.1 : ℝ)-Real.artanh c))) := by
  choose B hB hbound using interiorCylinderPolePullback_far_strip_jets
  let C := (∑ j ∈ Finset.range (k+1), B j)+1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ => (hB j).le) one_pos
  refine ⟨C,hC,?_⟩
  intro c hc hc1 I _ θ p z hfar S F
  let ψ : I → ℝ := fun i => Real.Angle.toReal (θ-(p i).1.2)
  let P : I → ℝ × ℝ → ℝ := fun i u => interiorCylinderPolePullback c (p i)
    (Real.artanh c+u.1) (ψ i+u.2)
  have hphase (i : I) : (p i).1.2+(ψ i : AddCircle (2*Real.pi)) = θ := by
    have he : ((Real.Angle.toReal ((θ : Real.Angle)-((p i).1.2 : Real.Angle)) : ℝ) : AddCircle (2*Real.pi)) = θ-(p i).1.2 := Real.Angle.coe_toReal _
    dsimp [ψ]
    rw [he]
    abel
  have hval (u : ℝ × ℝ) (hu : 0 ≤ u.1) : nativeInteriorBoundarySum (c := c) θ p z u =
      ∑ i, z i*P i u := by
    rw [nativeInteriorBoundarySum,dite_eq_left hu]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [P]
    congr 1
    rw [interiorCylinderPolePullback,dite_eq_left (show Real.artanh c ≤ Real.artanh c+u.1 by linarith)]
    congr 1
    apply Prod.ext
    · exact Subtype.ext rfl
    · change θ+(u.2 : AddCircle (2*Real.pi)) = (p i).1.2+((ψ i+u.2 : ℝ) : AddCircle (2*Real.pi))
      rw [AddCircle.coe_add,← add_assoc,hphase]
  let U := Icc (Real.artanh c) (Real.artanh c+1/2) ×ˢ (univ : Set ℝ)
  let v := fun i => (Real.artanh c,ψ i)
  let Q := fun i (x : ℝ × ℝ) => interiorCylinderPolePullback c (p i) x.1 x.2
  have he (i : I) : S = (fun x => v i+x) ⁻¹' U := by
    ext x
    simp [S,U,v]
  have hP (i : I) : ContDiffOn ℝ k (P i) S := by
    have hq : ContDiffOn ℝ k (Q i) U := (hbound k c hc hc1 (p i) (hfar i)).1
    have hm : MapsTo (fun x => v i+x) S U := by rw [he i]; exact mapsTo_preimage _ _
    exact hq.comp (contDiffOn_const.add contDiffOn_id) hm
  let G := fun i (x : ℝ × ℝ) => z i • P i x
  have hG (i : I) : ContDiffOn ℝ k (G i) S := (show ContDiffOn ℝ k (fun _ : ℝ × ℝ => z i) S from contDiffOn_const).smul (hP i)
  have hEq : EqOn F (fun x => ∑ i, G i x) S := fun x hx => hval x hx.1.1
  have hu : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1/2)).prod uniqueDiffOn_univ
  refine ⟨(ContDiffOn.sum (fun i _ => hG i)).congr hEq,?_⟩
  intro x hx j hj
  have hj' : (j:ℕ∞ω) ≤ k := by exact_mod_cast hj
  rw [iteratedFDerivWithin_congr hEq hx,iteratedFDerivWithin_fun_sum_apply hu hx
    (fun i _ => ((hG i).of_le hj') x hx),Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hCj : B j ≤ C :=
    (Finset.single_le_sum (f := B) (fun l _ => (hB l).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_right one_pos.le)
  have hxi : v i+x ∈ U := by rw [he i] at hx; exact hx
  have hPi : ‖iteratedFDerivWithin ℝ j (P i) S x‖ ≤
      B j * Real.exp (-(((p i).1.1 : ℝ)-Real.artanh c)) := by
    change ‖iteratedFDerivWithin ℝ j (fun y => Q i (v i+y)) S x‖ ≤ _
    rw [he i,iteratedFDerivWithin_translation]
    exact (hbound j c hc hc1 (p i) (hfar i)).2 _ hxi
  change ‖iteratedFDerivWithin ℝ j (z i • P i) S x‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply (((hP i).of_le hj') x hx) hu hx,
    norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hPi.trans
    (mul_le_mul_of_nonneg_right hCj (Real.exp_pos _).le)) (abs_nonneg _)).trans_eq (by ring)


end SteklovLean.Realization.Finite
