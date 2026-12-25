module

public import SteklovLean.Realization.Finite.ArticleForcedFullImmersion

@[expose] public section

/-! The two moving cuts of the forced full core and its parametrization
by a closed cylinder. All angular maps live on the quotient. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b c ρ d : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b|+|c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ) (hd : |d| = 1)

open Classical in
def fullCut (χ : ℝ → ℝ) (a k b c d r : ℝ) (φ : Real.Angle) :=
  if h : ∃ t : ℝ, 0 ≤ d*t ∧ fullRadius χ a k b c (t,φ) = r then h.choose else 0

include hc he hs hn hm ha hk hb hr hd in
theorem fullCut_spec (φ : Real.Angle) :
    let s := fullCut χ a k b c d ρ φ
    1 < d*s ∧ fullRadius χ a k b c (s,φ) = ρ ∧
      ∀ t, 0 ≤ d*t → fullRadius χ a k b c (t,φ) = ρ → t = s := by
  induction φ using Real.Angle.induction_on with
  | h φ =>
    obtain ⟨s,h1,h2,_,hu,_⟩ := forced_inverse (half := false) (φ := φ)
      hc he hs hn hm ha hk hb (by simp) hr hd
    have H : ∃ t : ℝ, 0 ≤ d*t ∧ fullRadius χ a k b c (t,φ) = ρ :=
      ⟨s,by linarith,(fullRadius_coe _ _ _ _ _ _ _).trans h2⟩
    have e : fullCut χ a k b c d ρ φ = s := by
      rw [fullCut,dite_eq_left H]
      exact hu _ H.choose_spec.1 ((fullRadius_coe _ _ _ _ _ _ _).symm.trans H.choose_spec.2)
    simp only [e,fullRadius_coe]
    exact ⟨h1,h2,hu⟩

include hc he hs hn hm ha hk hb in
theorem full_radius_error (s : ℝ) (φ : Real.Angle) :
    |fullRadius χ a k b c (s,φ)-a*Real.cosh s| ≤ a/2 := by
  induction φ using Real.Angle.induction_on with
  | h φ =>
    rw [fullRadius_coe]
    exact full_deviation hc he hs hn hm ha hk hb s φ

include hc he hs hn hm ha hk hb hr hd in
theorem fullCut_joint {T : Type} [TopologicalSpace T] (r : T → ℝ) (φ : T → Real.Angle)
    (hrr : Continuous r) (hφ : Continuous φ)
    (hwindow : ∀ x, r x ∈ Icc ρ (4*ρ)) :
    Continuous (fun x => fullCut χ a k b c d (r x) (φ x)) := by
  let s := fun x => fullCut χ a k b c d (r x) (φ x)
  let U := (4*ρ+a/2)/a
  have spec (x : T) := fullCut_spec hc he hs hn hm ha hk hb (hr.trans (hwindow x).1) hd (φ x)
  have hbound (x : T) : s x ∈ Icc (-U) U := by
    have hdev := full_radius_error hc he hs hn hm ha hk hb (s x) (φ x)
    rw [show fullRadius χ a k b c (s x,φ x) = r x from (spec x).2.1] at hdev
    apply abs_le.mp
    have H := Real.sinh_lt_cosh |s x|
    rw [Real.cosh_abs] at H
    apply (le_div_iff₀ ha).mpr
    linarith [mul_le_mul_of_nonneg_left ((Real.self_le_sinh_iff.mpr (abs_nonneg _)).trans H.le)
      ha.le,(abs_le.mp hdev).1,(hwindow x).2]
  let f := fun x => (⟨s x,hbound x⟩ : Icc (-U) U)
  have hf : Continuous f := by
    apply continuous_of_isClosed_graph
    let g := fun z : T × Icc (-U) U => fullRadius χ a k b c (z.2.val,φ z.1)
    have hg : Continuous g := (fullRadius_continuous hc a k b c).comp
      ((continuous_subtype_val.comp continuous_snd).prodMk (hφ.comp continuous_fst))
    have hgraph : Function.graph f = {z : T × Icc (-U) U | 0 ≤ d*z.2.val} ∩
        {z | g z = r z.1} := by
      ext z
      rcases z with ⟨x,t⟩
      simp only [Function.mem_graph,mem_inter_iff,mem_ofPred_eq]
      constructor
      · intro h
        subst t
        exact ⟨le_trans zero_le_one (spec x).1.le,(spec x).2.1⟩
      · rintro ⟨h,e⟩
        exact Subtype.ext ((spec x).2.2 _ h e).symm
    rw [hgraph]
    exact (isClosed_le continuous_const (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd))).inter (isClosed_eq hg (hrr.comp continuous_fst))
  exact continuous_subtype_val.comp hf

include hc he hs hn hm ha hk hb hr hd in
theorem signed_cut_iff (φ : Real.Angle) (s : ℝ) (h : 0 ≤ d*s) :
    fullRadius χ a k b c (s,φ) ≤ ρ ↔ d*s ≤ d*fullCut χ a k b c d ρ φ := by
  let f := fun t => fullRadius χ a k b c (d*t,φ)
  let u := d*fullCut χ a k b c d ρ φ
  have hsq : d*d = 1 := by nlinarith [sq_abs d]
  have H : Continuous f := (fullRadius_continuous hc a k b c).comp
    ((continuous_const.mul continuous_id).prodMk continuous_const)
  have hu (t : ℝ) (ht : 0 ≤ t) (e : f t = ρ) : t = u := by
    have heq := (fullCut_spec hc he hs hn hm ha hk hb hr hd φ).2.2 (d*t)
      (by rwa [← mul_assoc,hsq,one_mul]) e
    unfold u
    rw [← heq,← mul_assoc,hsq,one_mul]
  have e : f (d*s) = fullRadius χ a k b c (s,φ) := by
    unfold f
    rw [← mul_assoc,hsq,one_mul]
  rw [← e]
  constructor
  · intro hv
    let t := d*s + ρ/a + 1
    have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
    have ht : d*s < t := by unfold t; linarith [div_pos hρ ha]
    have ht' : ρ ≤ f t := by
      have hle := (Real.self_le_sinh_iff.mpr (h.trans ht.le)).trans (Real.sinh_lt_cosh t).le
      have hcos : Real.cosh (d*t) = Real.cosh t := by
        rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd with H | H <;> simp [H]
      have hdev := (abs_le.mp (full_radius_error hc he hs hn hm ha hk hb (d*t) φ)).1
      rw [hcos] at hdev
      have ht1 : ρ + a ≤ a*t := by
        unfold t
        rw [mul_add,mul_add,mul_div_cancel₀ _ ha.ne']
        linarith [mul_nonneg ha.le h]
      unfold f
      linarith [mul_le_mul_of_nonneg_left hle ha.le]
    obtain ⟨v,hv',ev⟩ := intermediate_value_Icc ht.le H.continuousOn
      (show ρ ∈ Icc (f (d*s)) (f t) from ⟨hv,ht'⟩)
    exact hv'.1.trans_eq (hu v (h.trans hv'.1) ev)
  · intro hv
    by_contra! hbad
    have h0 : f 0 ≤ ρ := by
      have hdev := (abs_le.mp (full_radius_error hc he hs hn hm ha hk hb 0 φ)).2
      simp only [Real.cosh_zero,mul_one] at hdev
      unfold f
      rw [mul_zero]
      nlinarith [Real.one_le_cosh 1]
    obtain ⟨v,hv',ev⟩ := intermediate_value_Icc h H.continuousOn
      (show ρ ∈ Icc (f 0) (f (d*s)) from ⟨h0,hbad.le⟩)
    have heq := hu v hv'.1 ev
    have hvs := hv'.2.antisymm (hv.trans_eq heq.symm)
    rw [hvs] at ev
    exact hbad.ne ev.symm

include hc he hs hn hm ha hk hb hr in
theorem full_interval (φ : Real.Angle) :
    fullCut χ a k b c (-1) ρ φ < fullCut χ a k b c 1 ρ φ ∧
    ∀ s, fullRadius χ a k b c (s,φ) ≤ ρ ↔
      s ∈ Icc (fullCut χ a k b c (-1) ρ φ) (fullCut χ a k b c 1 ρ φ) := by
  have hl := (fullCut_spec hc he hs hn hm ha hk hb hr (d := -1) (by norm_num) φ).1
  have hu := (fullCut_spec hc he hs hn hm ha hk hb hr (d := 1) abs_one φ).1
  refine ⟨by linarith,fun s => ?_⟩
  rw [mem_Icc]
  rcases le_total 0 s with h | h
  · rw [signed_cut_iff hc he hs hn hm ha hk hb hr abs_one φ s (by simpa using h),
      one_mul,one_mul,and_iff_right (by linarith)]
  · rw [signed_cut_iff hc he hs hn hm ha hk hb hr (d := -1) (by norm_num) φ s
      (by linarith),and_iff_left (by linarith)]
    constructor <;> intro <;> linarith

abbrev fullCylinder := Icc (0:ℝ) 1 × Real.Angle

def fullLong (χ : ℝ → ℝ) (a k b c ρ : ℝ) (p : fullCylinder) :=
  fullCut χ a k b c (-1) ρ p.2 +
    p.1.val * (fullCut χ a k b c 1 ρ p.2 - fullCut χ a k b c (-1) ρ p.2)

include hc he hs hn hm ha hk hb hr

theorem fullLong_mem (p : fullCylinder) :
    fullRadius χ a k b c (fullLong χ a k b c ρ p,p.2) ≤ ρ := by
  obtain ⟨h,H⟩ := full_interval hc he hs hn hm ha hk hb hr p.2
  apply (H _).mpr
  unfold fullLong
  constructor <;> nlinarith [p.1.property.1,p.1.property.2]

def cylinderParam (p : fullCylinder) : fullDomain χ a k b c ρ :=
  ⟨(fullLong χ a k b c ρ p,p.2),fullLong_mem hc he hs hn hm ha hk hb hr p⟩

theorem cylinderParam_bijective :
    Function.Bijective (cylinderParam hc he hs hn hm ha hk hb hr) := by
  constructor
  · rintro ⟨u,φ⟩ ⟨v,ψ⟩ H
    have E : φ = ψ := congrArg (fun p : fullDomain χ a k b c ρ => p.val.2) H
    subst ψ
    have e := congrArg (fun p : fullDomain χ a k b c ρ => p.val.1) H
    change fullLong χ a k b c ρ (u,φ) = fullLong χ a k b c ρ (v,φ) at e
    simp only [fullLong,add_right_inj] at e
    have hp := (full_interval hc he hs hn hm ha hk hb hr φ).1
    exact Prod.ext (Subtype.ext (mul_right_cancel₀ (sub_pos.mpr hp).ne' e)) rfl
  · rintro ⟨⟨s,φ⟩,h⟩
    obtain ⟨hp,H⟩ := full_interval hc he hs hn hm ha hk hb hr φ
    obtain ⟨hl,hu⟩ := (H s).mp h
    let l := fullCut χ a k b c (-1) ρ φ
    let r := fullCut χ a k b c 1 ρ φ
    have hd : 0 < r-l := sub_pos.mpr hp
    have ht : (s-l)/(r-l) ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hl) hd.le, (div_le_iff₀ hd).mpr (by
        rw [one_mul]; exact sub_le_sub_right hu _)⟩
    refine ⟨(⟨_,ht⟩,φ),Subtype.ext (Prod.ext ?_ rfl)⟩
    change l + (s-l)/(r-l)*(r-l) = s
    rw [div_mul_cancel₀ _ hd.ne']
    ring

theorem cylinderParam_embedding :
    IsClosedEmbedding (cylinderParam hc he hs hn hm ha hk hb hr) := by
  let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have H (d : ℝ) (hd : |d| = 1) : Continuous (fullCut χ a k b c d ρ) :=
    fullCut_joint hc he hs hn hm ha hk hb hr hd (fun _ => ρ) id
      continuous_const continuous_id (fun _ => ⟨le_rfl,by linarith⟩)
  have hcont : Continuous (cylinderParam hc he hs hn hm ha hk hb hr) := by
    apply Continuous.subtype_mk
    exact ((H (-1) (by norm_num) |>.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (((H 1 abs_one).sub (H (-1) (by norm_num))).comp continuous_snd))).prodMk continuous_snd
  exact hcont.isClosedEmbedding (cylinderParam_bijective hc he hs hn hm ha hk hb hr).1

omit hc he hs hn hm ha hk hb hr

def fullCylinderMap (χ : ℝ → ℝ) (a k b c ρ : ℝ) (B : ℝ → ℝ → ℝ) (p : fullCylinder) :=
  fullPoint χ a k b c B (fullLong χ a k b c ρ p,p.2)

def fullRay (r : ℝ) (φ : Real.Angle) := (r * φ.cos,r * φ.sin)

theorem fullRay_square (r : ℝ) (φ : Real.Angle) :
    articlePregluingRadiusSq (fullRay r φ) = r^2 := by
  simp only [articlePregluingRadiusSq,fullRay,mul_pow,← mul_add,Real.Angle.cos_sq_add_sin_sq,mul_one]

theorem full_projection (χ : ℝ → ℝ) (a k b c : ℝ) (B : ℝ → ℝ → ℝ) (p : ℝ × Real.Angle) :
    articlePregluingVerticalGraphProjection (fullPoint χ a k b c B p) =
      fullRay (fullRadius χ a k b c p) p.2 := by
  rcases p with ⟨s,φ⟩
  induction φ using Real.Angle.induction_on with
  | h φ =>
    rw [fullRadius_coe]
    simp only [fullRay,Real.Angle.cos_coe,Real.Angle.sin_coe]
    obtain ⟨h0,h1⟩ := full_horizontal χ a k b c B (s,φ)
    exact Prod.ext h0 h1

variable (B : ℝ → ℝ → ℝ)
include hc he hs hn hm ha hk hb hr in
theorem fullCylinder_geometry (h : IsClosedEmbedding (fullCoreMap χ a k b c ρ B)) :
    IsClosedEmbedding (fullCylinderMap χ a k b c ρ B) ∧
    range (fullCylinderMap χ a k b c ρ B) = range (fullCoreMap χ a k b c ρ B) := by
  change IsClosedEmbedding (fullCoreMap χ a k b c ρ B ∘ cylinderParam hc he hs hn hm ha hk hb hr) ∧
    range (fullCoreMap χ a k b c ρ B ∘ cylinderParam hc he hs hn hm ha hk hb hr) = _
  exact ⟨h.comp (cylinderParam_embedding hc he hs hn hm ha hk hb hr),by
    rw [range_comp,(cylinderParam_bijective hc he hs hn hm ha hk hb hr).2.range_eq,image_univ]⟩

theorem fullCylinder_end (χ : ℝ → ℝ) (a k b c ρ d : ℝ)
    (u : Icc (0:ℝ) 1) (φ : Real.Angle)
    (hu : (u.val = 0 ∧ d = -1) ∨ (u.val = 1 ∧ d = 1)) :
    fullCylinderMap χ a k b c ρ B (u,φ) =
      fullPoint χ a k b c B (fullCut χ a k b c d ρ φ,φ) := by
  rcases hu with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> simp [fullCylinderMap,fullLong,h]

include hc he hs hn hm ha hk hb hr hd in
theorem fullCut_projection (φ : Real.Angle) :
    articlePregluingVerticalGraphProjection
      (fullPoint χ a k b c B (fullCut χ a k b c d ρ φ,φ)) = fullRay ρ φ := by
  rw [full_projection,(fullCut_spec hc he hs hn hm ha hk hb hr hd φ).2.1]

end SteklovLean.Realization.Finite.BridgeScale
