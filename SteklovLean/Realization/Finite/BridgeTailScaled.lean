module

public import SteklovLean.Realization.Finite.BridgeForceCat
public import SteklovLean.Realization.Finite.BridgeTailJets

@[expose] public section

/-!
# The tail curvature at unit scale

The tail over the ring of radius `R`, divided by `R`, with `q = a/R`: the middle graph `R b`,
the catenoid tail `q arcosh(|y|/q)`, the angular correction `R q r𝔞(φ)` at a half centre, and the
error `R q² w`.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
set_option maxHeartbeats 1000000

/-- Data of a tail at unit scale; `b` and `w` have bounded norm on the closed unit ring. -/
structure TailData (half : Bool) (α M : ℝ) where
  R : ℝ
  q : ℝ
  σ : ℝ
  b : ℂ → ℝ
  w : ℂ → ℝ
  R_pos : 0 < R
  R_le : R ≤ 1
  q_pos : 0 < q
  q_le : q ≤ 1/8
  sign : σ^2 = 1
  mem_b : MemScaledHolder (matchingRing half 1) 4 α 1 b
  norm_b : scaledHolderNorm (matchingRing half 1) 4 α 1 b ≤ M
  mem_w : MemScaledHolder (matchingRing half 1) 4 α 1 w
  norm_w : scaledHolderNorm (matchingRing half 1) 4 α 1 w ≤ M

/-- The angular correction, which is present only at a half centre. -/
def corr (half : Bool) (z : ℂ) : ℝ := if half then angular z else 0

/-- The logarithmic factor. -/
def lg (q : ℝ) : ℝ := 1+Real.log q⁻¹

namespace TailData
variable {half : Bool} {α M : ℝ}

/-- The tail divided by the scale. -/
def height (d : TailData half α M) (z : ℂ) : ℝ :=
  d.R*d.b z+d.σ*(d.q*(Real.log d.q⁻¹+catLog d.q z)+d.R*d.q*corr half z)+d.R*d.q^2*d.w z
end TailData

/-- The scaled graph operator at a full or a half centre. -/
def op (half : Bool) (R : ℝ) (z : ℂ) (v : J) : ℝ :=
  if half then halfOp R z.re z.im v else v.E

/-- The scaled normalized curvature. -/
def curv (half : Bool) (R : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  R*op half R z (jetOf f z)/Real.sqrt (jetOf f z).D

theorem lg_bounds {q : ℝ} (h : 0 < q) (h1 : q ≤ 1/8) : 1 ≤ lg q ∧ q*lg q ≤ 2 := by
  have h₁ : 1 ≤ q⁻¹ := (one_le_inv₀ h).mpr (by linarith)
  have h₂ := Real.log_le_self (inv_pos.mpr h).le
  refine ⟨by unfold lg; linarith [Real.log_nonneg h₁],?_⟩
  have := mul_le_mul_of_nonneg_left h₂ h.le
  rw [mul_inv_cancel₀ h.ne'] at this
  unfold lg; nlinarith

section smooth
variable {q : ℝ} {z : ℂ}

theorem ring_ne {half : Bool} (hz : z ∈ matchingRing half 1) : 0 < ‖z‖ :=
  one_pos.trans_le (matching_norm hz).1

theorem root_smooth {half : Bool} (hq : q ∈ Icc (0:ℝ) (1/8)) (hz : z ∈ matchingRing half 1) :
    ContDiffAt ℝ 5 (fun p : ℝ × ℂ => ‖p.2‖) (q,z) ∧
    ContDiffAt ℝ 5 (fun p : ℝ × ℂ => Real.sqrt (‖p.2‖^2-p.1^2)) (q,z) ∧
    0 < Real.sqrt (‖z‖^2-q^2) := by
  have hn := ring_ne hz
  have h1 := (matching_norm hz).1
  have hp : 0 < ‖z‖^2-q^2 := by nlinarith [hq.1,hq.2]
  have m : ContDiffAt ℝ 5 (fun p : ℝ × ℂ => ‖p.2‖) (q,z) :=
    contDiffAt_snd.norm ℝ (norm_pos_iff.mp hn)
  exact ⟨m,((m.pow 2).sub (contDiffAt_fst.pow 2)).sqrt hp.ne',Real.sqrt_pos.mpr hp⟩

theorem catLog_smooth {half : Bool} (hq : q ∈ Icc (0:ℝ) (1/8)) (hz : z ∈ matchingRing half 1) :
    ContDiffAt ℝ 5 (fun p : ℝ × ℂ => catLog p.1 p.2) (q,z) := by
  obtain ⟨m,r,p⟩ := root_smooth hq hz
  exact (m.add r).log (add_pos (ring_ne hz) p).ne'

theorem angular_smooth (hz : z ∈ matchingRing true 1) :
    ContDiffAt ℝ 5 (fun p : ℝ × ℂ => angular p.2) (q,z) := by
  have hs : z ∈ Complex.slitPlane := by
    rcases (show 0 ≤ z.re from hz.2).lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr fun hi => ?_
      have : z = 0 := Complex.ext h.symm hi
      have := ring_ne hz
      simp_all
  have l : ContDiffAt ℝ 5 Complex.log z :=
    ((Complex.contDiffAt_log hs (n := 5)).restrict_scalars ℝ)
  have a : ContDiffAt ℝ 5 Complex.arg z := by
    have := Complex.imCLM.contDiff.contDiffAt.comp z l
    exact this.congr_of_eventuallyEq (.of_forall fun y => by simp [Complex.log_im])
  have re : ContDiffAt ℝ 5 (fun y : ℂ => y.re) z := Complex.reCLM.contDiff.contDiffAt
  have im : ContDiffAt ℝ 5 (fun y : ℂ => y.im) z := Complex.imCLM.contDiff.contDiffAt
  have := (re.neg).sub (a.mul im)
  have h : ContDiffAt ℝ 5 angular z :=
    this.congr_of_eventuallyEq (.of_forall fun y => angular_eq y)
  exact h.comp (q,z) contDiffAt_snd

/-- The factor left by the cancellation in `angular_cancel`. -/
def rest (q : ℝ) (z : ℂ) : ℝ :=
  2*z.re*((‖z‖^2)⁻¹*(psi q z*(1+Real.sqrt (‖z‖^2-q^2)*‖z‖⁻¹)⁻¹))

theorem rest_smooth {half : Bool} (hq : q ∈ Icc (0:ℝ) (1/8)) (hz : z ∈ matchingRing half 1) :
    ContDiffAt ℝ 5 (fun p : ℝ × ℂ => rest p.1 p.2) (q,z) := by
  obtain ⟨m,r,p⟩ := root_smooth hq hz
  have hn := ring_ne hz
  have re : ContDiffAt ℝ 5 (fun p : ℝ × ℂ => p.2.re) (q,z) :=
    (Complex.reCLM.contDiff.contDiffAt).comp (q,z) contDiffAt_snd
  have hp : ContDiffAt ℝ 5 (fun p : ℝ × ℂ => psi p.1 p.2) (q,z) := by
    refine ContDiffAt.inv ?_ ?_
    · refine ContDiffAt.mul ?_ r
      exact (m.pow 2).sqrt (by positivity)
    · exact (mul_pos (Real.sqrt_pos.mpr (by positivity)) p).ne'
  refine (contDiffAt_const.mul re).mul (((m.pow 2).inv (by positivity)).mul
    (hp.mul ((contDiffAt_const.add (r.mul (m.inv hn.ne'))).inv ?_)))
  change 1+Real.sqrt (‖z‖^2-q^2)*‖z‖⁻¹ ≠ 0
  positivity
end smooth

/-- Uniform jets of a smooth one-parameter family on the unit ring. -/
theorem family_ring {ι : Type*} (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) {f : ℝ → ℂ → ℝ}
    (hf : ∀ q ∈ Icc (0:ℝ) (1/8), ∀ z ∈ matchingRing half 1,
      ContDiffAt ℝ 5 (fun p : ℝ × ℂ => f p.1 p.2) (q,z)) {q : ι → ℝ}
    (hq : ∀ i, q i ∈ Icc (0:ℝ) (1/8)) :
    BdJ (fun _ : ι => ringT half) α (fun i z => jetOf (f (q i)) z) ∧
    Bd (fun _ : ι => ringT half) α (fun i z => f (q i) z) ∧
    ∀ i, ∀ z ∈ ringT half, ContDiffAt ℝ 4 (f (q i)) z := by
  obtain ⟨C,_,h⟩ := matching_ring_norm half isCompact_Icc (fun p : ℝ × ℂ => f p.1 p.2) ha ha1 hf
  exact ring_jets half (fun i => (h _ (hq i)).1) (fun i => (h _ (hq i)).2)

theorem jetOf_const_add (c : ℝ) (f : ℂ → ℝ) (z : ℂ) :
    jetOf (fun x => c+f x) z = {jetOf f z with o := c+f z} := by
  have e : fderiv ℝ (fun x => c+f x) = fderiv ℝ f := by
    funext y; exact fderiv_const_add c
  simp only [jetOf,e]

theorem bd_coord {ι : Type*} (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (L : ℂ →L[ℝ] ℝ) :
    Bd (fun _ : ι => ringT half) α (fun _ z => L z) :=
  (family_ring (f := fun _ z => L z) half ha ha1 (fun q _ z _ =>
    L.contDiff.contDiffAt.comp (q,z) contDiffAt_snd) (q := fun _ => 0)
    (fun _ => ⟨le_rfl,by norm_num⟩)).2.1

/-- Item (3) at unit scale: the curvature of the tail is bounded by that of the middle graph
plus `R² q (1+log (1/q)) (R+q)`. -/
theorem scaled_tail (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : TailData half α M, ∀ δ : ℝ,
      (∀ u ∈ ringT half, |curv half d.R (fun z => d.R*d.b z) u| ≤ δ ∧ ∀ v ∈ ringT half,
        |curv half d.R (fun z => d.R*d.b z) u-curv half d.R (fun z => d.R*d.b z) v| ≤
          δ*dist u v^α) →
      ∀ u ∈ ringT half, |curv half d.R d.height u| ≤
          C*(d.R*(d.R*d.q*lg d.q)*(d.R+d.q)+δ) ∧ ∀ v ∈ ringT half,
        |curv half d.R d.height u-curv half d.R d.height v| ≤
          C*(d.R*(d.R*d.q*lg d.q)*(d.R+d.q)+δ)*dist u v^α := by
  let ι := TailData half α M
  let T := fun _ : ι => ringT half
  have hqI (i : ι) : i.q ∈ Icc (0:ℝ) (1/8) := ⟨i.q_pos.le,i.q_le⟩
  have hR : Bd T α fun i _ => i.R := Bd.param (C := 1) fun i => by
    rw [abs_of_pos i.R_pos]; exact i.R_le
  have hq : Bd T α fun i _ => i.q := Bd.param (C := 1) fun i => by
    rw [abs_of_pos i.q_pos]; linarith [i.q_le]
  have hσ : Bd T α fun i _ => i.σ := Bd.param (C := 1) fun i => by
    rw [abs_le]; constructor <;> nlinarith [i.sign]
  have hm : Bd T α fun i _ => i.q*lg i.q := Bd.param (C := 2) fun i => by
    have := lg_bounds i.q_pos i.q_le
    rw [abs_of_nonneg (mul_nonneg i.q_pos.le (by linarith))]; exact this.2
  have hl (i : ι) : 1 ≤ lg i.q := (lg_bounds i.q_pos i.q_le).1
  obtain ⟨jb,ob,sb⟩ := ring_jets half (fun i : ι => i.mem_b) (fun i => i.norm_b)
  obtain ⟨jw,ow,sw⟩ := ring_jets half (fun i : ι => i.mem_w) (fun i => i.norm_w)
  obtain ⟨jc,oc,sc⟩ := family_ring half ha ha1 (f := catLog)
    (fun q h z hz => catLog_smooth h hz) hqI
  obtain ⟨je,oe,_⟩ := family_ring half ha ha1 (f := rest)
    (fun q h z hz => rest_smooth h hz) hqI
  obtain ⟨jv,ov,sv⟩ := family_ring half ha ha1 (f := fun _ => corr half)
    (fun q h z hz => by
      cases half
      · exact contDiffAt_const
      · exact angular_smooth hz) hqI
  let b := fun (i : ι) z => jetOf i.b z
  let z := fun (i : ι) u => J.comb i.σ (jetOf (corr half) u) i.q (jetOf i.w u)
  let A := fun (i : ι) x => Real.log i.q⁻¹+catLog i.q x
  let y := fun (i : ι) u => J.sc i.σ (jetOf (A i) u)
  have hz : BdJ T α z := .comb hσ hq jv jw
  have hzo : Bd T α fun i u => (z i u).o := (hσ.mul ov).add (hq.mul ow)
  have jA : BdJ T α fun i u => jetOf (A i) u := by
    simp only [A,jetOf_const_add]
    exact ⟨jc.p,jc.s,jc.A,jc.B,jc.C⟩
  have hy : BdJ T α y := .sc hσ jA
  have min (i : ι) (u) (hu : u ∈ T i) : (J.sc i.q (y i u)).E = 0 := by
    have h1 : i.q < ‖u‖ := by linarith [i.q_le,hu.1]
    have := catLog_minimal i.q_pos h1 i.σ i.sign
    simp only [y,A,jetOf_const_add]
    exact this
  have height (i : ι) (u) (hu : u ∈ T i) :
      jetOf i.height u = tail i.R i.q (b i u) (z i u) (y i u) := by
    have cA : ContDiffAt ℝ 4 (A i) u := contDiffAt_const.add (sc i u hu)
    have t (f : ℂ → ℝ) (h : ContDiffAt ℝ 4 f u) : ContDiffAt ℝ 2 f u := h.of_le (by norm_num)
    have z₁ := jetOf_comb (t _ (sv i u hu)) (t _ (sw i u hu)) i.σ i.q
    have cz : ContDiffAt ℝ 4 (fun x => i.σ*corr half x+i.q*i.w x) u :=
      (contDiffAt_const.mul (sv i u hu)).add (contDiffAt_const.mul (sw i u hu))
    have z₂ := jetOf_comb (t _ (sb i u hu)) (t _ cz) 1 i.q
    have cx : ContDiffAt ℝ 4 (fun x => 1*i.b x+i.q*(i.σ*corr half x+i.q*i.w x)) u :=
      (contDiffAt_const.mul (sb i u hu)).add (contDiffAt_const.mul cz)
    have y₁ := jetOf_comb (t _ cA) (contDiffAt_const (c := (0:ℝ))) i.σ 0
    have cy : ContDiffAt ℝ 4 (fun x => i.σ*A i x+0*(0:ℝ)) u :=
      (contDiffAt_const.mul cA).add contDiffAt_const
    have all := jetOf_comb (t _ cx) (t _ cy) i.R i.q
    have e0 : jetOf (fun _ => (0:ℝ)) u = J.zero := by simp [jetOf,J.zero]
    rw [z₂,z₁,y₁,e0] at all
    refine Eq.trans (congrArg (fun f => jetOf f u) ?_) all
    funext x
    simp only [TailData.height,A]; ring
  have middle (i : ι) (u) (hu : u ∈ T i) :
      jetOf (fun x => i.R*i.b x) u = J.sc i.R (b i u) := by
    have := jetOf_comb ((sb i u hu).of_le (by norm_num)) (contDiffAt_const (c := (0:ℝ))) i.R 0
    have e0 : jetOf (fun _ => (0:ℝ)) u = J.zero := by simp [jetOf,J.zero]
    rw [e0] at this
    simp only [mul_zero,add_zero] at this
    exact this
  have key : ∃ G H : ι → ℂ → ℝ, Bd T α G ∧ Bd T α H ∧ ∀ i, ∀ u ∈ T i,
      op half i.R u (tail i.R i.q (b i u) (z i u) (y i u))-op half i.R u (J.sc i.R (b i u)) =
        i.R*i.q*lg i.q*(i.R*G i u+i.q*H i u) := by
    have hμ : Bd T α fun i _ => (lg i.q)⁻¹ := Bd.param (C := 1) fun i => by
      have := hl i
      rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ this
    cases half
    · obtain ⟨G,H,hG,hH,h⟩ := operator_difference hR hq jb hz hy min
      have hw := jw.lap
      refine ⟨fun i u => (lg i.q)⁻¹*G i u,
        fun i u => (lg i.q)⁻¹*(H i u+(jetOf i.w u).lap),hμ.mul hG,hμ.mul (hH.add hw),?_⟩
      intro i u hu
      have := h i u hu
      have l0 : lg i.q*(lg i.q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith [hl i])
      have lz : (z i u).lap = i.q*(jetOf i.w u).lap := by
        have e0 : jetOf (corr false) u = J.zero := by
          have : corr false = fun _ => 0 := by funext x; simp [corr]
          rw [this]; simp [jetOf,J.zero]
        simp only [z,J.lap_comb,e0]
        simp [J.lap,J.zero]
      rw [lz] at this
      simp only [op,Bool.false_eq_true,ite_false]
      rw [this]
      linear_combination -(i.R*i.q*(i.R*G i u+i.q*(H i u+(jetOf i.w u).lap)))*l0
    · have hw := jw.lap
      have e0 : Bd T α fun i u => i.σ*(i.q*rest i.q u)+(jetOf i.w u).lap :=
        (hσ.mul (hq.mul oe)).add hw
      have eyo : Bd T α fun i u => i.σ*(1-(lg i.q)⁻¹+(lg i.q)⁻¹*catLog i.q u) :=
        hσ.mul (((Bd.const 1).sub hμ).add (hμ.mul oc))
      refine half_operator_difference (l := fun i : ι => lg i.q) hR hq hl hm
        (bd_coord true ha ha1 Complex.reCLM) (bd_coord true ha ha1 Complex.imCLM) jb hz hy ob hzo
        eyo ?_ e0 ?_ min
      · intro i u hu
        have l0 : lg i.q*(lg i.q)⁻¹ = 1 := mul_inv_cancel₀ (by linarith [hl i])
        have : (y i u).o = i.σ*(Real.log i.q⁻¹+catLog i.q u) := by
          simp [y,A,J.sc,J.comb,jetOf]
        rw [this,show Real.log i.q⁻¹ = lg i.q-1 by unfold lg; ring]
        linear_combination i.σ*(1-catLog i.q u)*l0
      · intro i u hu
        have h1 : i.q < ‖u‖ := by linarith [i.q_le,hu.1]
        have c := angular_cancel i.q_pos (hu.2.2 rfl) h1
        have p1 : (y i u).p = i.σ*(jetOf (catLog i.q) u).p := by
          simp only [y,A,jetOf_const_add]; simp [J.sc,J.comb]
        have cr : corr true = angular := by funext x; simp [corr]
        simp only [z,J.lap_comb,cr]
        rw [p1]
        unfold rest
        linear_combination i.σ*c
  obtain ⟨G,H,hG,hH,h⟩ := key
  obtain ⟨C,hC,fin⟩ := normalized_curvature (R := fun i : ι => i.R) (q := fun i => i.q)
    (s := fun i => i.R*i.q*lg i.q) (fun i => i.R_pos.le) (fun i => i.q_pos.le)
    (fun i => mul_nonneg (mul_nonneg i.R_pos.le i.q_pos.le) (by linarith [hl i]))
    (BdJ.sc hR jb) (BdJ.comb hR hq (BdJ.comb (.const 1) hq jb hz) hy) hG hH h
  refine ⟨C,hC,fun d δ hδ u hu => ?_⟩
  have e₁ (u) (hu : u ∈ ringT half) : curv half d.R d.height u =
      d.R*op half d.R u (tail d.R d.q (b d u) (z d u) (y d u))/
        Real.sqrt (tail d.R d.q (b d u) (z d u) (y d u)).D := by
    unfold curv; rw [height d u hu]
  have e₂ (u) (hu : u ∈ ringT half) : curv half d.R (fun z => d.R*d.b z) u =
      d.R*op half d.R u (J.sc d.R (b d u))/Real.sqrt (J.sc d.R (b d u)).D := by
    unfold curv; rw [middle d u hu]
  obtain ⟨r₁,r₂⟩ := fin d δ (fun u hu => by
    refine ⟨by rw [← e₂ u hu]; exact (hδ u hu).1,fun v hv => ?_⟩
    rw [← e₂ u hu,← e₂ v hv]; exact (hδ u hu).2 v hv) u hu
  refine ⟨by rw [e₁ u hu]; exact r₁,fun v hv => ?_⟩
  rw [e₁ u hu,e₁ v hv]; exact r₂ v hv

end SteklovLean.Realization.Finite.BridgeTail
