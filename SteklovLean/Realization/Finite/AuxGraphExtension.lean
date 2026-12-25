module

public import SteklovLean.Realization.Finite.AuxGraphRing

@[expose] public section

/-!
# Extension across a straight edge

A function of scaled class `C^{6,α}` on a half annulus extends to the full annulus with a
controlled scaled norm, by a weighted sum of reflections. With it the comparison of vertical and
auxiliary graphs holds for scalars given on the half annulus alone.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal ENNReal
namespace SteklovLean.Realization.Finite.AuxGraph
open ScaledHolder AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

def right : Set Plane := {x | 0 ≤ x.ofLp 0}
def left : Set Plane := {x | x.ofLp 0 ≤ 0}

theorem first_cont : Continuous fun x : Plane => x.ofLp 0 := by fun_prop

/-- Gluing two Taylor series along the edge. -/
theorem glue_series {n : ℕ} {U : Set Plane} {f g : Plane → ℝ}
    {p q : Plane → FormalMultilinearSeries ℝ Plane ℝ}
    (hf : HasFTaylorSeriesUpToOn n f p (U ∩ right)) (hg : HasFTaylorSeriesUpToOn n g q (U ∩ left))
    (h0 : ∀ x ∈ U, x.ofLp 0 = 0 → f x = g x)
    (h : ∀ x ∈ U, x.ofLp 0 = 0 → ∀ m : ℕ, (m:ℕ∞ω) ≤ n → p x m = q x m) :
    HasFTaylorSeriesUpToOn n (fun x => if 0 ≤ x.ofLp 0 then f x else g x)
      (fun x m => if 0 ≤ x.ofLp 0 then p x m else q x m) U := by
  have cover : U = (U ∩ right) ∪ (U ∩ left) := by
    rw [← inter_union_distrib_left]
    refine (inter_eq_left.mpr fun x _ => ?_).symm
    exact le_total 0 (x.ofLp 0)
  have onR (m : ℕ) : EqOn (fun x => if 0 ≤ x.ofLp 0 then p x m else q x m) (p · m) (U ∩ right) :=
    fun x hx => ite_eq_left hx.2
  have onL (m : ℕ) (hm : (m:ℕ∞ω) ≤ n) :
      EqOn (fun x => if 0 ≤ x.ofLp 0 then p x m else q x m) (q · m) (U ∩ left) := by
    intro x hx
    by_cases h' : 0 ≤ x.ofLp 0
    · dsimp only
      rw [ite_eq_left h',h x hx.1 (le_antisymm hx.2 h') m hm]
    · exact ite_eq_right h'
  have cR (x : Plane) (hx : x ∉ right) : x ∉ closure (U ∩ right) := fun h =>
    hx ((isClosed_le continuous_const first_cont).closure_subset_iff.mpr inter_subset_right h)
  have cL (x : Plane) (hx : x ∉ left) : x ∉ closure (U ∩ left) := fun h =>
    hx ((isClosed_le first_cont continuous_const).closure_subset_iff.mpr inter_subset_right h)
  refine ⟨fun x hx => ?_,fun m hm x hx => ?_,fun m hm x hx => ?_⟩
  · by_cases h' : 0 ≤ x.ofLp 0
    · simp only [ite_eq_left h']; exact hf.zero_eq x ⟨hx,h'⟩
    · simp only [ite_eq_right h']; exact hg.zero_eq x ⟨hx,le_of_not_ge h'⟩
  · have hm' : ((m+1 : ℕ) : ℕ∞ω) ≤ n := by
      have h : m < n := by exact_mod_cast hm
      exact_mod_cast (show m+1 ≤ n from h)
    rw [cover]
    refine HasFDerivWithinAt.union ?_ ?_
    · by_cases h' : x ∈ right
      · have := (hf.fderivWithin m hm x ⟨hx,h'⟩).congr (onR m) (onR m ⟨hx,h'⟩)
        convert this using 2
        exact ite_eq_left h'
      · exact HasFDerivWithinAt.of_notMem_closure (cR x h')
    · by_cases h' : x ∈ left
      · have := (hg.fderivWithin m hm x ⟨hx,h'⟩).congr (onL m hm.le) (onL m hm.le ⟨hx,h'⟩)
        convert this using 2
        exact onL (m+1) hm' ⟨hx,h'⟩
      · exact HasFDerivWithinAt.of_notMem_closure (cL x h')
  · rw [cover]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h' : x ∈ right
      · exact (hf.cont m hm x ⟨hx,h'⟩).congr (onR m) (onR m ⟨hx,h'⟩)
      · exact continuousWithinAt_of_notMem_closure (cR x h')
    · by_cases h' : x ∈ left
      · exact (hg.cont m hm x ⟨hx,h'⟩).congr (onL m hm) (onL m hm ⟨hx,h'⟩)
      · exact continuousWithinAt_of_notMem_closure (cL x h')

/-- The slopes of the reflections. -/
def lam (j : Fin 7) : ℝ := 1-(j:ℝ)/16

theorem lam_bounds (j : Fin 7) : 5/8 ≤ lam j ∧ lam j ≤ 1 := by
  have h : (j:ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ j.2
  have h' : (0:ℝ) ≤ j := Nat.cast_nonneg _
  unfold lam; constructor <;> linarith

/-- The weights reproduce all moments up to order six. -/
theorem exists_weights : ∃ c : Fin 7 → ℝ, ∀ m : ℕ, m ≤ 6 → ∑ j, c j*(-lam j)^m = 1 := by
  let A := Matrix.vandermonde fun j => -lam j
  have hA : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    refine Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h => ?_
    simp only [lam,neg_inj,sub_right_inj] at h
    have : (i:ℝ) = j := by linarith
    exact Fin.ext (by exact_mod_cast this)
  refine ⟨Matrix.vecMul (fun _ => 1) A⁻¹,fun m hm => ?_⟩
  have h : Matrix.vecMul (Matrix.vecMul (fun _ => (1:ℝ)) A⁻¹) A = fun _ => 1 := by
    rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul A hA,Matrix.vecMul_one]
  have := congrFun h ⟨m,by omega⟩
  simpa [Matrix.vecMul,dotProduct,A,Matrix.vandermonde] using this

def weight : Fin 7 → ℝ := exists_weights.choose

theorem weight_moments {m : ℕ} (hm : m ≤ 6) : ∑ j, weight j*(-lam j)^m = 1 :=
  exists_weights.choose_spec m hm

/-- The component across the edge. -/
def across : Plane →L[ℝ] Plane :=
  (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : Plane →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

/-- The contracted reflection `(x,y) ↦ (-λx,y)`. -/
def contract (j : Fin 7) : Plane →L[ℝ] Plane := ContinuousLinearMap.id ℝ Plane-(1+lam j) • across

theorem contract_zero (j : Fin 7) (x : Plane) : (contract j x).ofLp 0 = -lam j*x.ofLp 0 := by
  simp [contract,across]; ring

theorem contract_one (j : Fin 7) (x : Plane) : (contract j x).ofLp 1 = x.ofLp 1 := by
  simp [contract,across]

theorem contract_edge (j : Fin 7) {x : Plane} (hx : x.ofLp 0 = 0) : contract j x = x := by
  ext i; fin_cases i
  · simp [contract_zero,hx]
  · exact contract_one j x

theorem contract_norm (j : Fin 7) (x : Plane) :
    ‖contract j x‖ ≤ ‖x‖ ∧ 5/8*‖x‖ ≤ ‖contract j x‖ := by
  obtain ⟨l₁,l₂⟩ := lam_bounds j
  have e₁ : ‖contract j x‖^2 = lam j^2*(x.ofLp 0)^2+(x.ofLp 1)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,contract_zero,contract_one]; ring
  have e₂ : ‖x‖^2 = (x.ofLp 0)^2+(x.ofLp 1)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  have a₁ : lam j^2 ≤ 1 := by nlinarith
  have a₂ : 25/64 ≤ lam j^2 := by nlinarith
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg x)
    rw [e₁,e₂]; nlinarith [sq_nonneg (x.ofLp 0)]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow,e₁,e₂]; nlinarith [sq_nonneg (x.ofLp 0),sq_nonneg (x.ofLp 1)]

theorem contract_opNorm (j : Fin 7) : ‖contract j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact (contract_norm j x).1

/-- The weighted reflections fix every multilinear map of order at most six. -/
theorem weighted_multilinear {m : ℕ} (hm : m ≤ 6) (A : Plane [×m]→L[ℝ] ℝ) :
    ∑ j, weight j • A.compContinuousLinearMap (fun _ => contract j) = A := by
  classical
  ext w
  let h : Fin m → Plane := fun i => across (w i)
  let q : Fin m → Plane := fun i => w i-across (w i)
  have key (t : ℝ) : A (fun i => t • h i+q i) = ∑ s : Finset (Fin m), t^s.card*A (s.piecewise h q) := by
    have := A.toMultilinearMap.map_add_univ (fun i => t • h i) q
    refine this.trans (Finset.sum_congr rfl fun s _ => ?_)
    have e : s.piecewise (fun i => t • h i) q =
        s.piecewise (fun i => t • (s.piecewise h q) i) (s.piecewise h q) := by
      funext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [e]
    have := A.toMultilinearMap.map_piecewise_smul (fun _ => t) (s.piecewise h q) s
    simpa using this
  have e₁ (j) : (fun i => contract j (w i)) = fun i => (-lam j) • h i+q i := by
    funext i
    simp only [contract,h,q,ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply]
    module
  have e₂ : w = fun i => (1:ℝ) • h i+q i := by funext i; simp [h,q]
  simp only [ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,smul_eq_mul]
  simp_rw [e₁,key]
  conv_rhs => rw [e₂,key]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have c : s.card ≤ 6 := (Finset.card_le_univ s).trans (by simpa using hm)
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,weight_moments c,one_pow]

/-- The extension of `v` across the edge. -/
def extend (v : Plane → ℝ) (x : Plane) : ℝ :=
  if 0 ≤ x.ofLp 0 then v x else ∑ j, weight j*v (contract j x)

theorem extend_right (v : Plane → ℝ) {x : Plane} (hx : 0 ≤ x.ofLp 0) : extend v x = v x :=
  ite_eq_left hx

/-- The derivatives of the extension. -/
def series (V : Set Plane) (v : Plane → ℝ) (x : Plane) : FormalMultilinearSeries ℝ Plane ℝ := fun m =>
  if 0 ≤ x.ofLp 0 then iteratedFDerivWithin ℝ m v V x
  else ∑ j, weight j • (iteratedFDerivWithin ℝ m v V (contract j x)).compContinuousLinearMap
    (fun _ => contract j)

theorem extend_series {n : ℕ} (hn6 : n ≤ 6) {V U : Set Plane} {v : Plane → ℝ} (hV : UniqueDiffOn ℝ V)
    (hv : ContDiffOn ℝ n v V) (h₁ : U ∩ right ⊆ V) (h₂ : ∀ j, U ∩ left ⊆ contract j ⁻¹' V) :
    HasFTaylorSeriesUpToOn n (extend v) (series V v) U := by
  have hs := hv.ftaylorSeriesWithin hV
  let q : Plane → FormalMultilinearSeries ℝ Plane ℝ := fun x m =>
    ∑ j, weight j • (iteratedFDerivWithin ℝ m v V (contract j x)).compContinuousLinearMap
      (fun _ => contract j)
  have hj (j) := (hs.compContinuousLinearMap (contract j)).mono (h₂ j)
  have hq : HasFTaylorSeriesUpToOn n (fun x => ∑ j, weight j*v (contract j x)) q (U ∩ left) := by
    refine ⟨fun x hx => ?_,fun m hm x hx => ?_,fun m hm => ?_⟩
    · simp only [q,ContinuousMultilinearMap.curry0_apply,ContinuousMultilinearMap.sum_apply,
        ContinuousMultilinearMap.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => congrArg _ ((hj j).zero_eq x hx)
    · have := HasFDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
        ((hj j).fderivWithin m hm x hx).const_smul (weight j)
      refine this.congr_fderiv ?_
      ext a w
      simp only [q,ContinuousMultilinearMap.curryLeft_apply,ContinuousMultilinearMap.sum_apply,
        ContinuousMultilinearMap.smul_apply,sum_apply,smul_apply]
      rfl
    · exact continuousOn_finsetSum _ fun j _ => ((hj j).cont m hm).const_smul (weight j)
  refine glue_series (hs.mono h₁) hq (fun x _ hx => ?_) (fun x _ hx m hm => ?_)
  · simp only [contract_edge _ hx]
    have := weight_moments (m := 0) (by norm_num)
    simp only [pow_zero,mul_one] at this
    rw [← Finset.sum_mul,this,one_mul]
  · have hm' : m ≤ 6 := le_trans (by exact_mod_cast hm) hn6
    simp only [q,contract_edge _ hx]
    exact (weighted_multilinear hm' _).symm

/-- The half annulus, or the full annulus at a full centre, on which the scalar is given. -/
def domain (half : Bool) (R : ℝ) : Set Plane :=
  {x | R/8 < ‖x‖ ∧ ‖x‖ < 16*R ∧ (half = true → 0 ≤ x.ofLp 0)}

theorem domain_unique (half : Bool) (R : ℝ) : UniqueDiffOn ℝ (domain half R) := by
  have ho : IsOpen {x : Plane | R/8 < ‖x‖ ∧ ‖x‖ < 16*R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  cases half
  · have : domain false R = {x : Plane | R/8 < ‖x‖ ∧ ‖x‖ < 16*R} := by ext; simp [domain]
    rw [this]; exact ho.uniqueDiffOn
  · have : domain true R = right ∩ {x : Plane | R/8 < ‖x‖ ∧ ‖x‖ < 16*R} := by
      ext; simp [domain,right]; tauto
    rw [this]
    refine UniqueDiffOn.inter (uniqueDiffOn_convex ?_ ?_) ho
    · exact convex_halfSpace_ge (f := fun x : Plane => x.ofLp 0)
        ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0
    · refine ⟨EuclideanSpace.single 0 1,?_⟩
      have : IsOpen {x : Plane | 0 < x.ofLp 0} := isOpen_lt continuous_const first_cont
      exact interior_mono (show {x : Plane | 0 < x.ofLp 0} ⊆ right from fun x hx => by
          have h : 0 < x.ofLp 0 := hx
          exact (show 0 ≤ x.ofLp 0 from h.le))
        (by rw [this.interior_eq]; simp)

theorem holder_bounds {n : ℕ} {V : Set Plane} {v : Plane → ℝ} {α R ε : ℝ} (hv : MemScaledHolder V n α R v)
    (hn : scaledHolderNorm V n α R v ≤ ε) :
    (∀ m ≤ n, ∀ x ∈ V, R^m*‖iteratedFDerivWithin ℝ m v V x‖ ≤ ε) ∧
      ∀ x ∈ V, ∀ y ∈ V, R^((n:ℝ)+α)*‖iteratedFDerivWithin ℝ n v V x-iteratedFDerivWithin ℝ n v V y‖ ≤
        ε*dist x y^α := by
  have hR := hv.2.2.1
  have ε0 : 0 ≤ ε := ENNReal.toReal_nonneg.trans hn
  have tot : eScaledHolderNorm V n α R v ≤ ENNReal.ofReal ε :=
    (ENNReal.le_ofReal_iff_toReal_le hv.2.2.2.2.ne ε0).mpr hn
  constructor
  · intro m hm x hx
    have := (mul_le_mul_right (ofReal_norm_le_eSupNormOn V (iteratedFDerivWithin ℝ m v V) x hx)
      (ENNReal.ofReal (R^m))).trans
      ((weighted_jet_sup_le_eScaledHolderNorm V n m α R v hm).trans tot)
    rw [← ENNReal.ofReal_mul (by positivity)] at this
    exact (ENNReal.ofReal_le_ofReal_iff ε0).mp this
  · intro x hx y hy
    have h₁ : ENNReal.ofReal (‖iteratedFDerivWithin ℝ n v V x-iteratedFDerivWithin ℝ n v V y‖/
        dist x y^α) ≤ eHolderSeminormOn V α (iteratedFDerivWithin ℝ n v V) :=
      le_iSup_of_le (⟨x,hx⟩ : V) (le_iSup_of_le (⟨y,hy⟩ : V) le_rfl)
    have h₂ : ENNReal.ofReal (R^((n:ℝ)+α))*eHolderSeminormOn V α (iteratedFDerivWithin ℝ n v V) ≤
        ENNReal.ofReal ε := by
      refine le_trans ?_ tot
      unfold eScaledHolderNorm; exact le_add_self
    have h₃ := (mul_le_mul_right h₁ _).trans h₂
    rw [← ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_ofReal_iff ε0] at h₃
    rcases eq_or_ne x y with rfl | hne
    · simp [Real.zero_rpow hv.1.ne']
    · have d : 0 < dist x y^α := Real.rpow_pos_of_pos (dist_pos.mpr hne) _
      rw [← mul_div_assoc,div_le_iff₀ d] at h₃
      exact_mod_cast h₃

theorem holder_of_bounds {n : ℕ} (hn6 : n ≤ 6) {U : Set Plane} (hU : UniqueDiffOn ℝ U) {f : Plane → ℝ}
    {p : Plane → FormalMultilinearSeries ℝ Plane ℝ} (hp : HasFTaylorSeriesUpToOn n f p U)
    {α R M : ℝ} (ha : 0 < α) (ha1 : α < 1) (hR : 0 < R) (hM : 0 ≤ M)
    (h₁ : ∀ m ≤ n, ∀ x ∈ U, R^m*‖p x m‖ ≤ M)
    (h₂ : ∀ x ∈ U, ∀ y ∈ U, R^((n:ℝ)+α)*‖p x n-p y n‖ ≤ M*dist x y^α) :
    MemScaledHolder U n α R f ∧ scaledHolderNorm U n α R f ≤ 8*M := by
  have eq (m : ℕ) (hm : m ≤ n) (x) (hx : x ∈ U) : iteratedFDerivWithin ℝ m f U x = p x m :=
    (hp.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hm) hU hx).symm
  have s₁ (m : ℕ) (hm : m ≤ n) : ENNReal.ofReal (R^m)*eSupNormOn U (iteratedFDerivWithin ℝ m f U) ≤
      ENNReal.ofReal M := by
    refine (mul_le_mul_right (iSup_le fun x : U => ENNReal.ofReal_le_ofReal
      (show ‖iteratedFDerivWithin ℝ m f U x‖ ≤ M/R^m by
        rw [eq m hm x x.2,le_div_iff₀ (by positivity),mul_comm]; exact h₁ m hm x x.2)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  have s₂ : ENNReal.ofReal (R^((n:ℝ)+α))*eHolderSeminormOn U α (iteratedFDerivWithin ℝ n f U) ≤
      ENNReal.ofReal M := by
    have pos : 0 < R^((n:ℝ)+α) := Real.rpow_pos_of_pos hR _
    refine (mul_le_mul_right (iSup_le fun x : U => iSup_le fun y : U => ENNReal.ofReal_le_ofReal
      (show ‖iteratedFDerivWithin ℝ n f U x-iteratedFDerivWithin ℝ n f U y‖/dist (x:Plane) y^α ≤
          M/R^((n:ℝ)+α) by
        rw [eq n le_rfl x x.2,eq n le_rfl y y.2]
        rcases eq_or_ne (x:Plane) y with e | hne
        · rw [e]; simp; positivity
        · rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hne) _) pos,mul_comm]
          exact h₂ x x.2 y y.2)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; field_simp))
  have tot : eScaledHolderNorm U n α R f ≤ ENNReal.ofReal (8*M) := by
    unfold eScaledHolderNorm
    refine (add_le_add (Finset.sum_le_sum fun j hj => s₁ j (by
      have := Finset.mem_range.mp hj; omega)) s₂).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,show 8*M = 7*M+M by ring,
      ENNReal.ofReal_add (by positivity) hM,ENNReal.ofReal_mul (p := 7) (by norm_num)]
    have h7 : ((n+1:ℕ) : ENNReal) ≤ ENNReal.ofReal 7 := by
      rw [show ENNReal.ofReal 7 = ((7:ℕ) : ENNReal) by norm_num]
      exact_mod_cast (show n+1 ≤ 7 by omega)
    gcongr
  have cd : ContDiffOn ℝ (n : ℕ∞ω) f U := HasFTaylorSeriesUpToOn.contDiffOn (f' := p)
    (by exact_mod_cast hp)
  exact ⟨⟨ha,ha1,hR,by exact_mod_cast cd,tot.trans_lt ENNReal.ofReal_lt_top⟩,
    ENNReal.toReal_le_of_le_ofReal (by positivity) tot⟩

/-- **Extension across the edge**, for a function given on a set `V` which contains the right part
and the contracted left part of a neighbourhood of `A`. -/
theorem extension_on (n : ℕ) (hn6 : n ≤ 6) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {V A : Set Plane} (v : Plane → ℝ) (R ε : ℝ), UniqueDiffOn ℝ V → IsOpen A →
      (∀ x₀ ∈ A, ∀ x ∈ ball x₀ (R/2/4), (0 ≤ x.ofLp 0 → x ∈ V) ∧
        (x.ofLp 0 ≤ 0 → ∀ j, contract j x ∈ V)) →
      MemScaledHolder V n α R v → scaledHolderNorm V n α R v ≤ ε →
      MemScaledHolder A n α R (extend v) ∧ scaledHolderNorm A n α R (extend v) ≤ C*ε := by
  let L := 1+∑ j, |weight j|
  have L1 : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨128*(15*(8*(2*L))),by linarith,?_⟩
  intro V A v R ε hV hA near hv hn
  have hR := hv.2.2.1
  have ε0 : 0 ≤ ε := ENNReal.toReal_nonneg.trans hn
  obtain ⟨b₁,b₂⟩ := holder_bounds hv hn
  have loc (x₀) (hx₀ : x₀ ∈ A) :
      MemScaledHolder (ball x₀ (R/2/4)) n α (R/2) (extend v) ∧
        scaledHolderNorm (ball x₀ (R/2/4)) n α (R/2) (extend v) ≤ 8*(2*L*ε) := by
    let U := ball x₀ (R/2/4)
    have inR (x) (hx : x ∈ U) (h : 0 ≤ x.ofLp 0) : x ∈ V := (near x₀ hx₀ x hx).1 h
    have inL (j) (x) (hx : x ∈ U) (h : x.ofLp 0 ≤ 0) : contract j x ∈ V := (near x₀ hx₀ x hx).2 h j
    have hs : HasFTaylorSeriesUpToOn n (extend v) (series V v) U :=
      extend_series hn6 hV hv.2.2.2.1 (fun x hx => inR x hx.1 hx.2)
        fun j x hx => inL j x hx.1 hx.2
    have cn (m : ℕ) (A : Plane [×m]→L[ℝ] ℝ) (j) :
        ‖A.compContinuousLinearMap (fun _ => contract j)‖ ≤ ‖A‖ := by
      refine (A.norm_compContinuousLinearMap_le _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) (contract_opNorm j)
    have sumw {ι : ℝ} (h : 0 ≤ ι) : ∑ j, |weight j| *ι ≤ L*ι := by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (by unfold L; linarith) h
    have j₁ (m : ℕ) (hm : m ≤ n) (x) (hx : x ∈ U) : R^m*‖series V v x m‖ ≤ 2*L*ε := by
      unfold series
      split_ifs with h
      · nlinarith [b₁ m hm x (inR x hx h)]
      · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun j _ => (?_ : _ ≤ |weight j| *ε)).trans
          ((sumw ε0).trans (by nlinarith))
        rw [norm_smul,Real.norm_eq_abs,mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (mul_le_mul_of_nonneg_left (cn m _ j) (by positivity)).trans
          (b₁ m hm _ (inL j x hx (le_of_not_ge h)))
    have pR : 0 < R^((n:ℝ)+α) := Real.rpow_pos_of_pos hR _
    have hRR (x) (hx : x ∈ U) (y) (hy : y ∈ U) (h : 0 ≤ x.ofLp 0) (h' : 0 ≤ y.ofLp 0) :
        R^((n:ℝ)+α)*‖series V v x n-series V v y n‖ ≤ L*ε*dist x y^α := by
      simp only [series,ite_eq_left h,ite_eq_left h']
      refine (b₂ x (inR x hx h) y (inR y hy h')).trans (mul_le_mul_of_nonneg_right ?_
        (by positivity))
      nlinarith
    have left_eq (x) (hx : x ∈ U) (h : x.ofLp 0 ≤ 0) : series V v x n =
        ∑ j, weight j • (iteratedFDerivWithin ℝ n v V (contract j x)).compContinuousLinearMap
          (fun _ => contract j) := by
      by_cases h' : 0 ≤ x.ofLp 0
      · simp only [series,ite_eq_left h',contract_edge _ (le_antisymm h h')]
        exact (weighted_multilinear hn6 _).symm
      · simp only [series,ite_eq_right h']
    have hLL (x) (hx : x ∈ U) (y) (hy : y ∈ U) (h : x.ofLp 0 ≤ 0) (h' : y.ofLp 0 ≤ 0) :
        R^((n:ℝ)+α)*‖series V v x n-series V v y n‖ ≤ L*ε*dist x y^α := by
      rw [left_eq x hx h,left_eq y hy h',← Finset.sum_sub_distrib]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) pR.le).trans ?_
      rw [Finset.mul_sum,mul_assoc]
      refine (Finset.sum_le_sum fun j _ => (?_ : _ ≤ |weight j| *(ε*dist x y^α))).trans
        (sumw (by positivity))
      have e : weight j • (iteratedFDerivWithin ℝ n v V (contract j x)).compContinuousLinearMap
          (fun _ => contract j)-weight j • (iteratedFDerivWithin ℝ n v V
          (contract j y)).compContinuousLinearMap (fun _ => contract j) = weight j • (iteratedFDerivWithin ℝ n v V (contract j x)-
          iteratedFDerivWithin ℝ n v V (contract j y)).compContinuousLinearMap
          (fun _ => contract j) := by ext; simp [mul_sub]
      rw [e,norm_smul,Real.norm_eq_abs,mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (mul_le_mul_of_nonneg_left (cn n _ j) pR.le).trans
        ((b₂ _ (inL j x hx h) _ (inL j y hy h')).trans (mul_le_mul_of_nonneg_left ?_ ε0))
      refine Real.rpow_le_rpow dist_nonneg ?_ ha.le
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact (contract_norm j _).1
    have cross (x) (hx : x ∈ U) (y) (hy : y ∈ U) (h : 0 ≤ x.ofLp 0) (h' : y.ofLp 0 ≤ 0) :
        R^((n:ℝ)+α)*‖series V v x n-series V v y n‖ ≤ 2*L*ε*dist x y^α := by
      obtain ⟨z,hz,z0⟩ : ∃ z ∈ segment ℝ x y, z.ofLp 0 = 0 := by
        have := (convex_segment x y).isPreconnected.intermediate_value
          (right_mem_segment ℝ x y) (left_mem_segment ℝ x y) first_cont.continuousOn
        exact this ⟨h',h⟩
      have hzU := (convex_ball x₀ (R/2/4)).segment_subset hx hy hz
      have dz : dist x z+dist z y = dist x y := by
        obtain ⟨t,ht,rfl⟩ := segment_eq_image_lineMap ℝ x y ▸ hz
        rw [dist_left_lineMap,dist_lineMap_right,Real.norm_of_nonneg ht.1,
          Real.norm_of_nonneg (by linarith [ht.2])]
        ring
      have e₁ := hRR x hx z hzU h z0.ge
      have e₂ := hLL z hzU y hy z0.le h'
      have p₁ : dist x z^α ≤ dist x y^α :=
        Real.rpow_le_rpow dist_nonneg (by linarith [dist_nonneg (x := z) (y := y)]) ha.le
      have p₂ : dist z y^α ≤ dist x y^α :=
        Real.rpow_le_rpow dist_nonneg (by linarith [dist_nonneg (x := x) (y := z)]) ha.le
      have tri := norm_sub_le_norm_sub_add_norm_sub (series V v x n) (series V v z n) (series V v y n)
      have Lε : 0 ≤ L*ε := by positivity
      have := mul_le_mul_of_nonneg_left tri pR.le
      nlinarith [mul_le_mul_of_nonneg_left p₁ Lε,mul_le_mul_of_nonneg_left p₂ Lε]
    have j₂ (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
        R^((n:ℝ)+α)*‖series V v x n-series V v y n‖ ≤ 2*L*ε*dist x y^α := by
      have pos : 0 ≤ L*ε*dist x y^α := by positivity
      rcases le_total 0 (x.ofLp 0) with h | h <;> rcases le_total 0 (y.ofLp 0) with h' | h'
      · linarith [hRR x hx y hy h h']
      · exact cross x hx y hy h h'
      · rw [norm_sub_rev,dist_comm]; exact cross y hy x hx h' h
      · linarith [hLL x hx y hy h h']
    obtain ⟨m',n'⟩ := holder_of_bounds hn6 isOpen_ball.uniqueDiffOn hs ha ha1 hR
      (by positivity : 0 ≤ 2*L*ε) j₁ j₂
    have hR2 : 0 < R/2 := by positivity
    have := scaledHolderNorm_radius_le m' hR2 (le_refl (1:ℝ)) (by linarith : R/2 ≤ 1*R)
    rw [one_pow,one_mul] at this
    exact ⟨m'.change_radius hR2,this.trans n'⟩
  obtain ⟨m',n'⟩ := scaledHolder_local_to_global hA.uniqueDiffOn ha ha1 (by positivity : 0 < R/2)
    (by positivity : 0 ≤ 8*(2*L*ε)) loc
  have := scaledHolderNorm_radius_le m' hR (by norm_num : (1:ℝ) ≤ 2) (by linarith : R ≤ 2*(R/2))
  refine ⟨m'.change_radius hR,this.trans ?_⟩
  have h2 : (2:ℝ)^(n+1) ≤ 128 := by
    calc (2:ℝ)^(n+1) ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 128 := by norm_num
  have h15 : (n:ℝ)+9 ≤ 15 := by
    have : (n:ℝ) ≤ 6 := by exact_mod_cast hn6
    linarith
  calc _ ≤ 128*(15*(8*(2*L*ε))) := mul_le_mul h2 (n'.trans (mul_le_mul_of_nonneg_right h15
          (by positivity))) (scaledHolderNorm_nonneg _ _ _ _ _) (by norm_num)
    _ = _ := by ring

/-- **Extension across the edge** from the half annulus. -/
theorem extension_order (n : ℕ) (hn6 : n ≤ 6) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (v : Plane → ℝ) (R ε : ℝ), MemScaledHolder (domain true R) n α R v →
      scaledHolderNorm (domain true R) n α R v ≤ ε →
      MemScaledHolder {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} n α R (extend v) ∧
        scaledHolderNorm {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} n α R (extend v) ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := extension_on n hn6 ha ha1
  refine ⟨C,hC,fun v R ε hv hn => h v R ε (domain_unique true R)
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    (fun x₀ hx₀ x hx => ?_) hv hn⟩
  have hR := hv.2.2.1
  have size : 3*R/8 < ‖x‖ ∧ ‖x‖ < 9*R := by
    have h₁ := norm_sub_norm_le x₀ x
    have h₂ := norm_sub_norm_le x x₀
    have h₃ : ‖x-x₀‖ < R/2/4 := by rw [← dist_eq_norm]; exact hx
    rw [norm_sub_rev] at h₁
    exact ⟨by linarith [hx₀.1],by linarith [hx₀.2]⟩
  refine ⟨fun h => ⟨by linarith [size.1],by linarith [size.2],fun _ => h⟩,fun h j => ?_⟩
  obtain ⟨n₁,n₂⟩ := contract_norm j x
  refine ⟨by linarith [size.1],by linarith [size.2],fun _ => ?_⟩
  rw [contract_zero]
  nlinarith [(lam_bounds j).1]


/-- The disc, or its half up to the edge at a half centre. -/
def disc (half : Bool) (r : ℝ) : Set Plane := {x | ‖x‖ < r ∧ (half = true → 0 ≤ x.ofLp 0)}

theorem disc_unique (half : Bool) (r : ℝ) : UniqueDiffOn ℝ (disc half r) := by
  have ho : IsOpen {x : Plane | ‖x‖ < r} := isOpen_lt continuous_norm continuous_const
  cases half
  · have : disc false r = {x : Plane | ‖x‖ < r} := by ext; simp [disc]
    rw [this]; exact ho.uniqueDiffOn
  · have : disc true r = right ∩ {x : Plane | ‖x‖ < r} := by ext; simp [disc,right]; tauto
    rw [this]
    refine UniqueDiffOn.inter (uniqueDiffOn_convex ?_ ?_) ho
    · exact convex_halfSpace_ge (f := fun x : Plane => x.ofLp 0)
        ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0
    · refine ⟨EuclideanSpace.single 0 1,?_⟩
      have : IsOpen {x : Plane | 0 < x.ofLp 0} := isOpen_lt continuous_const first_cont
      exact interior_mono (show {x : Plane | 0 < x.ofLp 0} ⊆ right from fun x hx => by
          have h : 0 < x.ofLp 0 := hx
          exact (show 0 ≤ x.ofLp 0 from h.le))
        (by rw [this.interior_eq]; simp)


/-- **Vertical and auxiliary normal graphs**, for a scalar given on the annulus at a full centre
and on the half annulus up to the edge at a half centre. -/
theorem vertical_auxiliary_graphs_near (k : ℕ) (hk : k ≤ 3) (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hK : 0 ≤ K) (hr₀ : 0 < r₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (c : Frame), Centre half c → ∀ (B : Plane → ℝ) (σ : ℝ), NearJets (k+5) K r₀ σ B →
      (half = true → EdgeFlat r₀ B) → ∀ (v : Plane → ℝ) (R ε : ℝ), 0 < R → R ≤ δ → σ ≤ δ*R → ε ≤ δ*R →
      MemScaledHolder (domain half R) (k+3) α R v → scaledHolderNorm (domain half R) (k+3) α R v ≤ ε →
      ∃ w : Plane → ℝ, MemScaledHolder (ring half R) (k+1) α R w ∧
        scaledHolderNorm (ring half R) (k+1) α R w ≤ C*ε^2 ∧
        ∀ y ∈ ring half R, ∃ x : Plane, ‖x-y‖ ≤ C*ε*R ∧ 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8 ∧
          (half = true → 0 ≤ x.ofLp 0 ∧ (x.ofLp 0 = 0 ↔ y.ofLp 0 = 0)) ∧
          (ContDiffAt ℝ ∞ v x → ContDiffAt ℝ ∞ v y → (half = true → 0 < y.ofLp 0) →
            ContDiffAt ℝ ∞ w y) ∧
          ∀ x' : Plane, 5*R/8 < ‖x'‖ → ‖x'‖ < 35*R/8 → (half = true → 0 ≤ x'.ofLp 0) →
            (ExpEndpoint (chart half c (emb x' (B x'))) (normal half c (emb x' (B x')) (grad B x'))
              (scalar half (emb x' (B x')) (grad B x') (v x'))
              (chart half c (emb y (B y+v y+w y))) ↔ x' = x) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := graph_change_near k hk half ha ha1 hK hr₀
  cases half
  · refine ⟨δ,C,hδ,hC,?_⟩
    intro c hc B σ hB he v R ε hR hRδ hσ hε hv hn
    have hA : IsOpen {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hD : IsOpen (domain false R) := by
      have : domain false R = {x : Plane | R/8 < ‖x‖ ∧ ‖x‖ < 16*R} := by ext; simp [domain]
      rw [this]
      exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have sub : {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} ⊆ domain false R := fun x hx =>
      ⟨by linarith [hx.1],by linarith [hx.2],by simp⟩
    obtain ⟨w,m,n,q⟩ := h c hc B σ hB he v R ε hR hRδ hσ hε (hv.restrict_open hA hD sub)
      ((scaledHolderNorm_restrict_le hA hD sub hv).trans hn)
    refine ⟨w,m,n,fun y hy => ?_⟩
    obtain ⟨x,a₁,a₂,a₃,a₄,a₆,a₅⟩ := q y hy
    exact ⟨x,a₁,a₂,a₃,a₄,fun s₁ s₂ _ => a₆ s₁ s₂,fun x' h₁ h₂ _ => a₅ x' h₁ h₂⟩
  · obtain ⟨L,hL,hE⟩ := extension_order (k+3) (by omega) ha ha1
    have L0 : 0 < L := by linarith
    refine ⟨min δ (δ/L),C*L^2,by positivity,by positivity,?_⟩
    intro c hc B σ hB he v R ε hR hRδ hσ hε hv hn
    have ε0 : 0 ≤ ε := ENNReal.toReal_nonneg.trans hn
    obtain ⟨m₀,n₀⟩ := hE v R ε hv hn
    obtain ⟨w,m,n,q⟩ := h c hc B σ hB he (extend v) R (L*ε) hR (hRδ.trans (min_le_left _ _))
      (hσ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)) (by
      have : ε ≤ δ/L*R := hε.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
      calc L*ε ≤ L*(δ/L*R) := mul_le_mul_of_nonneg_left this L0.le
        _ = δ*R := by field_simp) m₀ n₀
    refine ⟨w,m,n.trans (le_of_eq (by ring)),fun y hy => ?_⟩
    obtain ⟨x,a₁,a₂,a₃,a₄,a₆,a₅⟩ := q y hy
    refine ⟨x,a₁.trans ?_,a₂,a₃,a₄,fun s₁ s₂ y0 => ?_,fun x' h₁ h₂ h₃ => ?_⟩
    · have : 0 ≤ C*ε*R := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (show L ≤ L^2 by nlinarith) this]
    · have near (z : Plane) (hz : 0 < z.ofLp 0) : extend v =ᶠ[𝓝 z] v := by
        filter_upwards [first_cont.continuousAt.eventually_const_lt hz] with u hu
        exact extend_right v (le_of_lt hu)
      have y1 := y0 rfl
      have x1 : 0 < x.ofLp 0 := lt_of_le_of_ne (a₄ rfl).1 fun e =>
        y1.ne' ((a₄ rfl).2.mp e.symm)
      exact a₆ (s₁.congr_of_eventuallyEq (near x x1)) (s₂.congr_of_eventuallyEq (near y y1))
    · have := a₅ x' h₁ h₂
      rwa [extend_right v (h₃ rfl),extend_right v (hy.2.2 rfl)] at this

/-- The case of a tangent base. -/
theorem vertical_auxiliary_graphs_order (k : ℕ) (hk : k ≤ 3) (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hK : 0 ≤ K) (hr₀ : 0 < r₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (c : Frame), Centre half c → ∀ (B : Plane → ℝ), BaseJets (k+5) K r₀ B →
      (half = true → EdgeFlat r₀ B) → ∀ (v : Plane → ℝ) (R ε : ℝ), 0 < R → R ≤ δ → ε ≤ δ*R →
      MemScaledHolder (domain half R) (k+3) α R v → scaledHolderNorm (domain half R) (k+3) α R v ≤ ε →
      ∃ w : Plane → ℝ, MemScaledHolder (ring half R) (k+1) α R w ∧
        scaledHolderNorm (ring half R) (k+1) α R w ≤ C*ε^2 ∧
        ∀ y ∈ ring half R, ∃ x : Plane, ‖x-y‖ ≤ C*ε*R ∧ 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8 ∧
          (half = true → 0 ≤ x.ofLp 0 ∧ (x.ofLp 0 = 0 ↔ y.ofLp 0 = 0)) ∧
          (ContDiffAt ℝ ∞ v x → ContDiffAt ℝ ∞ v y → (half = true → 0 < y.ofLp 0) →
            ContDiffAt ℝ ∞ w y) ∧
          ∀ x' : Plane, 5*R/8 < ‖x'‖ → ‖x'‖ < 35*R/8 → (half = true → 0 ≤ x'.ofLp 0) →
            (ExpEndpoint (chart half c (emb x' (B x'))) (normal half c (emb x' (B x')) (grad B x'))
              (scalar half (emb x' (B x')) (grad B x') (v x'))
              (chart half c (emb y (B y+v y+w y))) ↔ x' = x) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := vertical_auxiliary_graphs_near k hk half ha ha1 hK hr₀
  exact ⟨δ,C,hδ,hC,fun c hc B hB he v R ε hR hRδ =>
    h c hc B 0 hB.near he v R ε hR hRδ (by positivity)⟩


end SteklovLean.Realization.Finite.AuxGraph
