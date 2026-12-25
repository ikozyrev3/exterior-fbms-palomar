module

public import SteklovLean.Realization.Finite.AuxGraphExtension
public import SteklovLean.Realization.Finite.RingGluing

@[expose] public section

/-!
# Gluing over many dyadic rings

Norm bounds on all dyadic rings `r ≤ |x| ≤ 2r`, `R ≤ r ≤ L`, give a bound on the ring `R ≤ |x| ≤ 2L`,
and in particular on the wide annulus `R/8 < |x| < 16 R` used in the comparison of vertical and
auxiliary normal graphs.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The ring `R ≤ |x| ≤ S`, full or half. -/
def wideRing (half : Bool) (R S : ℝ) : Set ℂ :=
  if half then complexHalfAnnulus R S else closedAnnulus R S

theorem mem_wideRing {half : Bool} {R S : ℝ} {x : ℂ} :
    x ∈ wideRing half R S ↔ R ≤ ‖x‖ ∧ ‖x‖ ≤ S ∧ (half = true → 0 ≤ x.re) := by
  cases half <;> simp [wideRing,complexHalfAnnulus,closedAnnulus,and_assoc]

theorem wideRing_unique (half : Bool) {R S : ℝ} (hR : 0 < R) (hS : R < S) :
    UniqueDiffOn ℝ (wideRing half R S) := by
  cases half
  · exact closedAnnulus_uniqueDiffOn hR hS
  · exact complexHalfAnnulus_uniqueDiffOn hR hS

/-- **Gluing over dyadic rings** on a ring of any width. -/
theorem glue_wide (half : Bool) {k : ℕ} {α R L A : ℝ} {u : ℂ → ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hR : 0 < R) (hL : R ≤ L) (hA : 0 ≤ A)
    (h : ∀ r ∈ Icc R L, MemScaledHolder (dyadicRing half r) k α r u ∧
      scaledHolderNorm (dyadicRing half r) k α r u ≤ A) :
    MemScaledHolder (wideRing half R (2*L)) k α R u ∧
    scaledHolderNorm (wideRing half R (2*L)) k α R u ≤ (k+3)*A := by
  refine glue_cover (ι := Icc R L) (wideRing_unique half hR (by linarith))
    (fun r => dyadicRing half r) (fun r => r)
    (fun r => wideRing_unique half (hR.trans_le r.2.1) (by linarith [hR.trans_le r.2.1]))
    (fun r x hx => ?_) hR (fun r => r.2.1) (fun x hx => ?_) (fun x hx y hy => ?_) hA ha ha1
    (fun r => h r r.2)
  · rw [mem_dyadicRing] at hx
    rw [mem_wideRing]
    exact ⟨r.2.1.trans hx.1,by linarith [hx.2.1,r.2.2],hx.2.2⟩
  · rw [mem_wideRing] at hx
    have x0 : 0 < ‖x‖ := hR.trans_le hx.1
    -- a dyadic ring which is a relative neighbourhood of `x`
    obtain ⟨r,hr,h₁,h₂⟩ : ∃ r ∈ Icc R L, (r < ‖x‖ ∨ r = R) ∧ (‖x‖ < 2*r ∨ r = L) := by
      rcases le_total (2/3*‖x‖) R with g | g
      · exact ⟨R,⟨le_rfl,hL⟩,.inr rfl,.inl (by linarith)⟩
      · rcases le_total L (2/3*‖x‖) with g' | g'
        · exact ⟨L,⟨hL,le_rfl⟩,.inl (by linarith),.inr rfl⟩
        · exact ⟨2/3*‖x‖,⟨g,g'⟩,.inl (by linarith),.inl (by linarith)⟩
    have b₁ : r ≤ ‖x‖ := h₁.elim le_of_lt fun e => e ▸ hx.1
    have b₂ : ‖x‖ ≤ 2*r := h₂.elim le_of_lt fun e => by rw [e]; exact hx.2.1
    refine ⟨⟨r,hr⟩,mem_dyadicRing.mpr ⟨b₁,b₂,hx.2.2⟩,?_⟩
    have n₁ : ∀ᶠ y in 𝓝[wideRing half R (2*L)] x, r ≤ ‖y‖ := by
      rcases h₁ with h₁ | h₁
      · exact ((continuous_norm.tendsto x).eventually (lt_mem_nhds h₁)).filter_mono
          nhdsWithin_le_nhds |>.mono fun _ => le_of_lt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        rw [h₁]; exact (mem_wideRing.mp hy).1
    have n₂ : ∀ᶠ y in 𝓝[wideRing half R (2*L)] x, ‖y‖ ≤ 2*r := by
      rcases h₂ with h₂ | h₂
      · exact ((continuous_norm.tendsto x).eventually (gt_mem_nhds h₂)).filter_mono
          nhdsWithin_le_nhds |>.mono fun _ => le_of_lt
      · filter_upwards [self_mem_nhdsWithin] with y hy
        rw [h₂]; exact (mem_wideRing.mp hy).2.1
    filter_upwards [n₁,n₂,self_mem_nhdsWithin] with y y₁ y₂ y₃
    exact mem_dyadicRing.mpr ⟨y₁,y₂,(mem_wideRing.mp y₃).2.2⟩
  · rw [mem_wideRing] at hx hy
    have sym : ∀ x y : ℂ, R ≤ ‖x‖ → ‖y‖ ≤ 2*L → (half = true → 0 ≤ x.re) →
        (half = true → 0 ≤ y.re) → ‖x‖ ≤ ‖y‖ →
        (∃ i : Icc R L, x ∈ dyadicRing half i ∧ y ∈ dyadicRing half i) ∨ R ≤ dist x y := by
      intro x y x₁ y₂ x₃ y₃ hxy
      rcases le_total ‖y‖ (2*‖x‖) with g | g
      · left
        refine ⟨⟨min ‖x‖ L,le_min x₁ hL,min_le_right _ _⟩,?_,?_⟩ <;>
          rw [mem_dyadicRing] <;> dsimp only
        · refine ⟨min_le_left _ _,?_,x₃⟩
          rcases min_cases ‖x‖ L with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> linarith
        · refine ⟨(min_le_left _ _).trans hxy,?_,y₃⟩
          rcases min_cases ‖x‖ L with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> linarith
      · right
        have := norm_sub_norm_le y x
        rw [dist_comm,dist_eq_norm]; linarith
    rcases le_total ‖x‖ ‖y‖ with g | g
    · exact sym x y hx.1 hy.2.1 hx.2.2 hy.2.2 g
    · rcases sym y x hy.1 hx.2.1 hy.2.2 hx.2.2 g with ⟨i,p,q⟩ | far
      · exact .inl ⟨i,q,p⟩
      · exact .inr (by rwa [dist_comm])

/-- Bounds on all dyadic rings between `ρ/8` and `16ρ` give a bound on the wide annulus. -/
theorem wide_domain (half : Bool) {k : ℕ} {α ρ A : ℝ} {u : ℂ → ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hρ : 0 < ρ) (hA : 0 ≤ A)
    (h : ∀ r ∈ Icc (ρ/8) (8*ρ), MemScaledHolder (dyadicRing half r) k α r u ∧
      scaledHolderNorm (dyadicRing half r) k α r u ≤ A) :
    let v := fun x : Plane => u (complexPlaneIsometry.symm x)
    MemScaledHolder (AuxGraph.domain half ρ) k α ρ v ∧
    scaledHolderNorm (AuxGraph.domain half ρ) k α ρ v ≤ 8^(k+1)*((k+3)*A) := by
  intro v
  let φ := complexPlaneIsometry
  obtain ⟨m,n⟩ := glue_wide half ha ha1 (by positivity : 0 < ρ/8) (by linarith) hA h
  have sub : φ ⁻¹' AuxGraph.domain half ρ ⊆ wideRing half (ρ/8) (2*(8*ρ)) := by
    intro z hz
    have h₁ := hz.1; have h₂ := hz.2.1
    rw [φ.norm_map] at h₁ h₂
    exact mem_wideRing.mpr ⟨h₁.le,by linarith,hz.2.2⟩
  have ud := AuxGraph.domain_unique half ρ
  have ud' : UniqueDiffOn ℝ (φ ⁻¹' AuxGraph.domain half ρ) :=
    φ.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mpr ud
  have uw := wideRing_unique half (by positivity : 0 < ρ/8) (by linarith : ρ/8 < 2*(8*ρ))
  have m₁ := memScaledHolder_subset ud' uw sub m
  have n₁ := (scaledHolderNorm_subset_le ud' uw sub m).trans n
  have n₂ := (scaledHolderNorm_radius_le m₁ hρ (by norm_num : (1:ℝ) ≤ 8) (by linarith)).trans
    (mul_le_mul_of_nonneg_left n₁ (by positivity))
  have m₂ := m₁.change_radius hρ
  have ev : v ∘ φ = u := by funext z; simp [v,φ]
  rw [← ev] at m₂ n₂
  have m₃ := (memScaledHolder_isometry_iff φ _ ud v k α ρ).mp m₂
  exact ⟨m₃,(scaledHolderNorm_isometry φ _ ud v k α ρ m₃).symm.trans_le n₂⟩

end SteklovLean.Realization.Finite.BridgeTail
