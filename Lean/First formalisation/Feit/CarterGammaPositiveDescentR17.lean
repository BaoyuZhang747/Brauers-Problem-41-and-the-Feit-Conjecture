import Feit.CarterGammaExtremeGeneratorsR17
import Feit.CarterGammaInvariantFormR17

/-! A nonnegative Gamma expression supplies a positive coroot direction.
Off the extreme generator rays, the actual reflection stays positive and
strictly lowers the already constructed positive quotient functional. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.CarterGammaPositiveDescentR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterGammaCanonicalReflectionR17 CarterGammaInvariantFormR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

theorem exists_positive_coroot (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (r : X ⧸ C.rootSpan J) (hr : r ∈ relativeGamma C hgeo longest J rho)
    (hcomb : NonnegativeCombination T r) :
    ∃ q : T, 0 < coroot C hBN hroot hgeo longest J rho q (hT q q.property) r := by
  obtain ⟨c, hc, he⟩ := hcomb
  let V := rootSpace C hgeo longest J rho
  let v (q : T) : V := rootVector C hgeo longest J rho q (hT q q.property)
  let R : V := rootVector C hgeo longest J rho r hr
  let B := form C hgeo longest J rho
  have hsum : (∑ q : T, c q • v q) = R := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    change (∑ q : T, c q • (q : X ⧸ C.rootSpan J)) = r
    exact (Finset.sum_coe_sort T
      (fun q : X ⧸ C.rootSpan J => c q • q)).trans he
  have hscalar := congrArg (fun x : V => B x R) hsum
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul] at hscalar
  have hpositive : 0 < B R R := form_positive C hgeo longest J rho R
    (rootVector_ne_zero C hgeo longest J rho r hr)
  by_contra! hn
  have hnonpos : (∑ q : T, c q * B (v q) R) ≤ 0 := by
    apply Finset.sum_nonpos
    intro q hq
    exact mul_nonpos_of_nonneg_of_nonpos (hc q q.property)
      (form_nonpos_of_coroot_nonpos C hgeo longest J rho hBN hroot
        q r (hT q q.property) hr (hn q))
  linarith

theorem exists_lower_positive (hJ : J ⊆ b.support)
    (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (f : (X ⧸ C.rootSpan J) →ₗ[ℚ] ℚ)
    (hf : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho, 0 < f q)
    (r : X ⧸ C.rootSpan J) (hr : r ∈ positiveRelativeGamma C hgeo longest J rho)
    (hcomb : NonnegativeCombination T r)
    (hoff : ∀ q ∈ T, ¬ ∃ s : ℚ, 0 < s ∧ r = s • q) :
    ∃ q : T,
      action C hBN hroot hgeo longest J rho q (hT q q.property) r ∈
        positiveRelativeGamma C hgeo longest J rho ∧
      f (action C hBN hroot hgeo longest J rho q (hT q q.property) r) < f r := by
  have hrall : r ∈ relativeGamma C hgeo longest J rho := by
    obtain ⟨a, ha, he⟩ := hr
    exact ⟨a, ha.1, he⟩
  obtain ⟨q, hq⟩ := exists_positive_coroot C hBN hroot hgeo longest J rho T hT r hrall hcomb
  refine ⟨q, CarterGammaExtremeRayR17.positive_of_not_same_ray
    C hBN hroot hgeo longest J hJ rho q (hT q q.property)
      (hext q q.property) r hr (hoff q q.property), ?_⟩
  have hp := hf q (hext q q.property).1
  rw [action_eq_reflection, Module.reflection_apply, map_sub, map_smul, smul_eq_mul]
  exact sub_lt_self _ (mul_pos hq hp)

end Feit.CarterGammaPositiveDescentR17
