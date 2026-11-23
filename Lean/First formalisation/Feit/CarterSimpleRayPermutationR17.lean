import Feit.CarterGammaSimpleFamilyR17
import Feit.FiniteExtremeRayExhaustionR17
import Feit.PositiveExtremeEquivR17

/-! An actual positive quotient action permutes a constructed simple-ray
family. Raw root vectors are allowed to change by positive rational scalars. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSimpleRayPermutationR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 PositiveExtremeRayR17 FinitePositiveConeGeneratorsR17

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

include hJ in
theorem exists_unique_permutation
    (T : Finset (X ⧸ C.rootSpan J))
    (hT : ∀ q ∈ T, q ∈ positiveRelativeGamma C hgeo longest J rho)
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
    (hgen : ∀ q ∈ positiveRelativeGamma C hgeo longest J rho, NonnegativeCombination T q)
    (hext : ∀ q ∈ T, ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (w : D.W) (hw : C.imageSimple w J = J)
    (hpositive : Set.MapsTo (relativeEquiv C J w hw)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J rho)) :
    ∃! tau : Equiv.Perm ↥T, ∀ i : T, ∃ c : ℚ, 0 < c ∧
      relativeEquiv C J w hw (i : X ⧸ C.rootSpan J) =
        c • (tau i : X ⧸ C.rootSpan J) := by
  let e := relativeEquiv C J w hw
  have himage : e '' positiveRelativeGamma C hgeo longest J rho =
      positiveRelativeGamma C hgeo longest J rho := by
    apply PositiveExtremeEquivR17.image_eq_of_mapsTo e _ _ hpositive
    exact (Set.toFinite {a | a ∈ Gamma C hgeo longest J rho ∧ b.IsPos a}).image
      (relativeRoot C J)
  obtain ⟨f, hf⟩ := CarterGammaExtremeRayR17.exists_positive_functional
    C hgeo longest J hJ rho
  have hex (i : T) : ∃ j : T, ∃ c : ℚ, 0 < c ∧
      e (i : X ⧸ C.rootSpan J) = c • (j : X ⧸ C.rootSpan J) := by
    have hi := PositiveExtremeEquivR17.extreme_map e himage (hext i i.property)
    obtain ⟨q, hq, c, hc, he⟩ :=
      FiniteExtremeRayExhaustionR17.exists_generator_positive_ray
        hT hi (hgen _ hi.1) f hf
    exact ⟨⟨q, hq⟩, c, hc, he⟩
  choose go coeff hpos heq using hex
  have hinj : Function.Injective go := by
    intro i j hij
    have he : e (coeff j • (i : X ⧸ C.rootSpan J)) =
        e (coeff i • (j : X ⧸ C.rootSpan J)) := by
      rw [map_smul, map_smul, heq i, heq j, hij, smul_smul, smul_smul, mul_comm]
    exact hlin.eq_of_smul_apply_eq_smul_apply (coeff j) (coeff i) i j
      (hpos j).ne' (e.injective he)
  let tau : Equiv.Perm ↥T := Equiv.ofBijective go
    ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨tau, (fun i => ⟨coeff i, hpos i, heq i⟩), ?_⟩
  intro sigma hsigma
  apply Equiv.ext
  intro i
  obtain ⟨c, hc, he⟩ := hsigma i
  exact hlin.eq_of_smul_apply_eq_smul_apply c (coeff i) (sigma i) (tau i) hc.ne'
    (he.symm.trans (heq i))

end Feit.CarterSimpleRayPermutationR17
