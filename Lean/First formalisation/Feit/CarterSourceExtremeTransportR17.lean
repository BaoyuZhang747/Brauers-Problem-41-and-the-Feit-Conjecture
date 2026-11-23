import Feit.CarterStableGammaConjugationR17
import Feit.PositiveExtremeEquivR17
import Feit.CarterSourceFieldCharacterR15
import Feit.CarterFieldGammaPowersR15

/-! The original cyclic source extension gives Gamma transport for the
field-twisted normalizer. Positive transport preserves genuine extreme rays
and conjugates their original canonical Weyl reflections. -/
noncomputable section
namespace Feit.CarterSourceExtremeTransportR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17 PositiveExtremeRayR17
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (u : D.W) (hu : C.imageSimple u J = J)
  {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)

include hBN hroot F Xi hext in
theorem relativeGamma_mapsTo : Set.MapsTo (relativeEquiv C J u hu)
    (relativeGamma C hgeo longest J rho) (relativeGamma C hgeo longest J rho) := by
  rintro q ⟨a, ha, rfl⟩
  have hc := CarterSourceFieldCharacterR15.field_moved_character
    C hBN hroot F J u hu rho Xi hext
  refine ⟨C.act u a, ?_, (relativeEquiv_root C J u hu a).symm⟩
  exact (CarterFieldGammaPowersR15.act_mem_Gamma_iff
    C hBN hroot hgeo longest F J u hu rho hc a).mpr ha

include hBN hroot F Xi hext in
theorem transported_extreme_and_gamma
    (hpositive : Set.MapsTo (relativeEquiv C J u hu)
      (positiveRelativeGamma C hgeo longest J rho)
      (positiveRelativeGamma C hgeo longest J rho))
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)
    (he : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q) :
    relativeEquiv C J u hu q ∈ relativeGamma C hgeo longest J rho ∧
      ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho)
        (relativeEquiv C J u hu q) := by
  refine ⟨relativeGamma_mapsTo C hBN hroot hgeo longest F J u hu rho Xi hext hq, ?_⟩
  apply PositiveExtremeEquivR17.extreme_map (relativeEquiv C J u hu) _ he
  apply PositiveExtremeEquivR17.image_eq_of_mapsTo _ _ _ hpositive
  exact (Set.toFinite {a | a ∈ Gamma C hgeo longest J rho ∧ b.IsPos a}).image
    (relativeRoot C J)

include F Xi hext in
theorem chosenWeyl_conjugate (hJ : J ⊆ b.support)
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho) :
    chosenWeyl C hBN hroot hgeo longest J rho (relativeEquiv C J u hu q)
      (relativeGamma_mapsTo C hBN hroot hgeo longest F J u hu rho Xi hext hq) =
      u * chosenWeyl C hBN hroot hgeo longest J rho q hq * u⁻¹ :=
  CarterStableGammaConjugationR17.chosenWeyl_conjugate_of_mem
    C hBN hroot hgeo longest J hJ rho q hq u hu
    (relativeGamma_mapsTo C hBN hroot hgeo longest F J u hu rho Xi hext hq)

end Feit.CarterSourceExtremeTransportR17
