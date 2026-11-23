import Feit.CarterNormalCentralScalarsR22

/-! The deterministic original coinduced and lower scalar pair is exported
before any constituent, tensor decomposition or extension selection. -/
noncomputable section
open scoped Classical TensorProduct

namespace Feit.CarterOriginalSourceScalarPairR24

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open CarterOriginalPositiveConjugateR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (lowerHom)
open CarterGammaInvariantFormR17 CarterGammaReflectionGenerationR17
open CarterGammaWordMinimumR17 CarterGammaCoxeterPresentationR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17


open RationalHeckeCornerR2 RepresentationIdempotentCornerR2

private def hasScalar {K G V : Type*} [Field K] [Monoid G]
    [AddCommGroup V] [Module K V] (rho : Representation K G V)
    (g : G) (a : K) : Prop :=
  rho g = a • (1 : Module.End K V)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu
local notation "FM" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup (R := K) (M := G → Fin d → K)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))

local instance originalFiniteDimensional : FiniteDimensional K CP := by
  dsimp only [CarterOriginalCoefficientPeriodR16.space]
  infer_instance

local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ


local instance lowerAbsolutelyIrreducible : Representation.IsIrreducible
    (coordinateScalarExtension (K).subtype (rhoK)) :=
  CyclicLiftFiniteCyclotomicModelR16.lower_absolutely_irreducible
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB

/-- The canonical original coinduced and lower scalars, before any
constituent or range selection. This is the same commonCharacter used in
the existing uniform scalar witness. -/
theorem source_scalar_pair (z : (Subgroup.center G ⊓ C.levi J : Subgroup G)) :
    letI : Nonempty (Fin d) :=
      CoinducedCentralScalarsR22.nonempty_index (K).subtype (rhoK)
    let scalarK := CoinducedCentralScalarsR22.commonCharacter (K).subtype (C.levi J) (rhoK)
    hasScalar (RK) z.val (scalarK z : K) ∧
      Xi (lowerHom F.phi (C.levi J) (C.representative u) ⟨z.val, z.property.2⟩) =
        algebraMap K ℂ (scalarK z : K) • (1 : Module.End ℂ (Fin d → ℂ)) := by
  letI : Nonempty (Fin d) := CoinducedCentralScalarsR22.nonempty_index (K).subtype (rhoK)
  let scalarK := CoinducedCentralScalarsR22.commonCharacter (K).subtype (C.levi J) (rhoK)
  let split := (hg).full b J hJ
  have hp : ∀ l : C.levi J,
      split.projection (Subgroup.inclusion (show C.levi J ≤ C.parabolic b J from le_sup_left) l) = l := by
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := split.normal
    exact ParabolicLeviProjectionR13.projection_levi
      (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right split.disjoint split.product
  have hs := CoinducedCentralScalarsR22.source_scalar (K).subtype (C.levi J) (rhoK) z
  have hRK := CoinducedCentralScalarsR22.coind_scalar (K).subtype
    (C.parabolic b J) (C.levi J) le_sup_left split.projection hp (rhoK) z
  have hsourceC := CoinducedCentralScalarsR22.baseChange_scalar (rho := (rhoK)) ℂ
    ⟨z.val, z.property.2⟩ (scalarK z : K) hs
  have hrho := CoinducedCentralScalarsR22.scalar_of_equiv
    ((CyclicLiftFiniteCyclotomicModelR16.lowerComparison F.phi (C.levi J)
      (C.representative u) rho Xi hext hirr hB).trans
      (IntegralReduction.coordinateBaseChangeEquiv (F := ℂ) (rhoK)).symm)
    ⟨z.val, z.property.2⟩ (algebraMap K ℂ (scalarK z : K)) hsourceC
  exact ⟨hRK, (hext ⟨z.val, z.property.2⟩).trans hrho⟩

end Feit.CarterOriginalSourceScalarPairR24
