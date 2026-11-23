import Feit.E7A1D6RawBranchesFullCoverR55
import Feit.E7A1D6NonlinearSourceFieldR55
import Feit.E7A1D6NonlinearHeckeFieldR55

/-! Remove the two nonlinear field-inclusion inputs on the SAME source,
extension Xi, restricted representation and occurring constituent.
The other thirteen old raw fields are copied literally. The cited rational
D4 model and actual root/operator identifications remain applicability data. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6NonlinearFieldDataR55
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28
open CyclicAutomorphismAmbient (Ambient)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)
open E7A1D6PrincipalFixedUpperR54 (complexLine)
open E7OddConnectedInvolutionSeriesR39

/-- The same rational source-model trace data on arbitrary groups, independent
of the large root-coordinate record. No field-conclusion is stored. -/
structure RationalSourceModel {L : Type*} [Group L] (H : Type*) [Group H]
    {d : ℕ} (rho : Representation ℂ L (Fin d → ℂ)) where
  psiQ : Representation ℚ H (Fin d → ℚ)
  pi : L →* H
  kappa : L →* ℂˣ
  hkappa : ∀ l, kappa l ^ 2 = 1
  htrace : ∀ l, rho.character l = (kappa l : ℂ) *
    (coordinateScalarExtension (algebraMap ℚ ℂ) psiQ).character (pi l)

variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (S : Subgroup G)

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)

/-- Exactly the thirteen original nonlinear fields. Rational-model and
same-family Hecke data are separate dependent consumer arguments. -/
structure RawData (chi : Irr G) where
  J : Finset I
  hJ : J ⊆ b.support
  d : ℕ
  rho : Representation ℂ (C.levi J) (Fin d → ℂ)
  hirr : IsIrreducible rho
  hcusp : Cuspidal C J rho
  Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ)
  hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l
  hUS : C.radical b J ≤ S
  hSP : S ⊔ C.parabolic b J = ⊤
  hproper : C.parabolic b J < ⊤
  hirrS : IsIrreducible (rho.comp
    (Subgroup.inclusion (inf_le_left : C.levi J ⊓ S ≤ C.levi J)))
  hocc : Feit.characterInnerProduct
    (Representation.ind (Subgroup.subtype (C.parabolic b J))
      (standardInflated C (geo) J hJ rho)).character (chi : G → ℂ) ≠ 0

/-- Fill only the two field inclusions, preserving the exact remaining data. -/
def original_nonlinear_data
    (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
    (hproduct : ReducedWordProductSignature C p)
    (htwo : FixedBaseTwoSignature C p)
    (hunramified : FixedBaseUnramifiedSignature C p)
    (hequal : FixedBaseEqualDegreeSignature C p)
    (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    {H : Type*} [Group H] (chi : Irr G)
    (data : RawData C hstruct hroot hlevi F S chi)
    (source : RationalSourceModel H data.rho)
    (hecke : E7A1D6NonlinearHeckeFieldR55.HeckeData
      C hstruct hroot hlevi (k := k) data.J data.hJ data.rho) :
    E7A1D6RawBranchesFullCoverR55.NonlinearData C hstruct hroot hlevi F S chi := by
  have hsource : characterField data.rho.character = ⊥ :=
    E7A1D6NonlinearSourceFieldR55.original_source_field
      source.psiQ source.pi source.kappa source.hkappa data.rho source.htrace
  have hchi : chi.field ≤ characterField data.rho.character :=
    E7A1D6NonlinearHeckeFieldR55.original_constituent_field
      C hstruct hroot hlevi data.J data.hJ data.rho
      hconnected hproduct htwo hunramified hequal hG1 hG2 pin
      data.hirr data.hcusp fieldInput hecke chi data.hocc
  refine
    { J := data.J
      hJ := data.hJ
      d := data.d
      rho := data.rho
      hirr := data.hirr
      hcusp := data.hcusp
      Xi := data.Xi
      hext := data.hext
      hUS := data.hUS
      hSP := data.hSP
      hproper := data.hproper
      hirrS := data.hirrS
      hocc := data.hocc
      hSourceField := ?_
      hchiField := hchi.trans ((le_of_eq hsource).trans bot_le) }
  change characterField data.rho.character ≤ _
  exact (le_of_eq hsource).trans bot_le

end Feit.E7A1D6NonlinearFieldDataR55
