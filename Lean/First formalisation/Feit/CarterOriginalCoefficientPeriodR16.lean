import Feit.CyclicLiftCorrectedEmbeddingR16
import Feit.CarterOriginalCorrectedConclusionR16

/-! The original corrected operator over an actual coefficient field has the
field-action period. Its complex period is proved from the original Carter
inputs, then reflected through faithful coefficient inclusion. The entire Xi
is extended entrywise; existence of this smaller-field model is separate. -/
noncomputable section
namespace Feit.CarterOriginalCoefficientPeriodR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CarterTransportedBaseR15
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterOriginalCorrectedPeriodR16 (target_subset original_parabolic_map original_radical_map)
open CyclicLiftSourceTransportR14 (action lowerHom)
open CyclicLiftGeometryR14 (lift)
open ParabolicLeviProjectionR13 (inflate)

variable {G I X Y K : Type*} [Group G] [Fintype G] [Fintype I]
  [Field K] [CharZero K] [Algebra K ℂ]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (J : Finset I) (hJ : J ⊆ b.support)
  {d : ℕ} (ρ : Representation K (C.levi J) (Fin d → K))

def inflated : Representation K (C.parabolic b J) (Fin d → K) :=
  ρ.comp (hgeo.full b J hJ).projection

abbrev space := Representation.coindV (C.parabolic b J).subtype
  (inflated C hgeo J hJ ρ)

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (u : D.W) (hu : C.imageSimple u J = J)
  (Ξ : Representation K
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → K))
  (hext : ∀ l : C.levi J,
    Ξ (lowerHom F.phi (C.levi J) (C.representative u) l) = ρ l)

def corrected (z : ℚ) : Module.End K (space C hgeo J hJ ρ) := by
  let h := hgeo.full b J hJ
  let h' := hgeo.full (movedBase C u b) J (target_subset C J hJ u hu)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  letI : ((C.radical (movedBase C u b) J).subgroupOf
    (C.parabolic (movedBase C u b) J)).Normal := h'.normal
  exact CyclicLiftCorrectedCarrierR14.corrected
    (C.levi J) (C.parabolic b J) (C.radical b J)
    (C.parabolic (movedBase C u b) J) (C.radical (movedBase C u b) J)
    le_sup_left le_sup_right h.disjoint h.product
    le_sup_left le_sup_right h'.disjoint h'.product ρ F.phi (C.representative u)
    (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J u hu)
    Ξ hext (original_parabolic_map C hBN hroot F J u hu)
    (by
      intro x hx
      rw [← original_radical_map C hBN hroot F J u hu]
      exact ⟨x, hx, rfl⟩)
    (z ^ C.coxeter.length u)

theorem corrected_period_of_geometry
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (hirr : Representation.IsIrreducible (coordinateScalarExtension (algebraMap K ℂ) ρ))
    (hcusp : Cuspidal C J (coordinateScalarExtension (algebraMap K ℂ) ρ))
    (hpositive : Set.MapsTo (relativeEquiv C J u hu)
      (positiveRelativeGamma C hgeo longest J (coordinateScalarExtension (algebraMap K ℂ) ρ))
      (positiveRelativeGamma C hgeo longest J (coordinateScalarExtension (algebraMap K ℂ) ρ)))
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    corrected C hgeo J hJ ρ hBN hroot F u hu Ξ hext z ^ r = 1 := by
  let h := hgeo.full b J hJ
  let h' := hgeo.full (movedBase C u b) J (target_subset C J hJ u hu)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := h.normal
  letI : ((C.radical (movedBase C u b) J).subgroupOf
    (C.parabolic (movedBase C u b) J)).Normal := h'.normal
  have hp := CarterOriginalCorrectedPeriodR16.corrected_period C hBN hroot hgeo F J hJ u hu
    (coordinateScalarExtension (algebraMap K ℂ) ρ)
    (coordinateScalarExtension (algebraMap K ℂ) Ξ)
    (CyclicLiftCorrectedEmbeddingR16.mapped_hext
      (F := ℂ) (C.levi J) ρ F.phi (C.representative u) Ξ hext)
    longest htwo hunramified hequal hproduct hcomm hG1 hG2 hirr hcusp hpositive
    r horder hweyl z hz
  apply CyclicLiftCorrectedEmbeddingR16.period_reflect (F := ℂ)
    (C.levi J) (C.parabolic b J) (C.radical b J)
    (C.parabolic (movedBase C u b) J) (C.radical (movedBase C u b) J)
    le_sup_left le_sup_right h.disjoint h.product
    le_sup_left le_sup_right h'.disjoint h'.product ρ F.phi (C.representative u)
    (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J u hu)
    Ξ hext (original_parabolic_map C hBN hroot F J u hu)
    (by
      intro x hx
      rw [← original_radical_map C hBN hroot F J u hu]
      exact ⟨x, hx, rfl⟩)
    (z ^ C.coxeter.length u) r
  dsimp only [CarterOriginalCorrectedPeriodR16.corrected,
    CarterOriginalBaseFactProposalsR14.standardInducedSpace,
    CarterOriginalBaseFactProposalsR14.standardInflated,
    CarterOffGammaRawReverseR15.standardGeometry,
    CarterSplitRootCarrierR14.LeviSplit.projection,
    ParabolicLeviProjectionR13.inflate,
    CarterSplitRootCarrierR14.RootCoordinates.parabolic] at hp ⊢
  exact hp

variable (hstruct : StructuralDomain C p)
  (hroot' : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)

local notation "hg" => original_geometry C hstruct hroot' hlevi

variable (hirr : Representation.IsIrreducible (coordinateScalarExtension (algebraMap K ℂ) ρ))
  (hcusp : Cuspidal C J (coordinateScalarExtension (algebraMap K ℂ) ρ))
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot' hlevi) (allBaseChoices C) J
      (coordinateScalarExtension (algebraMap K ℂ) ρ))
    (positiveRelativeGamma C (original_geometry C hstruct hroot' hlevi) (allBaseChoices C) J
      (coordinateScalarExtension (algebraMap K ℂ) ρ)))

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive in
theorem corrected_period (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    corrected C (hg) J hJ ρ hstruct.2.2.2.2.1 (hroot' hstruct) F u hu Ξ hext z ^ r = 1 := by
  obtain ⟨htwo', hunramified', hequal'⟩ :=
    original_fixed_facts C hstruct htwo hunramified hequal (hg)
  exact corrected_period_of_geometry C (hg) J hJ ρ hstruct.2.2.2.2.1
    (hroot' hstruct) F u hu Ξ hext (allBaseChoices C)
    htwo' hunramified' hequal' (hproduct hstruct) hstruct.2.2.2.2.2.2
    (hG1 hstruct) (hG2 hstruct) hirr hcusp hpositive r horder hweyl z hz

end Feit.CarterOriginalCoefficientPeriodR16
