import Feit.CarterReturnRealizationDataR22
import Feit.RetainedFiveProofsR23

/-! A small proof interface for a supplied original realization Data.
It exposes only the five facts used by the constituent-family consumer.
All data, both realizations and their full square stay in the original record.
The projection proof is stated before any principal/Frobenius specialization. -/
noncomputable section
namespace Feit.CarterReturnRealizationFactsR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 ParabolicLeviProjectionR13
open CarterGammaCoxeterPresentationR17 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 PositiveExtremeRayR17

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
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J)
      (CarterSourceFieldCharacterR15.representative_normalizes C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) J u hu)
    CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)
  (data : CarterReturnRealizationDataR22.Data
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl W)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "X₀" => MonoidHom.comp rho
  (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))
local notation "K" => FiniteCyclotomicRealisation.field
  (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)
local notation "mat" => matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C)
  J rho (Sigma.fst data.core.shape)
  (Subtype.val (Sigma.fst (Sigma.snd data.core.shape)))
  (Subtype.property (Sigma.fst (Sigma.snd data.core.shape)))

/-- The same five propositions instantiate the abstract proof-only record. -/
abbrev TensorFacts : Prop :=
  RetainedFiveProofsR23.FiveProofs
    (∀ q ∈ data.core.shape.1, ExtremePositiveRay
    (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q)
    (∀ i : data.core.shape.1,
    data.core.A i ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J) (X₀)
      (C.representative (chosenWeyl C (hBN) (hroot hstruct) (hg)
        (allBaseChoices C) J rho i (data.core.shape.2.1.val i i.property))) ∧
    data.core.A i ≠ 0 ∧ 1 < data.core.param i ∧
    (data.core.A i).toLinearMap * (data.core.A i).toLinearMap =
      ((data.core.param i : ℂ) - 1) • (data.core.A i).toLinearMap +
        (data.core.param i : ℂ) •
          (1 : Module.End ℂ (Representation.coindV (C.parabolic b J).subtype (X₀))) ∧
    LinearIndependent ℂ ![(data.core.A i).toLinearMap, 1])
    (data.core.Q.val = CarterOriginalCorrectedPeriodR16.corrected C (hBN)
    (hroot hstruct) (hg) F J hJ u hu rho Xi hext W.extension.z)
    (∀ i : data.core.shape.1, data.core.Q.val.comp
    ((data.core.A i).toLinearMap.comp data.core.Q.inv) =
      (data.core.A (data.core.tau i)).toLinearMap)
    (fun rays => ∀ i : data.core.shape.1,
    (data.realizations.Psi (CoxeterHeckePresentationR2.generator K (mat)
      (fun i : data.core.shape.1 => (data.core.param i : K)) i)).toLinearMap =
        (W.normalizations.data ⟨i.val, data.core.shape.2.1.val i i.property, rays i i.property⟩).2.2.2)

/-- Project the minimal consumer interface at the general original Data level. -/
theorem tensorFacts : TensorFacts
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (F := F) (J := J) (hJ := hJ) (u := u) (hu := hu) (rho := rho)
    (hirr := hirr) (Xi := Xi) (hext := hext) (hB := hB)
    (r := r) (horder := horder) (hweyl := hweyl) (W := W) (data := data) := by
  have h := data.facts
  dsimp only [CarterReturnRealizationDataR22.Facts] at h
  have hf := RetainedFiveProofsR23.select h
  exact hf

end Feit.CarterReturnRealizationFactsR23
