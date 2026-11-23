import Feit.CarterNormalizedCoefficientComparisonR18
import Feit.CarterFiniteModelExtremeDataR18
import Feit.CarterPositiveSupportUniquenessR16
import Feit.CarterPositiveGeneratorComparisonR18

/-! The SAME whole-Xi model gives one coinduced comparison, independent of
the ray. Every valid K normalization is carried to the original intrinsic
positive generator with the SAME rational parameter. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterFiniteModelGeneratorComparisonR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CarterGammaCanonicalReflectionR17 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13
open CyclicLiftQuotientR14 (carrier)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (J : Finset I) (phi : MulAut G) (n0 : G) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (Ξ : Representation ℂ (carrier phi (C.levi J) n0) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom phi (C.levi J) n0 l) = ρ l)
  (hirr : Representation.IsIrreducible ρ)
  (hB : BrauerRealisationInput (carrier phi (C.levi J) n0))
  (hgeo : LeviGeometry C) (hJ : J ⊆ b.support)

local notation "M" => model phi (C.levi J) n0 ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (M)
local notation "ρK" => lower phi (C.levi J) n0 ρ Ξ hext hirr hB
local notation "ρC" => coordinateScalarExtension (algebraMap K ℂ) (ρK)
local notation "e" => Representation.Equiv.symm
  (lowerComparison phi (C.levi J) n0 ρ Ξ hext hirr hB)
local notation "split" => hgeo.full b J hJ
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (ρK) (LeviSplit.projection (split)))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp ρ (LeviSplit.projection (split)))

local instance coinducedScalarComm : SMulCommClass K K CP :=
  smulCommClass_self K CP

def comparison : ℂ ⊗[K] CP ≃ₗ[ℂ] Representation.coindV
    (Subgroup.subtype (C.parabolic b J)) (MonoidHom.comp ρ (LeviSplit.projection (split))) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  exact CarterNormalizedCoefficientComparisonR18.comparison
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (split).disjoint (split).product (ρK) ρ (e)

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (longest : SubsystemLongestChoices C) (hproduct : ReducedWordProduct C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J ρ)

local notation "hqK" => CarterFiniteModelGammaR18.mapped_mem
  C J phi n0 ρ Ξ hext hirr hB hgeo longest q hq
local notation "wK" => chosenWeyl C hBN hroot hgeo longest J (ρC) q (hqK)
local notation "w" => chosenWeyl C hBN hroot hgeo longest J ρ q hq
local notation "hnK" => CarterSourceFieldCharacterR15.representative_normalizes
  C hBN hroot J (wK) (And.left (chosen_pair C hBN hroot hgeo longest J (ρC) q (hqK)))
local notation "ND" => CarterFiniteModelExtremeDataR18.NormalizationData
  C J phi n0 ρ Ξ hext hirr hB hgeo hJ

include hproduct pin in
theorem valid_matches (t : ND)
    (ht : CarterFiniteModelExtremeDataR18.Valid
      C J phi n0 ρ Ξ hext hirr hB hBN hroot hgeo longest hJ q hq t)
    (A : Representation.IntertwiningMap R R)
    (hA : A ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) (MonoidHom.comp ρ (LeviSplit.projection (split))) (C.representative (w)))
    (parameter : ℚ) (hparameter : 1 < parameter)
    (hquadA : A.toLinearMap * A.toLinearMap =
      ((parameter : ℂ) - 1) • A.toLinearMap + (parameter : ℂ) • 1) :
    (comparison C J phi n0 ρ Ξ hext hirr hB hgeo hJ).conj
      (t.2.2.2.baseChange ℂ) = A.toLinearMap ∧ t.2.2.1 = parameter := by
  letI : Representation.IsIrreducible ρ := hirr
  letI : Representation.IsIrreducible ρC :=
    lower_absolutely_irreducible phi (C.levi J) n0 ρ Ξ hext hirr hB
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (split).normal
  obtain ⟨hw, hS, hc, hp, heq, hquad, _⟩ := ht
  have hne : (w) ≠ 1 := by
    intro hwone
    have hout := CarterExtremePositiveNormalizationOverR17.representative_not_mem
      C hBN hroot hgeo longest J hJ (ρK) q (hqK) hproduct pin
    apply hout
    rw [hw, hwone]
    have hrep : C.representative 1 = (1 : G) := congrArg Subtype.val C.lift_one
    rw [hrep]
    exact (C.parabolic b J).one_mem
  exact CarterPositiveGeneratorComparisonR18.«matches»
    C hBN hproduct hroot hgeo pin J hJ (ρK) ρ (e)
    (w) (chosen_pair C hBN hroot hgeo longest J ρ q hq) hne
    (C.representative (wK)) (hnK) (congrArg C.representative hw)
    t.1 hS t.2.2.2 t.2.1 t.2.2.1 hp heq hquad
    A hA parameter hparameter hquadA

end Feit.CarterFiniteModelGeneratorComparisonR18
