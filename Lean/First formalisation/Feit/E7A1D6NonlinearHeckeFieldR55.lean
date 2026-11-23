import Feit.CarterOriginalSimpleFamilyR55
import Feit.CarterOriginalWeylParameterScopeR55
import Feit.CarterOriginalNormalizedFullHeckeR55
import Feit.CarterOriginalPrescribedConstituentFieldR28
import Feit.CarterConnectedCentreFixedPairR28
import Feit.E7A1B2CoxeterApplicabilityR55

/-! SAME nonlinear source and actual A1 times B2 relative generators.
Construct the simple family, system, exponents and full commutant before
applying the retained constituent-field theorem. No source or constituent
rationality, full Hecke equivalence or parameter-scope outcome is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6NonlinearHeckeFieldR55
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterOriginalNormalizedHeckeInputR28 HeckePrescribedSplittingInputR28
open CarterConnectedCentreFixedPairR28

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k]
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "longest" => allBaseChoices C
local notation "Rind" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "family" => CarterOriginalSimpleFamilyR55.original_simple_family
  C (hBN) (root) (hg) (longest) J hJ rho
/-- Original operator and root identification on the single selected family. -/
structure HeckeData where
  A : (family).T → IntertwiningMap (Rind) (Rind)
  param : (family).T → ℚ
  hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
    J hJ rho (family).T (family).hT (family).hlin A param
  generatorIndex : (family).T ≃ Fin 3
  matrixEntries : ∀ i j, (CarterGammaCoxeterPresentationR17.matrix   C (hBN) (root) (hg) (longest) J rho (family).T (family).hT (family).hlin) i j =
    E7A1B2CoxeterApplicabilityR55.relativeCoxeter (generatorIndex i) (generatorIndex j)
  hPower : CarterGammaFieldPowerInputR28.PositiveIntegralFieldPowers
    (Fintype.card k) param
  hsplit : ∀ a : (family).T → ℕ,
    PrescribedSplittingInput (CarterGammaCoxeterSystemR18.system   C (hBN) (root) (hg) (longest) J hJ rho (family).T (family).hT (family).hlin     (family).hextreme (family).hgenerate) (Fintype.card k) a param

theorem original_constituent_field
    (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
    (hproduct : ReducedWordProductSignature C p)
    (htwo : FixedBaseTwoSignature C p)
    (hunramified : FixedBaseUnramifiedSignature C p)
    (hequal : FixedBaseEqualDegreeSignature C p)
    (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
    (pin : SplitFieldPinning C k) (hirr : IsIrreducible rho)
    (hcusp : Cuspidal C J rho)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (data : HeckeData C hstruct hroot hlevi (k := k) J hJ rho)
    (chi : Irr G)
    (hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b J))
        (standardInflated C (geo) J hJ rho)).character
      (chi : G → ℂ) ≠ 0) : chi.field ≤ characterField rho.character := by
  letI : IsIrreducible rho := hirr
  have hEdges : ∀ i j : (family).T, i ≠ j →
      (CarterGammaCoxeterPresentationR17.matrix   C (hBN) (root) (hg) (longest) J rho (family).T (family).hT (family).hlin) i j = 2 ∨ (CarterGammaCoxeterPresentationR17.matrix   C (hBN) (root) (hg) (longest) J rho (family).T (family).hT (family).hlin) i j = 3 ∨ (CarterGammaCoxeterPresentationR17.matrix   C (hBN) (root) (hg) (longest) J rho (family).T (family).hT (family).hlin) i j = 4 ∨ (CarterGammaCoxeterPresentationR17.matrix   C (hBN) (root) (hg) (longest) J rho (family).T (family).hT (family).hlin) i j = 6 := by
    intro i j hij
    have h := E7A1B2CoxeterApplicabilityR55.relative_off_diagonal
      (data.generatorIndex i) (data.generatorIndex j)
      (fun he => hij (data.generatorIndex.injective he))
    rcases h with h | h
    · exact Or.inl ((data.matrixEntries i j).trans h)
    · exact Or.inr (Or.inr (Or.inl ((data.matrixEntries i j).trans h)))
  obtain ⟨a, ha⟩ := CarterOriginalWeylParameterScopeR55.exists_same_scope
    C (hBN) (root) (hg) (longest) J hJ rho
    (family).T (family).hT (family).hlin (family).hextreme (family).hgenerate
    (k := k) data.A data.param data.hfamily data.hPower hEdges
  obtain ⟨ht, hu, he⟩ := original_fixed_facts C hstruct htwo hunramified hequal (hg)
  have hwhole := hconnected.whole J hJ d rho hirr hcusp
  have hPhi := CarterOriginalNormalizedFullHeckeR55.exists_same_full_realization
    C (hBN) (root) (hg) (longest) ht hu he pin
    (hproduct hstruct) hstruct.2.2.2.2.2.2 hstruct hG1 hG2
    J hJ rho hcusp (family).T (family).hT (family).hextreme (family).hgenerate
    (family).hlin hwhole data.A data.param data.hfamily
  have hfull : ∃ Phi : CoxeterHeckePresentationR2.Algebra ℂ (CarterGammaCoxeterPresentationR17.matrix   C (hBN) (root) (hg) (longest) J rho (family).T (family).hT (family).hlin)
      (fun i : (family).T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (data.param i : (⊥ : IntermediateField ℚ ℂ))) ≃ₐ[ℂ]
        IntertwiningMap (Rind) (Rind),
      ∀ i : (family).T, Phi (CoxeterHeckePresentationR2.generator ℂ (CarterGammaCoxeterPresentationR17.matrix   C (hBN) (root) (hg) (longest) J rho (family).T (family).hT (family).hlin)
        (fun j : (family).T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
          (data.param j : (⊥ : IntermediateField ℚ ℂ))) i) = data.A i := by
    have hparam :
        (fun i : (family).T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
          (data.param i : (⊥ : IntermediateField ℚ ℂ))) =
        (fun i : (family).T => (data.param i : ℂ)) :=
      funext fun i => map_ratCast (algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ) (data.param i)
    rw [hparam]
    exact hPhi
  obtain ⟨Phi, hgenerator⟩ := hfull
  have hind : (Representation.ind (Subgroup.subtype (C.parabolic b J))
      (standardInflated C (geo) J hJ rho)).character = (Rind).character :=
    Representation.char_iso (FiniteIndexInductionEquiv.equiv
      (C.parabolic b J) (standardInflated C (geo) J hJ rho))
  have hoc : characterInnerProduct (chi : G → ℂ) (Rind).character ≠ 0 := by
    rw [characterInnerProduct_comm, ← hind]
    exact hocc
  exact (CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
    C (hBN) (hproduct hstruct) (root) (hg) pin (longest) J hJ rho
    (family).T (family).hT (family).hlin data.A data.param data.hfamily
    (CarterGammaCoxeterSystemR18.system   C (hBN) (root) (hg) (longest) J hJ rho (family).T (family).hT (family).hlin     (family).hextreme (family).hgenerate) a ha (data.hsplit a) fieldInput
    (Or.inr ⟨E7A1B2CoxeterApplicabilityR55.original_no_exceptional_components
      (CarterGammaCoxeterPresentationR17.matrix   C (hBN) (root) (hg) (longest) J rho (family).T (family).hT (family).hlin) data.generatorIndex,
      E7A1B2CoxeterApplicabilityR55.original_parameter_parity
        (CarterGammaCoxeterPresentationR17.matrix   C (hBN) (root) (hg) (longest) J rho (family).T (family).hT (family).hlin) a data.generatorIndex data.matrixEntries⟩)
    Phi hgenerator chi hoc).2

end Feit.E7A1D6NonlinearHeckeFieldR55
