import Feit.FiniteCyclicCarrierGeometry
import Feit.FiniteCyclicCarrierReturn
import Feit.FiniteCyclicCentralCharacter

/-! The exact cyclic-generator criterion fin:cyclic-general. The original
upper representation is retained, and the lower line and all matched-pair
clauses are constructed. The generator test is the source's explicit test
on the unique return of the actual prescribed extension. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.FiniteCyclicMatching

open FiniteCyclicCarrier

variable {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
  (hZT : Subgroup.centralizer (T : Set E) ≤ T)
  (ρ : OrdinaryIrreducibleCharacter T)
  (X : CharacterExtensions T (Irr.ofOrdinary ρ))
  {r : ℕ} (R : Representation cyclotomicClosure E (Fin r → cyclotomicClosure))
  (hR : ∀ e : E, (R.character e : ℂ) = X e)


include hR in
omit [Finite E] [T.Normal] in
theorem normal_trace (t : T) : (R.character (t : E) : ℂ) = ρ.character t :=
  (hR (t : E)).trans (X.property t)

def carrierLine (h : E) (c : ℂˣ)
    (hpower : ∀ j : ℕ, ∀ hj : h ^ j ∈ (Subgroup.centralizer (T : Set E)), c ^ j = (FiniteCyclicCentralCharacter.line T hZT ρ) ⟨h ^ j, hj⟩) :
    carrier (Subgroup.centralizer (T : Set E)) h →* ℂˣ :=
  line (Subgroup.centralizer (T : Set E)) h (FiniteCyclicCentralCharacter.line T hZT ρ) c (FiniteCyclicCentralCharacter.line_invariant T hZT ρ R
    (normal_trace T ρ X R hR) h) hpower

def baseField (h : E) (c : ℂˣ) : IntermediateField ℚ ℂ :=
  valueField (Subgroup.centralizer (T : Set E)) (FiniteCyclicCentralCharacter.line T hZT ρ) (c ^ orderOf (QuotientGroup.mk' T h))

variable (h : E) (c : ℂˣ)
  (hpower : ∀ j : ℕ, ∀ hj : h ^ j ∈ (Subgroup.centralizer (T : Set E)), c ^ j = (FiniteCyclicCentralCharacter.line T hZT ρ) ⟨h ^ j, hj⟩)

include hpower in
theorem normal_field :
    (alpha T (Subgroup.centralizer (T : Set E)) h (carrierLine T hZT ρ X R hR h c hpower)).field =
      baseField T hZT ρ h c :=
  alpha_line_field T (Subgroup.centralizer (T : Set E)) h hZT (FiniteCyclicCentralCharacter.line T hZT ρ) c _ hpower

include hR hpower in
theorem base_le_closure : baseField T hZT ρ h c ≤ cyclotomicClosure := by
  rw [← normal_field T hZT ρ X R hR h c hpower]
  exact (alpha T (Subgroup.centralizer (T : Set E)) h (carrierLine T hZT ρ X R hR h c hpower)).hasCyclotomicConductor.le_closure

def generatorRatio (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : ℂˣ :=
  rootRatio (Subgroup.centralizer (T : Set E)) h (FiniteCyclicCentralCharacter.line T hZT ρ) c (FiniteCyclicCentralCharacter.line_invariant T hZT ρ R
    (normal_trace T ρ X R hR) h) hpower σ

theorem generatorRatio_coe (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    (generatorRatio T hZT ρ X R hR h c hpower σ : ℂ) =
      (σ (LinearCharacterGalois.closure (carrierLine T hZT ρ X R hR h c hpower)
        (generator (Subgroup.centralizer (T : Set E)) h) : cyclotomicClosure) : ℂ) / (c : ℂ) := by
  simp only [generatorRatio, rootRatio, Units.val_div_eq_div_val, Units.coe_map]
  rfl

variable (hρ : ρ.field ≤ baseField T hZT ρ h c) (hE : BrauerRealisationInput E)

/-- Literal source generator test, with the uniquely constructed extension return. -/
def GeneratorTest : Prop :=
  ∀ σ : (IntermediateField.restrict (base_le_closure T hZT ρ X R hR h c hpower)).fixingSubgroup,
    CyclicNormExtensionReturns.returnLine T (Irr.ofOrdinary ρ) X
      (baseField T hZT ρ h c) (base_le_closure T hZT ρ X R hR h c hpower) hρ hE σ
        (QuotientGroup.mk' T h) = generatorRatio T hZT ρ X R hR h c hpower σ.val

theorem common_returns (htest : GeneratorTest T hZT ρ X R hR h c hpower hρ hE)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure
      (alpha T (Subgroup.centralizer (T : Set E)) h (carrierLine T hZT ρ X R hR h c hpower)).field σ) :
    Nonempty (CyclotomicCommonReturn T (carrier (Subgroup.centralizer (T : Set E)) h) R
      (CyclotomicLinearCharacter.representation (carrierLine T hZT ρ X R hR h c hpower)) σ) := by
  have hfix : FixesFieldInCyclotomicClosure (baseField T hZT ρ h c) σ := by
    simpa only [normal_field T hZT ρ X R hR h c hpower] using hσ
  let hK := base_le_closure T hZT ρ X R hR h c hpower
  let δ : (IntermediateField.restrict hK).fixingSubgroup :=
    ⟨σ, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      (fun z hz => hfix z ((IntermediateField.mem_restrict hK z).mp hz))⟩
  have hnu : LinearCharacterGalois.coefficient σ (FiniteCyclicCentralCharacter.line T hZT ρ) = (FiniteCyclicCentralCharacter.line T hZT ρ) :=
    coefficient_fixed_of_field (Subgroup.centralizer (T : Set E)) (FiniteCyclicCentralCharacter.line T hZT ρ) (baseField T hZT ρ h c) le_sup_left σ hfix
  have hY := coefficient_line_return (Subgroup.centralizer (T : Set E)) h T hZT (FiniteCyclicCentralCharacter.line T hZT ρ) c
    (FiniteCyclicCentralCharacter.line_invariant T hZT ρ R (normal_trace T ρ X R hR) h)
    hpower σ
    (CyclicNormExtensionReturns.returnLine T (Irr.ofOrdinary ρ) X
      (baseField T hZT ρ h c) hK hρ hE δ) hnu (htest δ)
  exact CyclicNormCommonReturn.commonReturn T (Irr.ofOrdinary ρ) X
    (baseField T hZT ρ h c) hK hρ hE R hR (carrier (Subgroup.centralizer (T : Set E)) h)
    (carrierLine T hZT ρ X R hR h c hpower) δ hY

/-- Complete fin:cyclic-general, conditional only on the precise Brauer
realization input used for actual Galois conjugation of ordinary characters. -/
theorem exists_matched_pair
    (hgen : Subgroup.zpowers (QuotientGroup.mk' T h) = ⊤)
    (hproper : carrier (Subgroup.centralizer (T : Set E)) (h ^ orderOf (QuotientGroup.mk' T h)) < T)
    (htest : GeneratorTest T hZT ρ X R hR h c hpower hρ hE) :
    ∃ P : CyclotomicMatchedPairData T (carrier (Subgroup.centralizer (T : Set E)) h) ρ (conjugationImage T),
      P.alpha = alpha T (Subgroup.centralizer (T : Set E)) h (carrierLine T hZT ρ X R hR h c hpower) ∧
      P.alpha.field = baseField T hZT ρ h c ∧
      P.upperDimension = r ∧ HEq P.upper R ∧ P.lowerDimension = 1 ∧
      HEq P.lower (CyclotomicLinearCharacter.representation
        (carrierLine T hZT ρ X R hR h c hpower)) ∧
      T ⊓ carrier (Subgroup.centralizer (T : Set E)) h = carrier (Subgroup.centralizer (T : Set E)) (h ^ orderOf (QuotientGroup.mk' T h)) := by
  let Y := carrierLine T hZT ρ X R hR h c hpower
  let geom := geometry T (Subgroup.centralizer (T : Set E)) h hZT hgen hproper le_rfl
  let P := cyclotomicMatchedPairOfRepresentations T (carrier (Subgroup.centralizer (T : Set E)) h) ρ (alpha T (Subgroup.centralizer (T : Set E)) h Y)
    geom R (CyclotomicLinearCharacter.representation Y)
    (normal_trace T ρ X R hR) (lower_affords T (Subgroup.centralizer (T : Set E)) h Y)
    (LinearCharacterGalois.closure (FiniteCyclicCentralCharacter.line T hZT ρ))
    (FiniteCyclicCentralCharacter.scalar T hZT ρ R (normal_trace T ρ X R hR))
    (lower_scalar (Subgroup.centralizer (T : Set E)) h (FiniteCyclicCentralCharacter.line T hZT ρ) c _ hpower)
    (common_returns T hZT ρ X R hR h c hpower hρ hE htest)
  refine ⟨P, rfl, normal_field T hZT ρ X R hR h c hpower, rfl, HEq.rfl, rfl, HEq.rfl, ?_⟩
  rw [inf_comm]
  exact intersection (Subgroup.centralizer (T : Set E)) h T hZT

end Feit.FiniteCyclicMatching
