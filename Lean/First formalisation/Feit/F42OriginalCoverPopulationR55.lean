import Feit.F42FaithfulOriginalPopulationR55
import Feit.F4OriginalSourceConditionR54
import Feit.G2OriginalKernelCoverR54
import Feit.PrimeCentreNonfaithfulKernelR54

/-! The actual double-cover attachment after the exact faithful table
population. The nonfaithful character is descended along the SAME universal
cover projection, after its kernel containment has been proved. Only raw
ordinary F4 data for that literal descended character remain an internal
population obligation. No quotient pair or source condition is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.F42OriginalCoverPopulationR55
open F42FaithfulOriginalPopulationR55 F42FaithfulTableFieldsR55

variable {N S E : Type} [Group N] [Group S] [Group E] [Finite N]
  [IsSimpleGroup S]
  (C : UniversalPerfectCentralCover N S) (hS : Subgroup.center S = ⊥)
  (G : Geometry N E)

/-- Reuse the existing ordinary descent on exactly the derived kernel. The
retained prime-centre theorem includes the top kernel/trivial character. -/
def descendedCharacter (rho : OrdinaryIrreducibleCharacter N)
    (hnon : ¬ Function.Injective rho.representation) : Irr S :=
  G2OriginalKernelCoverR54.quotientCharacter C rho
    (PrimeCentreNonfaithfulKernelR54.projection_kernel_le_two_or_three
      C hS rho (Or.inl G.center_order) hnon)

/-- Construct the ordinary quotient pair first and inflate its same trace
and full stabilizer to the prescribed nonfaithful cover character. -/
theorem nonfaithful_relation (rho : OrdinaryIrreducibleCharacter N)
    (hnon : ¬ Function.Injective rho.representation)
    (D : F4OriginalSourceConditionR54.RawCase S (descendedCharacter C hS G rho hnon)) :
    Nonempty (CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer) := by
  obtain ⟨P⟩ := F4OriginalSourceConditionR54.full_stabilizer
    (descendedCharacter C hS G rho hnon) D
  refine ⟨OriginalFullCoverInflationR54.realization C hS
    (descendedCharacter C hS G rho hnon).realization P rho ?_⟩
  intro u
  exact (G2OriginalKernelCoverR54.quotient_character C rho
    (PrimeCentreNonfaithfulKernelR54.projection_kernel_le_two_or_three
      C hS rho (Or.inl G.center_order) hnon) u).symm

variable [Nontrivial N] [Finite E] (T : TableData G)

include T in
/-- Faithful characters are populated by the precise 75-row dictionary;
the other branch uses raw data on the actual descended character only. -/
theorem full_stabilizer (periods : PeriodInputs)
    (hB : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H)
    (rho : OrdinaryIrreducibleCharacter N)
    (D : ∀ hnon : ¬ Function.Injective rho.representation,
      Nonempty (F4OriginalSourceConditionR54.RawCase S (descendedCharacter C hS G rho hnon))) :
    Nonempty (CyclotomicMatchedPairRealization N rho rho.automorphismStabilizer) := by
  classical
  letI : Group.IsPerfect N := C.perfect
  by_cases hf : Function.Injective rho.representation
  · exact F42FaithfulOriginalPopulationR55.original_faithful_relation
      G T periods hB rho hf
  · obtain ⟨d⟩ := D hf
    exact nonfaithful_relation C hS G rho hf d

include T in
/-- Apply the retained full-preimage restriction after both actual cover
branches; this does not assert population of the ordinary quotient data. -/
theorem source_condition (periods : PeriodInputs)
    (hB : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H)
    (D : ∀ (rho : OrdinaryIrreducibleCharacter N)
      (hnon : ¬ Function.Injective rho.representation),
      Nonempty (F4OriginalSourceConditionR54.RawCase S (descendedCharacter C hS G rho hnon))) :
    CyclotomicSourceCondition N := by
  apply TypeASourceTransportR43.sourceCondition_of_fullStabilizer
  intro rho
  exact full_stabilizer C hS G T periods hB rho (D rho)

/-- Attach the given finite universal cover itself. Identifying its table
dictionary and populating its ordinary quotient remain original obligations. -/
theorem has_source (S : NonabelianFiniteSimpleGroup.{0}) (C : FiniteUniversalCover S)
    (hS : Subgroup.center S.Carrier = ⊥) (E : Type) [Group E] [Finite E]
    (G : Geometry C.Carrier E) (T : TableData G) (periods : PeriodInputs)
    (hB : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H)
    (D : ∀ (rho : OrdinaryIrreducibleCharacter C.Carrier)
      (hnon : ¬ Function.Injective rho.representation),
      Nonempty (F4OriginalSourceConditionR54.RawCase S.Carrier
        (descendedCharacter C.cover hS G rho hnon))) : HasCyclotomicSource S := by
  letI : Nontrivial C.Carrier := C.cover.surjective.nontrivial
  exact ⟨C, source_condition C.cover hS G T periods hB D⟩

end Feit.F42OriginalCoverPopulationR55
