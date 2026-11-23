import Feit.G2OriginalSourceConditionR54
import Feit.OriginalFullCoverInflationR54
import Feit.ComponentQuotientDescent

/-! The actual kernel-contained G2 cover branch. The descended character is
constructed from the original representation on its same coordinate space.
Its raw G2 data build the quotient pair before upward full-actor inflation.
No quotient matched pair is supplied as a raw hypothesis. Actual exceptional
cover identification and kernel containment remain original obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.G2OriginalKernelCoverR54

variable {U S : Type} [Group U] [Group S] [Finite U]
  (C : UniversalPerfectCentralCover U S) (hS : Subgroup.center S = ⊥)
  (chi : OrdinaryIrreducibleCharacter U)
  (hker : C.projection.ker ≤ chi.representation.ker)

/-- The same representation descends along the literal cover projection. -/
def quotientCharacter : Irr S :=
  Irr.ofOrdinary (chi.descend C.projection C.surjective hker)

/-- The auxiliary Irr realization retains the exact prescribed trace. -/
theorem quotient_character (u : U) :
    (quotientCharacter C chi hker).realization.character (C.projection u) =
      chi.character u := by
  rw [Irr.realization_character]
  exact chi.descend_character_apply C.projection C.surjective hker u

include hS in
/-- Build the quotient from raw inputs, then inflate to the same cover character. -/
theorem relation
    (D : G2OriginalSourceConditionR54.RawCase S (quotientCharacter C chi hker)) :
    Nonempty (CyclotomicMatchedPairRealization U chi chi.automorphismStabilizer) := by
  obtain ⟨P⟩ := G2OriginalSourceConditionR54.full_stabilizer
    (quotientCharacter C chi hker) D
  exact ⟨OriginalFullCoverInflationR54.realization C hS
    (quotientCharacter C chi hker).realization P chi
    (fun u => (quotient_character C chi hker u).symm)⟩

end Feit.G2OriginalKernelCoverR54
