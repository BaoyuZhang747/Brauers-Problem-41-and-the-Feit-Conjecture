import Feit.BrauerRealisation
import Feit.CharacterHom
import Feit.CharacterTransport

/-!
# Actual cyclotomic realizations from supplied coefficient matrices

This is a transport theorem, not a splitting-field theorem. An actual
coefficient representation affording the prescribed complex character is
given. Its dimension follows from the trace at one; coordinate transport
and ordinary character equivalence give the requested realization.
-/

noncomputable section
namespace Feit.CyclotomicCharacterRealisation

variable {G : Type*} [Group G] [Finite G]

def ofTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : OrdinaryIrreducibleCharacter G)
    (R : Representation cyclotomicClosure G (ι → cyclotomicClosure))
    (hR : ∀ g, (R.character g : ℂ) = χ.character g) : CyclotomicCharacterRealisation χ := by
  have hd : Module.finrank cyclotomicClosure (ι → cyclotomicClosure) = χ.degree := by
    have h := hR 1
    rw [Representation.char_one, χ.character_one] at h
    exact_mod_cast h
  let E : (ι → cyclotomicClosure) ≃ₗ[cyclotomicClosure]
      (Fin χ.degree → cyclotomicClosure) :=
    LinearEquiv.ofFinrankEq _ _ (by simpa using hd)
  let R' : Representation cyclotomicClosure G (Fin χ.degree → cyclotomicClosure) :=
    (E.conjAlgEquiv cyclotomicClosure).toMonoidHom.comp R
  refine ⟨R', ?_⟩
  letI : Representation.IsIrreducible χ.representation := χ.irreducible
  apply Classical.choice
  apply Feit.nonempty_representationEquiv_of_character_eq_of_irreducible_left
  funext g
  rw [Feit.coordinateScalarExtension_character]
  have ht : R'.character g = R.character g := LinearMap.trace_conj' (R g) E
  exact (hR g).symm.trans (congrArg (fun z : cyclotomicClosure => (z : ℂ)) ht.symm)

/-- Reindex the acting group while retaining all coefficient matrices and
the supplied complex intertwining equivalence. -/
def pullbackEquiv {H : Type*} [Group H] [Finite H]
    {χ : OrdinaryIrreducibleCharacter G} (R : CyclotomicCharacterRealisation χ)
    (e : H ≃* G) : CyclotomicCharacterRealisation (χ.pullbackOfEquiv e) where
  representation := R.representation.comp e.toMonoidHom
  equivalence := .mk R.equivalence.toLinearEquiv
    (fun h => R.equivalence.isIntertwining' (e h))

end Feit.CyclotomicCharacterRealisation
