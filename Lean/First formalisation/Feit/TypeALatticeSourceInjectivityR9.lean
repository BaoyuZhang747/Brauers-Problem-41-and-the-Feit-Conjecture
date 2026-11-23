import Feit.TypeALatticeProjectiveFixedR8
import Feit.RationalLatticeSourceInjectivityR9

/-! Injectivity of the constructed native type-A source-cokernel points.
The required perfect integer pairing is the already proved actual type-A
pairing, not a new premise. Surjectivity remains a separate obligation. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeALatticeSourceInjectivityR9
open TypeADiagonalLatticesR8 TypeADiagonalFrobeniusR8 TypeADiagonalPeriodR8
open TypeADiagonalTorusRepresentationR8 TypeALatticeProjectivePointsR8
variable (I : Type*) [Fintype I] [DecidableEq I] (e : Equiv.Perm I)
variable (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
variable (L : Type*) [Field L] (psi : SourceFiniteFieldConventionR5.Convention L p)
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b
local notation "f" => TypeADiagonalPeriodR8.characterEnd I e q
local notation "g" => TypeADiagonalPeriodR8.cocharacterEnd I e q

theorem characterValue_injective (i₀ : I) :
    Function.Injective (characterValue I e p k hk b L psi) :=
  RationalLatticeSourceInjectivityR9.points_injective (Character I) (Cocharacter I)
    (pairing I) ⟨pairing_injective I i₀,pairing_surjective I i₀⟩
    f g (orderOf e) (q^(orderOf e))
    (TypeARationalDiagonalR8.scalar_ne_one I e p k hk b)
    (character_order_period I e q) (pairing_adjoint I e q) L p psi
    (TypeARationalDiagonalR8.denominator_coprime I e p k hk b)

theorem torusPoint_injective (i₀ : I) :
    Function.Injective (torusPoint I e p k hk b L psi i₀) := by
  intro x y h
  apply characterValue_injective I e p k hk b L psi i₀
  have he := congrArg (projectiveEvaluation I Lˣ) h
  rw [torusPoint_evaluation,torusPoint_evaluation] at he
  exact congrArg Multiplicative.toAdd he

theorem projectivePoint_injective (i₀ : I) :
    Function.Injective (projectivePoint I e p k hk b L psi i₀) := by
  intro x y h
  apply torusPoint_injective I e p k hk b L psi i₀
  exact TypeAProjectiveDiagonalEmbeddingR8.embedding_injective I L h

variable [IsAlgClosed L] [CharP L p]

theorem fixedPointHom_injective (i₀ : I) :
    Function.Injective (TypeALatticeProjectiveFixedR8.fixedPointHom I e p k b L hk psi i₀) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  apply projectivePoint_injective I e p k hk b L psi i₀
  exact congrArg Subtype.val h

end Feit.TypeALatticeSourceInjectivityR9
