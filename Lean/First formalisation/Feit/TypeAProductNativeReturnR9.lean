import Feit.TypeAProductCyclicMatrixR9
import Feit.TypeAProductReturnPeriodR9

/-! A fully arithmetic native source-to-return point map. Both the cycle
and return scalar periods are derived from their actual permutations.
The SAME psi and literal total-pullback class give coordinate zero of the
actual LEFT matrix word, with injectivity and return fixedness. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductNativeReturnR9
open TypeADiagonalLatticesR8 TypeADiagonalTorusRepresentationR8
open TypeAProductReturnPeriodR9 TypeAProductLatticePointsR9
open TypeAProjectiveDiagonalEmbeddingR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (e : ℕ→Equiv.Perm I) (r : ℕ)
variable (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
variable (L : Type*) [Field L] (psi : SourceFiniteFieldConventionR5.Convention L p)
local notation "J" => Fin (r+1)
local notation "v" => TypeAProjectiveDualWordR9.successor r
local notation "es" => (fun j : Fin (r+1)=>e (Fin.val j))
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b
local notation "n" => orderOf (prefixPermutation I e (r+1))
local notation "d" => q^((r+1)*n)

def returnPoint (i₀ : I) (x : Cokernel J I v es p k b) : ProjectiveDiagonal I Lˣ :=
  TypeAProductCyclicPointsR9.returnPoint I e r p k b n d
    (return_scalar_ne_one I e p k hk b r) (return_scalar_period I e q r)
    L psi (return_denominator_coprime I e p k hk b r) i₀
    (TypeAProductCyclicLatticeR9.cokernelMap I e q r x)

include hk in
theorem returnPoint_eq_zero (i₀ : I) (x : Cokernel J I v es p k b) :
    returnPoint I e r p k hk b L psi i₀ x=point J I v es p k hk b L psi i₀ x 0 :=
  (TypeAProductCyclicPointsR9.point_zero I e r p k hk b n d
    (return_scalar_ne_one I e p k hk b r) (return_scalar_period I e q r)
    L psi (return_denominator_coprime I e p k hk b r) i₀ x).symm

variable [IsAlgClosed L] [CharP L p]

include hk in
theorem embedding_eq_matrix_return (i₀ : I) (x : Cokernel J I v es p k b) :
    embedding I L (returnPoint I e r p k hk b L psi i₀ x)=
      (TypeAProductNativeMatrixR9.returnPoint I p k hk b L psi r es i₀ x).val :=
  (TypeAProductCyclicMatrixR9.returnPoint_eq_embedding I e r p k hk b n d
    (return_scalar_ne_one I e p k hk b r) (return_scalar_period I e q r)
    L psi (return_denominator_coprime I e p k hk b r) i₀ x).symm

include hk in
theorem returnPoint_injective (i₀ : I) :
    Function.Injective (returnPoint I e r p k hk b L psi i₀) := by
  intro x z h
  apply TypeAProductNativeMatrixR9.returnPoint_injective I p k hk b L psi r es i₀
  apply Subtype.ext
  rw [←embedding_eq_matrix_return,←embedding_eq_matrix_return,h]

include hk in
theorem embedded_return_fixed (i₀ : I) (x : Cokernel J I v es p k b) :
    TypeAProjectiveOppositeCycleR8.returnAction I L
      (TypeAProjectiveFactorReversalR9.rightSteps r I L
        (CycleFactorReversalR9.reverse r (TypeAProductNativeMatrixR9.leftArrows I p k b L r es)))
      (TypeAProductNativeMatrixR9.leftArrows I p k b L r es 0) r
      (embedding I L (returnPoint I e r p k hk b L psi i₀ x))=
      embedding I L (returnPoint I e r p k hk b L psi i₀ x) :=
  TypeAProductCyclicMatrixR9.embedded_return_fixed I e r p k hk b n d
    (return_scalar_ne_one I e p k hk b r) (return_scalar_period I e q r)
    L psi (return_denominator_coprime I e p k hk b r) i₀ x

end Feit.TypeAProductNativeReturnR9
