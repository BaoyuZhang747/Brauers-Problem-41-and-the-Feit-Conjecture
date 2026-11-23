import Feit.TypeAProductCyclicPointsR9
import Feit.TypeAProductNativeMatrixR9

/-! The SAME-psi total-pullback source point is the actual matrix-PGL
return parameter of the native LEFT fixed word. The return word retains
all reversed arrows and literal holonomy; old-source Frobenius and torus
recognition remain separate. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductCyclicMatrixR9
open TypeADiagonalLatticesR8 TypeAProductCyclicLatticeR9
open TypeAProductLatticePointsR9 TypeAProjectiveDiagonalEmbeddingR8
variable (I : Type*) [Fintype I] [DecidableEq I]
variable (e : ℕ→Equiv.Perm I) (r : ℕ)
variable (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
local notation "J" => Fin (r+1)
local notation "v" => TypeAProjectiveDualWordR9.successor r
local notation "es" => (fun j : Fin (r+1)=>e (Fin.val j))
local notation "q" => SignedPrimeTorusDenominatorR8.signedPrimePower p k b
variable (n : ℕ) (d : ℤ) (hd : (d : ℚ)≠1)
  (hreturn : TypeAProductCyclicLatticeR9.returnEnd I e
    (SignedPrimeTorusDenominatorR8.signedPrimePower p k b) r ^ n =
      d • (1 : AddMonoid.End (Character I)))
variable (L : Type*) [Field L] [IsAlgClosed L] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p) (hcop : (d-1).natAbs.Coprime p)

include hk hreturn in
theorem returnPoint_eq_embedding (i₀ : I) (x : Cokernel J I v es p k b) :
    (TypeAProductNativeMatrixR9.returnPoint I p k hk b L psi r es i₀ x).val=
      embedding I L (TypeAProductCyclicPointsR9.returnPoint I e r p k b
        n d hd hreturn L psi hcop i₀ (cokernelMap I e q r x)) := by
  change embedding I L (point J I v es p k hk b L psi i₀ x 0)=_
  rw [TypeAProductCyclicPointsR9.point_zero I e r p k hk b n d hd hreturn L psi hcop]

include hk hreturn in
theorem embedded_return_fixed (i₀ : I) (x : Cokernel J I v es p k b) :
    TypeAProjectiveOppositeCycleR8.returnAction I L
      (TypeAProjectiveFactorReversalR9.rightSteps r I L
        (CycleFactorReversalR9.reverse r (TypeAProductNativeMatrixR9.leftArrows I p k b L r es)))
      (TypeAProductNativeMatrixR9.leftArrows I p k b L r es 0) r
      (embedding I L (TypeAProductCyclicPointsR9.returnPoint I e r p k b
        n d hd hreturn L psi hcop i₀ (cokernelMap I e q r x)))=
      embedding I L (TypeAProductCyclicPointsR9.returnPoint I e r p k b
        n d hd hreturn L psi hcop i₀ (cokernelMap I e q r x)) := by
  have h := (TypeAProductNativeMatrixR9.returnPoint I p k hk b L psi r es i₀ x).property
  rw [returnPoint_eq_embedding I e r p k hk b n d hd hreturn L psi hcop] at h
  exact h

end Feit.TypeAProductCyclicMatrixR9
