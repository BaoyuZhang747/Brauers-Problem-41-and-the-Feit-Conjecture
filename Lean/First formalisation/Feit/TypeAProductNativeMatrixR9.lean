import Feit.TypeAProductLatticePointsR9
import Feit.TypeAProjectiveLeftFixedR9
import Feit.TypeAProjectiveDualWordR9

/-! Native product difference-cokernel points, with the SAME psi, inject
into the actual signed matrix-PGL fixed word. For successor this is the
LEFT dual point word. Zero projection then gives the literal reversed-return
fixed point. No exhaustion or identification with an old dualCharacter is
asserted. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProductNativeMatrixR9
open Matrix CycleFactorReversalR9 TypeAProjectiveOppositeCycleR8
open TypeAProjectiveTorusWordR9 TypeAProjectiveDualWordR9
open TypeAProductLatticePointsR9 TypeAProjectiveFactorReversalR9

 theorem signedPower_eq (p : ℕ) (b : Bool) (k : ℕ) :
    signedPower p b k=SignedPrimeTorusDenominatorR8.signedPrimePower p k b := by
  cases b <;> simp [signedPower,SignedPrimeTorusDenominatorR8.signedPrimePower,Nat.cast_pow]

variable (J I : Type*) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable (v : Equiv.Perm J) (e : J→Equiv.Perm I)
variable (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0<k) (b : Bool)
variable (L : Type*) [Field L] [IsAlgClosed L] [CharP L p]
variable (psi : SourceFiniteFieldConventionR5.Convention L p)

def matrixPoint (i₀ : I) (x : Cokernel J I v e p k b) : J→ProjGenLinGroup I L :=
  productEmbedding I L J (point J I v e p k hk b L psi i₀ x)

theorem matrixPoint_fixed (i₀ : I) (x : Cokernel J I v e p k b) :
    matrixWord L p J I v (fun j=>(e j).symm) (fun _=>b) (fun _=>k)
      (matrixPoint J I v e p k hk b L psi i₀ x)=
        matrixPoint J I v e p k hk b L psi i₀ x := by
  have hs := product_torus_square L p J I v (fun j=>(e j).symm)
    (fun _=>b) (fun _=>k) i₀ (point J I v e p k hk b L psi i₀ x)
  simp only [Equiv.symm_symm,signedPower_eq] at hs
  rw [point_fixed] at hs
  exact hs.symm

theorem matrixPoint_injective (i₀ : I) :
    Function.Injective (matrixPoint J I v e p k hk b L psi i₀) :=
  (productEmbedding_injective I L J).comp (point_injective J I v e p k hk b L psi i₀)

section Left
variable (r : ℕ) (a : Index r→Equiv.Perm I)

def leftArrows : Index r→MulAut (ProjGenLinGroup I L) :=
  fun j=>ProjectiveMatrixFrobeniusR7.action I L (a j).symm b (iterateFrobeniusEquiv L p k)

def leftPoint (i₀ : I) (x : Cokernel (Index r) I (successor r) a p k b) :
    LangFixedTransporterR3.fixedSubgroup
      (leftAut r (ProjGenLinGroup I L) (leftArrows I p k b L r a)) :=
  ⟨matrixPoint (Index r) I (successor r) a p k hk b L psi i₀ x,
    matrixPoint_fixed (Index r) I (successor r) a p k hk b L psi i₀ x⟩

theorem leftPoint_injective (i₀ : I) :
    Function.Injective (leftPoint I p k hk b L psi r a i₀) := by
  intro x z h
  exact matrixPoint_injective (Index r) I (successor r) a p k hk b L psi i₀
    (congrArg Subtype.val h)

def returnPoint (i₀ : I) (x : Cokernel (Index r) I (successor r) a p k b) :
    LangFixedTransporterR3.fixedSubgroup
      (returnAction I L
        (rightSteps r I L (reverse r (leftArrows I p k b L r a)))
        (leftArrows I p k b L r a 0) r) :=
  TypeAProjectiveLeftFixedR9.fixedEquiv r I L (leftArrows I p k b L r a)
    (leftPoint I p k hk b L psi r a i₀ x)

@[simp] theorem returnPoint_zero (i₀ : I) (x : Cokernel (Index r) I (successor r) a p k b) :
    (returnPoint I p k hk b L psi r a i₀ x).val=
      matrixPoint (Index r) I (successor r) a p k hk b L psi i₀ x 0 := rfl

theorem returnPoint_injective (i₀ : I) :
    Function.Injective (returnPoint I p k hk b L psi r a i₀) :=
  (TypeAProjectiveLeftFixedR9.fixedEquiv r I L (leftArrows I p k b L r a)).injective.comp
    (leftPoint_injective I p k hk b L psi r a i₀)

end Left
end Feit.TypeAProductNativeMatrixR9
