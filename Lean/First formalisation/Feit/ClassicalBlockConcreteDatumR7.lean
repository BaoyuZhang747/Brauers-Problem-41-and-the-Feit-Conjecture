import Feit.ClassicalBlockRationalDLInterfaceR7
import Feit.ProjectiveMatrixFixedFiniteR7

/-! Concrete classical block data for the registered rational DL interface.
The projective Frobenius and finiteness of both rational groups are derived
from the actual matrices. They are not supplied as new geometric inputs.
No published U or old theorem inhabitant is constructed here. -/

noncomputable section
namespace Feit.ClassicalBlockConcreteDatumR7
open Matrix ClassicalBlockRationalDLInterfaceR7 LangFixedTransporterR3
open FiniteFieldFixedMatricesR3 WeightCentralizerFrobeniusPowerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (n : ℕ) (hn : 0<n) (e : Equiv.Perm (Fin n)) (b : Bool)

def frobeniusDatum : FrobeniusDatum F L where
  n := n
  positive := hn
  permutation := e
  graph := b
  projective := ProjectiveMatrixFrobeniusR7.action (Fin n) L e.symm b (qFrobeniusEquiv F L)
  projective_square := ProjectiveMatrixFrobeniusR7.action_mk (Fin n) L e.symm b (qFrobeniusEquiv F L)

theorem primal_finite : Finite (primal F L (frobeniusDatum F L n hn e b)) := by
  letI := ProjectiveMatrixFixedFiniteR7.generalLinear_fixed_finite (Fin n) L F e b
  exact Finite.of_injective
    (fun x : primal F L (frobeniusDatum F L n hn e b) =>
      (⟨x.val,x.property.2⟩ : fixedSubgroup (ambient (Fin n) L e b (qFrobeniusEquiv F L))))
    (fun x y h => Subtype.ext (congrArg (fun z : fixedSubgroup
      (ambient (Fin n) L e b (qFrobeniusEquiv F L)) => z.val) h))

theorem dual_finite : Finite (dual F L (frobeniusDatum F L n hn e b)) :=
  ProjectiveMatrixFixedFiniteR7.projective_fixed_finite (Fin n) L F e.symm b

def blockDatum (w : Fin n → ℤ)
    (he : ∀i j,w (e i)=w (e j) ↔ w i=w j) : BlockDatum F L where
  toFrobeniusDatum := frobeniusDatum F L n hn e b
  weight := w
  fibers := he
  finite_primal := primal_finite F L n hn e b
  finite_dual := dual_finite F L n hn e b

theorem blockDatum_primal (w : Fin n → ℤ)
    (he : ∀i j,w (e i)=w (e j) ↔ w i=w j) :
    primal F L (blockDatum F L n hn e b w he).toFrobeniusDatum=
      GeneralLinearGroup.det.ker⊓fixedSubgroup (ambient (Fin n) L e b (qFrobeniusEquiv F L)) := rfl

theorem blockDatum_dual (w : Fin n → ℤ)
    (he : ∀i j,w (e i)=w (e j) ↔ w i=w j) :
    dual F L (blockDatum F L n hn e b w he).toFrobeniusDatum=
      fixedSubgroup (ProjectiveMatrixFrobeniusR7.action (Fin n) L e.symm b (qFrobeniusEquiv F L)) := rfl

end Feit.ClassicalBlockConcreteDatumR7
