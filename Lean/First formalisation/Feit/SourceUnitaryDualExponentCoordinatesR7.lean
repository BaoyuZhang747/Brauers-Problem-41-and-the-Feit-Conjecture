import Feit.SourceTorusExponentCoordinatesR7
import Feit.SourceFixedDiagonalExponentR7
import Feit.SourceUnitaryInverseDualParameterR7

/-! Actual original Unitary dual-parameter exponent coordinates. The common
positive root is constructed from the SAME psi. The original index map and
constructed block reversal remain literal in scalarTuple. The signed
lattice relation follows from actual inverse-permutation matrix fixedness;
neither toral-duality evaluation nor a DL-column comparison is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.SourceUnitaryDualExponentCoordinatesR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 SourceTorusExponentCoordinatesR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (w : Index L (inverseFrobenius F L) d n lam → ℤ)
  (hw : ∀ i j,
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i) =
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i = w j)

def scalarTuple : Fin n → fixedTorus (inverseFrobenius F L) d := fun i =>
  ((SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
    ((SourceUnitaryInverseDualParameterR7.reversal F L d n lam w hw).symm i)).1

theorem scalarTuple_value (i : Fin n) :
    (scalarTuple F L d n lam w hw i).val =
      (eigenvalue L (inverseFrobenius F L) d n lam ∘
        (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm ∘
        (SourceUnitaryInverseDualParameterR7.reversal F L d n lam w hw).symm) i := rfl

theorem scalarTuple_fixed (i : Fin n) :
    (scalarTuple F L d n lam w hw
      (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam i)).val ^
        (-(Nat.card F : ℤ)) = (scalarTuple F L d n lam w hw i).val := by
  have hf := SourceUnitaryInverseDualParameterR7.dual_fixed F L d n lam w hw
  rw [SourceUnitaryInverseDualParameterR7.dual_diagonal] at hf
  exact SourceFixedDiagonalExponentR7.unitary_fixed_power F L n
    (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam) _ hf i

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

theorem exists_coordinates (hd : 0 < d) :
    ∃ h : ℕ, 0 < h ∧ h.Coprime p ∧ ∃ ξ : Lˣ,
      orderOf ξ = h ∧ (ψ ξ).val = SignedComplexRootsR4.root (h : ℤ) ∧
      ∃ a b : Fin n → ℤ,
        SourceUnitaryInverseDualParameterR7.dualMatrix F L d n lam w hw =
          ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n) (fun i => ξ ^ a i) ∧
        (∀ i, (-(Nat.card F : ℤ)) *
          a (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam i) - a i =
            (h : ℤ) * b i) := by
  let h := ((-(Nat.card F : ℤ)) ^ d - 1).natAbs
  have hh : 0 < h := SourceScalarTorusConventionR4.order_pos L (-(Nat.card F : ℤ))
    (ActualSourceScalarLabelsR5.unitary_cast_zero F L) d hd
  have hp : h.Coprime p := SourceScalarTorusConventionR4.order_coprime L p (-(Nat.card F : ℤ))
    (ActualSourceScalarLabelsR5.unitary_cast_zero F L) d hd
  let t : Fin n → rootsOfUnity h L := fun i =>
    ScalarTorusCardinalityR3.rootsEquiv L (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (ActualSourceScalarLabelsR5.unitary_power F L) d (scalarTuple F L d n lam w hw i)
  let v := SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam
  have ht : ∀ i, (t (v i)).val ^ (-(Nat.card F : ℤ)) = (t i).val :=
    scalarTuple_fixed F L d n lam w hw
  refine ⟨h, hh, hp, (positiveRoot F L p ψ h hh hp).val,
    positiveRoot_order F L p ψ h hh hp, positiveRoot_psi F L p ψ h hh hp,
    (fun i => exponent F L p ψ h hh hp (t i)),
    latticeCoefficient F L p ψ h hh hp (Fin n) v (-(Nat.card F : ℤ)) t, ?_,
    lattice_relation F L p ψ h hh hp (Fin n) v (-(Nat.card F : ℤ)) t ht⟩
  rw [SourceUnitaryInverseDualParameterR7.dual_diagonal]
  apply congrArg (ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n))
  funext i
  exact (exponent_value F L p ψ h hh hp (t i)).symm

end Feit.SourceUnitaryDualExponentCoordinatesR7
