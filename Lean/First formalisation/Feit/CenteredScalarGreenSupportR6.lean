import Feit.CenteredScalarBlockExtensionR6
import Feit.FiniteDualGreenSupportProjectionR6
import Feit.FiniteDualGreenMatrixValuesR4

/-! The actual bounded primary index of the original source scalar times its
actual centralizer blocks is supported on the two genuine scalar orbit classes.
This discharges the support premise for the fixed Green-coordinate projection.
It neither supplies a class label nor evaluates the eta_H pairing. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
universe v

namespace Feit.CenteredScalarGreenSupportR6
open CenteredJordanSumR2 CenteredLinearScalarElementR5
open CenteredScalarCentralizerPairR6 CenteredScalarBlockExtensionR6
open FiniteMatrixPrimaryOrbitsR3 FiniteScalarFrobeniusOrbitsR3
open BoundedMatrixPrimaryDataR3 MultialphabetSupportProjectionR6
open FiniteDualGreenCoordinatesR3 FiniteDualSchurPolynomialsR3

variable (F : Type) [Field F] [Finite F] (L : Type v) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

def scalarOrbit (x : Fˣ) : linearOrbits F L :=
  Quotient.mk _ (Units.map (algebraMap F L).toMonoidHom x)

def scalarAlphabet (n : ℕ) (x : Fˣ) : Finset (LinearOrbits F L n) :=
  Finset.univ.filter (fun o => o.val = scalarOrbit F L x ∨ o.val = scalarOrbit F L 1)

theorem mem_scalarAlphabet (n : ℕ) (x : Fˣ) (o : LinearOrbits F L n) :
    o ∈ scalarAlphabet F L n x ↔ o.val = scalarOrbit F L x ∨ o.val = scalarOrbit F L 1 := by
  simp [scalarAlphabet]

variable {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{v, v})

theorem shifted_linearData_off (x : Fˣ) (u : ProductFirst F lengths s₀)
    (o : LinearOrbits F L (Fintype.card (Index lengths)))
    (ho : o ∉ scalarAlphabet F L (Fintype.card (Index lengths)) x) :
    linearData F L hJordan (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u).val) o = ⊥ := by
  have hne := mt (mem_scalarAlphabet F L _ x o).mpr ho
  have hnx : o.val ≠ scalarOrbit F L x := fun h => hne (Or.inl h)
  have hn1 : o.val ≠ scalarOrbit F L 1 := fun h => hne (Or.inr h)
  let a : Lˣ := Quotient.out o.val
  have hq : Quotient.mk _ a = o.val := Quotient.out_eq o.val
  have hax : (a : L) ≠ algebraMap F L (x : F) := by
    intro he
    apply hnx
    calc
      o.val = Quotient.mk _ a := hq.symm
      _ = scalarOrbit F L x := congrArg (Quotient.mk _)
        (show a = Units.map (algebraMap F L).toMonoidHom x from Units.ext he)
  have ha1 : (a : L) ≠ 1 := by
    intro he
    apply hn1
    calc
      o.val = Quotient.mk _ a := hq.symm
      _ = scalarOrbit F L 1 := congrArg (Quotient.mk _)
        (show a = Units.map (algebraMap F L).toMonoidHom 1 from Units.ext (by simpa using he))
  change linearOrbitPartition F L hJordan
    (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u).val) o.val = ⊥
  rw [← hq, linearOrbitPartition_mk]
  exact shifted_primaryPartition_embedding_off F lengths s₀ L (algebraMap F L)
    hJordan x u (a : L) hax ha1

variable [IsAlgClosed L]

theorem shifted_index_supported (x : Fˣ) (u : ProductFirst F lengths s₀) :
    supportedPattern (linearDegree F L (n := Fintype.card (Index lengths)))
      (Fintype.card (Index lengths)) (scalarAlphabet F L (Fintype.card (Index lengths)) x)
      (FinitePrimaryBasisIndicesR3.linearIndex F L hJordan
        (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u).val)).1 := by
  intro o ho
  change (linearData F L hJordan
    (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u).val) o).card = 0
  rw [shifted_linearData_off F L lengths s₀ hJordan x u o ho]
  rfl

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem shifted_linearValue_projection
    (lam : FiniteTorusDualLabelsR3.LinearLabels F L (Fintype.card (Index lengths)))
    (x : Fˣ) (u : ProductFirst F lengths s₀) :
    FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan lam
      (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u).val) =
      (linearBasis h hb F L (Fintype.card (Index lengths))).repr
        (keepVector ℂ (linearDegree F L (n := Fintype.card (Index lengths)))
          (Fintype.card (Index lengths)) (Fintype.card (Index lengths))
          (scalarAlphabet F L (Fintype.card (Index lengths)) x)
          (linearVector F L (Fintype.card (Index lengths)) lam))
        (FinitePrimaryBasisIndicesR3.linearIndex F L hJordan
          (scalarHom F lengths s₀ x * (blockHom F lengths s₀ u).val)) :=
  FiniteDualGreenSupportProjectionR6.linearCoordinate_of_supported h hb F L _
    (scalarAlphabet F L (Fintype.card (Index lengths)) x) lam _
    (shifted_index_supported F L lengths s₀ hJordan x u)

end Feit.CenteredScalarGreenSupportR6
