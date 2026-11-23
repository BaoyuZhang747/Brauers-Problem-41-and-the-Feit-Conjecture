import Feit.TrivialDualGreenPolynomialR6
import Feit.FullGreenFormulaCharactersR4
import Feit.GreenFormulaCharactersR3

/-! Equality of the actual full-dual and existing unipotent Green characters
at the constructed trivial-character label. Both inherited existence-only
realization inputs remain explicit; no character-comparison input is used. -/

noncomputable section
open scoped Classical
namespace Feit.TrivialDualGreenCharactersR6
open TrivialDualGreenPolynomialR6 PartitionJordanStringsR3
open FiniteScalarFrobeniusOrbitsR3 FinitePrimaryBasisIndicesR3
open FiniteGreenMatrixValuesR3 NilpotentJordanBasisInputR3
open CenteredStandardUnitaryGroupR3 FiniteTorusDualLabelsR3

private theorem cast_domain_apply {A B C : Type} (he : A=B) (f : A → C) (b : B) :
    cast (congrArg (fun X => X → C) he) f b = f (cast he.symm b) := by
  cases he
  rfl

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

theorem linear_coordinate (n : ℕ) (hn : 0<n) (μ : PartitionOf n)
    (i : Index (linearDegree F L (n := n)) n) :
    FiniteDualGreenCoordinatesR3.linearCoordinate h hb F L n (linearLabel F L n hn μ) i =
      algebraMap ℚ ℂ (FiniteGreenValueCoordinatesR3.linearCoordinate h hb
        (linearDegree F L (n := n)) n (fun o => (linearDegree_bounds F L o).1)
        (Nat.card F) (fieldCard_ne_zero F) μ i) := by
  classical
  unfold FiniteDualGreenCoordinatesR3.linearCoordinate
  rw [linear_vector]
  exact FiniteGreenCoefficientExtensionR3.linearCoordinate_baseChange h hb _ _ _ _ _ ℂ μ i

theorem unitary_coordinate (n : ℕ) (hn : 0<n) (μ : PartitionOf n)
    (i : Index (unitaryDegree F L (n := n)) n) :
    FiniteDualGreenCoordinatesR3.unitaryCoordinate h hb F L n (unitaryLabel F L n hn μ) i =
      algebraMap ℚ ℂ (FiniteGreenValueCoordinatesR3.unitaryCoordinate h hb
        (unitaryDegree F L (n := n)) n (fun o => (unitaryDegree_bounds F L o).1)
        (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (fieldCard_ne_zero F)) μ i) := by
  classical
  unfold FiniteDualGreenCoordinatesR3.unitaryCoordinate
  rw [unitary_vector]
  exact FiniteGreenCoefficientExtensionR3.unitaryCoordinate_baseChange h hb _ _ _ _ _ ℂ μ i

theorem linearLabel_cast {n r : ℕ} (hnr : n=r) (hn : 0<n) (μ : PartitionOf n) :
    cast (congrArg (LinearLabels F L) hnr) (linearLabel F L n hn μ) =
    linearLabel F L r (hnr ▸ hn) (cast (congrArg PartitionOf hnr) μ) := by
  subst r
  rfl

theorem linear_value (n : ℕ) (hn : 0<n) (μ : PartitionOf n)
    (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n
      (linearLabel F L n hn μ) g =
    (GreenCharacterFormulaInputR3.linearValueN h hb F L hJordan n μ g : ℂ) := by
  unfold FiniteDualGreenMatrixValuesR4.linearValueN
  rw [linearLabel_cast F L (Fintype.card_fin n).symm hn μ]
  change FiniteDualGreenCoordinatesR3.linearCoordinate h hb F L _ _ _ = _
  rw [linear_coordinate]
  unfold GreenCharacterFormulaInputR3.linearValueN
  have he := cast_domain_apply (congrArg PartitionOf (Fintype.card_fin n))
    (FiniteGreenMatrixValuesR3.linearValue h hb F L hJordan (I := Fin n)) μ
  exact (congrArg (fun f => (f g : ℂ)) he).symm

theorem linear_character
    (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
    (hUnip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
    (n : ℕ) (hn : 0<n) (μ : PartitionOf n) :
    FullGreenFormulaCharactersR4.linearCharacter h hb hJordan hGL F L n hn
      (linearLabel F L n hn μ) =
    GreenFormulaCharactersR3.linearCharacter h hb hJordan hUnip F L n hn μ := by
  apply Irr.ext
  exact linear_value h hb hJordan F L n hn μ

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

theorem unitary_value (n : ℕ) (hn : 0<n) (μ : PartitionOf n)
    (g : standardGU F K hquad n) :
    FiniteDualGreenMatrixValuesR4.unitaryValue h hb F K L hquad e hJordan n
      (unitaryLabel F L n hn μ) g =
    (FiniteGreenMatrixValuesR3.unitaryValue h hb F K L hquad e hJordan n μ g : ℂ) :=
  unitary_coordinate h hb F L n hn μ _

theorem unitary_character
    (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
    (hUnip : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
    (n : ℕ) (hn : 0<n) (μ : PartitionOf n) :
    FullGreenFormulaCharactersR4.unitaryCharacter h hb hJordan hGU F K L hquad e n hn
      (unitaryLabel F L n hn μ) =
    GreenFormulaCharactersR3.unitaryCharacter h hb hJordan hUnip F K L hquad e n hn μ := by
  apply Irr.ext
  exact unitary_value h hb hJordan F L K hquad e n hn μ

end Feit.TrivialDualGreenCharactersR6
