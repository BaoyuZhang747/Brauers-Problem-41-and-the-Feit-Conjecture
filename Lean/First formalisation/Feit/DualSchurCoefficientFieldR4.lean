import Feit.TorusDualPowerFieldR4
import Feit.NewtonPolynomialFieldR4
import Feit.FiniteDualSchurPolynomialsR3

/-! Actual full dual-label Fourier--Schur expressions have coefficients in
the field of the genuine common-level torus characters on the label support.
Empty labels contribute the determinant 1. This uses actual norm descent,
Fourier sums and rational Newton determinants, and no character formula input.
The unitary global sign is rational and therefore adds no field extension. -/

noncomputable section
set_option maxHeartbeats 800000
open scoped BigOperators
namespace Feit.DualSchurCoefficientFieldR4
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusMinimalCharacterR3 FiniteDualOrbitPowersR3
open TorusDualPowerFieldR4 NewtonPolynomialFieldR4 FiniteNewtonDeterminantR3
open FiniteDualSchurPolynomialsR3 FiniteScalarFrobeniusOrbitsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3

section Support
variable {T : Type*} [CommGroup T] (φ : MulAut T) (m n : ℕ)

/-- The values of the actual representative characters only on nonempty
dual-label components. This is not a field of irreducible constituents. -/
def supportField (lam : BoundedDualOrbits φ m ℂ n → YoungDiagram) :
    IntermediateField ℚ ℂ :=
  characterField (fun z : {o // 0 < (lam o).card} × fixedTorus φ m =>
    (representative φ m n z.1.val z.2 : ℂ))

theorem representative_mem_supportField (lam : BoundedDualOrbits φ m ℂ n → YoungDiagram)
    (o : BoundedDualOrbits φ m ℂ n) (ho : 0 < (lam o).card) (x : fixedTorus φ m) :
    (representative φ m n o x : ℂ) ∈ supportField φ m n lam :=
  mem_characterField (fun z : {o // 0 < (lam o).card} × fixedTorus φ m =>
    (representative φ m n z.1.val z.2 : ℂ)) (⟨o, ho⟩, x)

theorem supportField_le_iff (lam : BoundedDualOrbits φ m ℂ n → YoungDiagram)
    (K : IntermediateField ℚ ℂ) :
    supportField φ m n lam ≤ K ↔
      ∀ o, 0 < (lam o).card → ∀ x, (representative φ m n o x : ℂ) ∈ K := by
  rw [supportField, characterField_le_iff]
  exact ⟨fun h o ho x => h (⟨o, ho⟩, x), fun h z => h z.1.val z.1.property z.2⟩

theorem supportField_le_cyclotomic [Finite (fixedTorus φ m)]
    (lam : BoundedDualOrbits φ m ℂ n → YoungDiagram) :
    supportField φ m n lam ≤ cyclotomicField (Nat.card (fixedTorus φ m)) := by
  let : Fintype (fixedTorus φ m) := Fintype.ofFinite _
  apply (supportField_le_iff φ m n lam _).mpr
  intro o _ x
  apply mem_cyclotomicField_of_pow_eq_one
  simpa only [Nat.card_eq_fintype_card] using character_value_pow_card φ m
    (representative φ m n o) x
end Support

theorem diagramExpression_of_card_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    (P : ℕ → A) (μ : YoungDiagram) (hμ : μ.card = 0) : diagramExpression P μ = 1 := by
  have he : μ.colLen 0 = 0 := Nat.eq_zero_of_le_zero
    (hμ ▸ PartitionShapeEquivalenceR3.colLen_le_card μ 0)
  let : IsEmpty (Fin (μ.colLen 0)) := ⟨fun i => by have := i.isLt; omega⟩
  exact Matrix.det_isEmpty

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
    [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

theorem linearPower_coeff_mem (K : IntermediateField ℚ ℂ) (o : LinearDualOrbits F L n)
    (hK : ∀ x, (representative (scalarFrobenius F L) (commonLevel n) n o x : ℂ) ∈ K)
    (j : ℕ) (a : (LinearOrbits F L n × Fin n) →₀ ℕ) :
    (linearPower F L n o j).coeff a ∈ K :=
  power_coeff_mem L _ _ _ _ _ _ _ _ o K hK j a

theorem unitaryPower_coeff_mem (K : IntermediateField ℚ ℂ) (o : UnitaryDualOrbits F L n)
    (hK : ∀ x, (representative (inverseFrobenius F L) (commonLevel n) n o x : ℂ) ∈ K)
    (j : ℕ) (a : (UnitaryOrbits F L n × Fin n) →₀ ℕ) :
    (unitaryPower F L n o j).coeff a ∈ K :=
  power_coeff_mem L _ _ _ _ _ _ _ _ o K hK j a

theorem linearExpression_coeff_mem (K : IntermediateField ℚ ℂ) (lam : LinearLabels F L n)
    (hK : ∀ o, 0 < (lam.val o).card → ∀ x,
      (representative (scalarFrobenius F L) (commonLevel n) n o x : ℂ) ∈ K)
    (a : (LinearOrbits F L n × Fin n) →₀ ℕ) :
    (linearExpression F L n lam).coeff a ∈ K := by
  apply prod_coeff_mem K
  intro o b
  by_cases ho : (lam.val o).card = 0
  · have he : linearSchur F L n o (lam.val o).transpose = 1 :=
      diagramExpression_of_card_zero _ _ (by simpa only [PartitionShapeEquivalenceR3.card_transpose] using ho)
    rw [he]
    exact (mem_coefficientAlgebra_iff K _).mp (coefficientAlgebra K).one_mem b
  · exact diagramExpression_coeff_mem K _
      (fun j b => linearPower_coeff_mem F L n K o (hK o (Nat.pos_of_ne_zero ho)) j b) _ b

theorem unitaryExpression_coeff_mem (K : IntermediateField ℚ ℂ) (lam : UnitaryLabels F L n)
    (hK : ∀ o, 0 < (lam.val o).card → ∀ x,
      (representative (inverseFrobenius F L) (commonLevel n) n o x : ℂ) ∈ K)
    (a : (UnitaryOrbits F L n × Fin n) →₀ ℕ) :
    (unitaryExpression F L n lam).coeff a ∈ K := by
  change ((-1 : ℂ) ^ unitarySignExponent F L n lam •
    (∏ o, unitarySchur F L n o (lam.val o).transpose)).coeff a ∈ K
  refine smul_coeff_mem K ((-1 : ℂ) ^ unitarySignExponent F L n lam)
    (K.pow_mem (K.neg_mem K.one_mem) (unitarySignExponent F L n lam)) _ ?_ a
  intro b
  refine prod_coeff_mem K (fun o => unitarySchur F L n o (lam.val o).transpose) ?_ b
  intro o c
  by_cases ho : (lam.val o).card = 0
  · have he : unitarySchur F L n o (lam.val o).transpose = 1 :=
      diagramExpression_of_card_zero _ _ (by simpa only [PartitionShapeEquivalenceR3.card_transpose] using ho)
    rw [he]
    exact (mem_coefficientAlgebra_iff K _).mp (coefficientAlgebra K).one_mem c
  · exact diagramExpression_coeff_mem K _
      (fun j c => unitaryPower_coeff_mem F L n K o (hK o (Nat.pos_of_ne_zero ho)) j c) _ c

theorem linearExpression_field_le (lam : LinearLabels F L n) :
    characterField (fun a => (linearExpression F L n lam).coeff a) ≤
      supportField (scalarFrobenius F L) (commonLevel n) n lam.val := by
  apply characterField_le_iff.mpr
  exact linearExpression_coeff_mem F L n _ lam
    (representative_mem_supportField _ _ _ _)

theorem unitaryExpression_field_le (lam : UnitaryLabels F L n) :
    characterField (fun a => (unitaryExpression F L n lam).coeff a) ≤
      supportField (inverseFrobenius F L) (commonLevel n) n lam.val := by
  apply characterField_le_iff.mpr
  exact unitaryExpression_coeff_mem F L n _ lam
    (representative_mem_supportField _ _ _ _)

end Feit.DualSchurCoefficientFieldR4
