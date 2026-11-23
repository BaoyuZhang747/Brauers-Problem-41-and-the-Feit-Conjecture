import Feit.FullDualUnipotentCoordinateR6
import Feit.CenteredThetaCoefficientFunctionalR6

/-! The actual full-dual GL character restricted to the original normal U2.
The finite matrix inclusion is genuinely unipotent. Its normalized theta sum
therefore equals the constructed one-alphabet coordinate functional. The
auxiliary projection premise is an equality of literal polynomials, to be
discharged by the uniform numerator consumer. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.FullDualLinearThetaAverageR6
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open MultialphabetSupportProjectionR6 SupportedSingleAlphabetR6
open FiniteScalarFrobeniusOrbitsR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteDualSchurPolynomialsR3
open TorusFourierSupportProjectionR6 UnipotentGreenSchurValuesR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

private theorem transport_coordinate {G : Type*} (A : ℕ → Type*)
    (H : ∀ n, 0<n → A n → FiniteHomogeneousSymmetricR3.space ℂ n n → Prop)
    (Q : ℚ) (m n : ℕ) (e : m=n) (hm : 0<m) (hn : 0<n)
    (f : A m → G → ℂ) (mu : PartitionOf m) (g : G)
    (hf : ∀ lam P, H m hm lam P → f lam g =
      algebraMap ℚ ℂ (Q ^ FiniteGreenAlphabetR3.partitionStatistic mu.val) *
      SpecializedHallLittlewoodBasisR3.coefficients h hb
        ((algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹)) P
        ((allEquiv m m le_rfl).symm mu))
    (lam : A n) (P : FiniteHomogeneousSymmetricR3.space ℂ n n) (hP : H n hn lam P) :
    f (cast (congrArg A e.symm) lam) g =
      algebraMap ℚ ℂ (Q ^ FiniteGreenAlphabetR3.partitionStatistic mu.val) *
      SpecializedHallLittlewoodBasisR3.coefficients h hb
        ((algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹)) P
        ((allEquiv n n le_rfl).symm ⟨mu.val,mu.property.trans e⟩) := by
  subst n
  exact hf lam P hP

variable (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Values
variable (n : ℕ) (hn : 0<n) (lam : LinearLabels F L n)
  (P : FiniteHomogeneousSymmetricR3.space ℂ n n)

include hs in
theorem linearValueN_of_projection
    (hproj : keepVariables ℂ n {fixedAlphabet (scalarFrobenius F L) n hn 1}
      (linearVector F L n lam).val =
      MvPolynomial.rename (fun j => (fixedAlphabet (scalarFrobenius F L) n hn 1,j)) P.val)
    (g : (Matrix (Fin n) (Fin n) F)ˣ) (hu : IsNilpotent (g.val-1)) :
    FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n lam g =
      algebraMap ℚ ℂ ((Nat.card F : ℚ) ^ FiniteGreenAlphabetR3.partitionStatistic
        (linearPartitionN F L hJordan n hn g hu).val) *
      SpecializedHallLittlewoodBasisR3.coefficients h hb
        ((algebraMap ℚ ℂ).comp
          (SpecializedHallLittlewoodBasisR3.parameterEvaluation (Nat.card F : ℚ)⁻¹)) P
        ((allEquiv n n le_rfl).symm (linearPartitionN F L hJordan n hn g hu)) := by
  have hdim : 0 < Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  exact transport_coordinate h hb (LinearLabels F L)
    (fun d hd lam P => keepVariables ℂ d {fixedAlphabet (scalarFrobenius F L) d hd 1}
      (linearVector F L d lam).val =
      MvPolynomial.rename (fun j => (fixedAlphabet (scalarFrobenius F L) d hd 1,j)) P.val)
    (Nat.card F) (Fintype.card (Fin n)) n (Fintype.card_fin n) hdim hn
    (FiniteDualGreenMatrixValuesR4.linearValue h hb F L hJordan)
    (linearPartition F L hJordan hdim g hu) g
    (fun label poly hp => FullDualUnipotentCoordinateR6.linearValue_of_projection
      h hb hs F L hJordan hdim label poly hp g hu) lam P hproj

end Values

section Average
open CenteredUnipotentHeisenbergR2 CenteredThetaCoefficientFunctionalR6
open CenteredThetaSchurAverageR6
variable {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (hn : 0 < ∑ s, lengths s) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (lam : LinearLabels F L (∑ s, lengths s))
  (P : FiniteHomogeneousSymmetricR3.space ℂ (∑ s, lengths s) (∑ s, lengths s))

local instance : Fintype (normal F lengths) := Fintype.ofFinite _

include hs in
theorem theta_average_of_projection
    (hproj : keepVariables ℂ (∑ s, lengths s)
      {fixedAlphabet (scalarFrobenius F L) (∑ s, lengths s) hn 1}
      (linearVector F L (∑ s, lengths s) lam).val =
      MvPolynomial.rename (fun j =>
        (fixedAlphabet (scalarFrobenius F L) (∑ s, lengths s) hn 1,j)) P.val) :
    (Nat.card (normal F lengths) : ℂ)⁻¹ *
      ∑ u : normal F lengths, (theta F lengths p u⁻¹ : ℂ) *
        FullGreenFormulaCharactersR4.linearCharacter h hb hJordan hGL F L
          (∑ s, lengths s) hn lam
          (StandardLinearInductionR3.inclusion F lengths (∑ s, lengths s) rfl u.val) =
      linearThetaFunctional F lengths L hJordan hn p h hb (∑ s, lengths s) le_rfl P := by
  rw [linearThetaFunctional, coefficientFunctional_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [FullGreenFormulaCharactersR4.linearCharacter_apply,
    linearValueN_of_projection h hb hs F L hJordan (∑ s, lengths s) hn lam P hproj _
      (StandardInductionUnipotentR6.linear_inclusion F lengths (∑ s, lengths s) rfl u.val)]
  simp only [linearNormalPartition, mul_assoc]

end Average

section ReindexedAverage
open CenteredUnipotentHeisenbergR2 CenteredThetaCoefficientFunctionalR6
variable {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (n : ℕ) (hsize : ∑ s, lengths s = n) (hn : 0<n)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (lam : LinearLabels F L n) (P : FiniteHomogeneousSymmetricR3.space ℂ n n)

local instance : Fintype (normal F lengths) := Fintype.ofFinite _

include hs in
theorem theta_average_of_projection_rank
    (hproj : keepVariables ℂ n {fixedAlphabet (scalarFrobenius F L) n hn 1}
      (linearVector F L n lam).val =
      MvPolynomial.rename (fun j => (fixedAlphabet (scalarFrobenius F L) n hn 1,j)) P.val) :
    (Nat.card (normal F lengths) : ℂ)⁻¹ *
      ∑ u : normal F lengths, (theta F lengths p u⁻¹ : ℂ) *
        FullGreenFormulaCharactersR4.linearCharacter h hb hJordan hGL F L n hn lam
          (StandardLinearInductionR3.inclusion F lengths n hsize u.val) =
      linearThetaFunctional F lengths L hJordan (by omega) p h hb n (le_of_eq hsize)
        (castSpace n hsize.symm P) := by
  subst n
  exact theta_average_of_projection h hb hs F L hJordan lengths hn p hGL lam P hproj

end ReindexedAverage
end Feit.FullDualLinearThetaAverageR6
