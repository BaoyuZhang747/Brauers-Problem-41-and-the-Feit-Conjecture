import Feit.TypeA4PairFourthCoefficientBoundR23
import Feit.FrobeniusFixedSubfieldR22

/-! WORK: canonical descent of the SAME corrected-fixed matrix group to
the literal fourth-Frobenius fixed subfield. The actual field has p^4 elements;
the carrier is the existing matrix comap, with no split-E8, root-generated-over-
that-subfield, or Lang/conjugacy identification. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairFourthFieldDescentR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairFiniteCoefficientFixedR22 TypeA4PairCorrectedFixedFiniteR22
open TypeA4PairFourthCoefficientBoundR23 FrobeniusFixedSubfieldR22
open FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p] [IsAlgClosed L]

def coefficientDescent :
    finiteMatrixSubgroup (fixedSubfield L p 4).subtype ≃* coefficientFixed L p 4 := by
  letI : Finite (fixedSubfield L p 4) := finite_fixedSubfield L p 4 (by decide)
  exact finiteFixedEquiv p (fixedSubfield L p 4).subtype 4
    (card_fixedSubfield L p 4 (by decide))

theorem coefficientDescent_value
    (v : finiteMatrixSubgroup (fixedSubfield L p 4).subtype) :
    (coefficientDescent L p v).val.val =
      unitEmbedding (fixedSubfield L p 4).subtype v.val := rfl

def correctedEmbedding (n : ℕ) :
    correctedFixed L p n →* finiteMatrixSubgroup (fixedSubfield L p 4).subtype :=
  (coefficientDescent L p).symm.toMonoidHom.comp
    (Subgroup.inclusion (correctedFixed_le_four L p n))

theorem correctedEmbedding_injective (n : ℕ) :
    Function.Injective (correctedEmbedding L p n) :=
  (coefficientDescent L p).symm.injective.comp
    (Subgroup.inclusion_injective (correctedFixed_le_four L p n))

theorem correctedEmbedding_value (n : ℕ) (u : correctedFixed L p n) :
    unitEmbedding (fixedSubfield L p 4).subtype (correctedEmbedding L p n u).val =
      u.val.val := by
  have h := (coefficientDescent L p).apply_symm_apply
    (Subgroup.inclusion (correctedFixed_le_four L p n) u)
  exact congrArg (fun z : coefficientFixed L p 4 => z.val.val) h

theorem correctedEmbedding_matrix (n : ℕ) (u : correctedFixed L p n) :
    (correctedEmbedding L p n u).val.val.map (fixedSubfield L p 4).subtype =
      u.val.val.val :=
  congrArg Units.val (correctedEmbedding_value L p n u)

theorem correctedEmbedding_inverse (n : ℕ) (u : correctedFixed L p n) :
    (correctedEmbedding L p n u).val.inv.map (fixedSubfield L p 4).subtype =
      u.val.val.inv :=
  congrArg Units.inv (correctedEmbedding_value L p n u)

end Feit.TypeA4PairFourthFieldDescentR23
