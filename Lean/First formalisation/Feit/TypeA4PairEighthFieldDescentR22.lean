import Feit.TypeA4PairEighthCoefficientBoundR22
import Feit.FrobeniusFixedSubfieldR22

/-! Canonical finite-field descent for the SAME corrected-fixed matrix group.
The finite field is the literal eighth-Frobenius fixed subfield of L. The
finite matrix subgroup is the existing comap, with no equality to rootGenerated
over that finite field and no finite E8 identification assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairEighthFieldDescentR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairFiniteCoefficientFixedR22 TypeA4PairCorrectedFixedFiniteR22
open TypeA4PairEighthCoefficientBoundR22 FrobeniusFixedSubfieldR22
open FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p] [IsAlgClosed L]

def coefficientDescent :
    finiteMatrixSubgroup (fixedSubfield L p 8).subtype ≃* coefficientFixed L p 8 := by
  letI : Finite (fixedSubfield L p 8) := finite_fixedSubfield L p 8 (by decide)
  exact finiteFixedEquiv p (fixedSubfield L p 8).subtype 8
    (card_fixedSubfield L p 8 (by decide))

theorem coefficientDescent_value
    (v : finiteMatrixSubgroup (fixedSubfield L p 8).subtype) :
    (coefficientDescent L p v).val.val =
      unitEmbedding (fixedSubfield L p 8).subtype v.val := rfl

def correctedEmbedding (n : ℕ) :
    correctedFixed L p n →* finiteMatrixSubgroup (fixedSubfield L p 8).subtype :=
  (coefficientDescent L p).symm.toMonoidHom.comp
    (Subgroup.inclusion (correctedFixed_le_eighth L p n))

theorem correctedEmbedding_injective (n : ℕ) :
    Function.Injective (correctedEmbedding L p n) :=
  (coefficientDescent L p).symm.injective.comp
    (Subgroup.inclusion_injective (correctedFixed_le_eighth L p n))

theorem correctedEmbedding_value (n : ℕ) (u : correctedFixed L p n) :
    unitEmbedding (fixedSubfield L p 8).subtype (correctedEmbedding L p n u).val =
      u.val.val := by
  have h := (coefficientDescent L p).apply_symm_apply
    (Subgroup.inclusion (correctedFixed_le_eighth L p n) u)
  exact congrArg (fun z : coefficientFixed L p 8 => z.val.val) h

theorem correctedEmbedding_matrix (n : ℕ) (u : correctedFixed L p n) :
    (correctedEmbedding L p n u).val.val.map (fixedSubfield L p 8).subtype =
      u.val.val.val :=
  congrArg Units.val (correctedEmbedding_value L p n u)

theorem correctedEmbedding_inverse (n : ℕ) (u : correctedFixed L p n) :
    (correctedEmbedding L p n u).val.inv.map (fixedSubfield L p 8).subtype =
      u.val.val.inv :=
  congrArg Units.inv (correctedEmbedding_value L p n u)

end Feit.TypeA4PairEighthFieldDescentR22
