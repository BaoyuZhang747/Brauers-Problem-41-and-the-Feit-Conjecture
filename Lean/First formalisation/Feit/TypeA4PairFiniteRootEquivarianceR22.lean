import Feit.TypeA4PairRootFieldEmbeddingR22
import Feit.TypeA4PairFiniteCorrectedRealizationR22

/-! The genuinely root-generated subgroup over the canonical eighth fixed
field is stable under the SAME finite-side corrected action. Frobenius and
the original word commute with the actual field embedding. This yields an
injective map of fixed groups, without a reverse-comap recognition premise. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairFiniteRootEquivarianceR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairPositiveLiftUnitR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairCorrectedMatrixFrobeniusR21 TypeA4PairCorrectedFixedFiniteR22
open TypeA4PairFiniteCoefficientFixedR22 TypeA4PairRootFieldEmbeddingR22
open TypeA4PairEighthFieldDescentR22 TypeA4PairFiniteCorrectedRealizationR22
open FrobeniusFixedSubfieldR22 FiniteFieldFixedMatricesR3 MatrixGraphFrobeniusR3

attribute [local instance] rootFintype

section Embedding
variable {E L : Type*} [Field E] [Field L] (e : E →+* L) (p : ℕ)
  [ExpChar E p] [ExpChar L p] [PerfectRing E p] [PerfectRing L p]

theorem unitEmbedding_frobenius (m : ℕ) (u : (Matrix Index Index E)ˣ) :
    unitEmbedding e (coefficients (iterateFrobeniusEquiv E p m) u) =
      coefficients (iterateFrobeniusEquiv L p m) (unitEmbedding e u) := by
  apply Units.ext
  ext a b
  change e (u.val a b ^ (p ^ m)) = e (u.val a b) ^ (p ^ m)
  exact map_pow e _ _

theorem unitEmbedding_correctedFrobenius (n : ℕ) (u : (Matrix Index Index E)ˣ) :
    unitEmbedding e (correctedFrobenius E p n u) =
      correctedFrobenius L p n (unitEmbedding e u) := by
  rw [correctedFrobenius_apply, correctedFrobenius_apply]
  simp only [map_mul, map_inv, map_pow, unitEmbedding_frobenius,
    unitEmbedding_positiveLiftUnit]

end Embedding

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p] [IsAlgClosed L]

local instance eighthFinite : Finite (fixedSubfield L p 8) :=
  finite_fixedSubfield L p 8 (by decide)

theorem rootGeneratedInFiniteMatrices_equivariant (n : ℕ)
    (u : rootGenerated (fixedSubfield L p 8)) :
    finiteAction L p n (rootGeneratedInFiniteMatrices (fixedSubfield L p 8).subtype u) =
      rootGeneratedInFiniteMatrices (fixedSubfield L p 8).subtype
        (correctedRootFrobenius (fixedSubfield L p 8) p n u) := by
  apply (coefficientDescent L p).injective
  apply Subtype.ext
  rw [finiteAction_coefficientDescent]
  apply Subtype.ext
  rw [correctedRootFrobenius_val]
  change correctedFrobenius L p n
      (unitEmbedding (fixedSubfield L p 8).subtype u.val) =
    unitEmbedding (fixedSubfield L p 8).subtype
      (correctedRootFrobenius (fixedSubfield L p 8) p n u).val
  rw [correctedRootFrobenius_val, unitEmbedding_correctedFrobenius]

theorem finiteAction_mem_generated_range_iff (n : ℕ)
    (v : finiteMatrixSubgroup (fixedSubfield L p 8).subtype) :
    finiteAction L p n v ∈ Set.range
        (rootGeneratedInFiniteMatrices (fixedSubfield L p 8).subtype) ↔
      v ∈ Set.range (rootGeneratedInFiniteMatrices (fixedSubfield L p 8).subtype) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(correctedRootFrobenius (fixedSubfield L p 8) p n).symm u, ?_⟩
    apply (finiteAction L p n).injective
    rw [rootGeneratedInFiniteMatrices_equivariant, MulEquiv.apply_symm_apply]
    exact hu
  · rintro ⟨u, rfl⟩
    exact ⟨correctedRootFrobenius (fixedSubfield L p 8) p n u,
      (rootGeneratedInFiniteMatrices_equivariant L p n u).symm⟩

def generatedFixedEmbedding (n : ℕ) :
    correctedFixed (fixedSubfield L p 8) p n →* finiteFixed L p n where
  toFun u := ⟨rootGeneratedInFiniteMatrices (fixedSubfield L p 8).subtype u.val, by
    change finiteAction L p n
      (rootGeneratedInFiniteMatrices (fixedSubfield L p 8).subtype u.val) = _
    rw [rootGeneratedInFiniteMatrices_equivariant]
    exact congrArg (rootGeneratedInFiniteMatrices (fixedSubfield L p 8).subtype) u.property⟩
  map_one' := Subtype.ext (map_one (rootGeneratedInFiniteMatrices (fixedSubfield L p 8).subtype))
  map_mul' u v := Subtype.ext
    (map_mul (rootGeneratedInFiniteMatrices (fixedSubfield L p 8).subtype) u.val v.val)

theorem generatedFixedEmbedding_injective (n : ℕ) :
    Function.Injective (generatedFixedEmbedding L p n) := by
  intro u v h
  apply Subtype.ext
  exact rootGeneratedInFiniteMatrices_injective (fixedSubfield L p 8).subtype
    (congrArg (fun z : finiteFixed L p n => z.val) h)

theorem generatedFixedEmbedding_value (n : ℕ)
    (u : correctedFixed (fixedSubfield L p 8) p n) :
    (generatedFixedEmbedding L p n u).val.val = u.val.val := rfl

end Feit.TypeA4PairFiniteRootEquivarianceR22
