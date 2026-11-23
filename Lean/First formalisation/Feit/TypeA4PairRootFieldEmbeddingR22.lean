import Feit.TypeA4PairFiniteCoefficientFixedR22

/-! Naturality of the original integer-polynomial root matrices under field
embeddings. The actual root-generated group over the smaller field embeds
in the finite-side matrix comap. The reverse inclusion is not assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairRootFieldEmbeddingR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairOppositeRootParametersR21 TypeA4PairSignedWeylActionR21
open TypeA4PairQuarterTurnUnitR21 TypeA4PairPositiveLiftUnitR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairFiniteCoefficientFixedR22
open FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable {E L : Type*} [Field E] [Field L] (e : E →+* L)

theorem matrixMap_map (M : IntegralMatrix) :
    (matrixMap E M).map e = matrixMap L M := by
  ext a b
  change e ((M a b : ℤ) : E) = ((M a b : ℤ) : L)
  exact map_intCast e (M a b)

theorem unitEmbedding_rootHom (i : Fin 8) (t : E) :
    unitEmbedding e (rootHom E i (Multiplicative.ofAdd t)) =
      rootHom L i (Multiplicative.ofAdd (e t)) := by
  apply Units.ext
  rw [unitEmbedding_val, rootHom_val, rootHom_val]
  change e.mapMatrix (1 + t • raisingK E i + t ^ 2 • dividedSquareK E i) = _
  rw [map_add, map_add, map_one]
  change 1 + (t • raisingK E i).map e + (t ^ 2 • dividedSquareK E i).map e = _
  rw [Matrix.map_smul' e t (raisingK E i) (map_mul e),
    Matrix.map_smul' e (t ^ 2) (dividedSquareK E i) (map_mul e)]
  simp only [raisingK, dividedSquareK, matrixMap_map, map_pow]

theorem unitEmbedding_unitNegation (u : (Matrix Index Index E)ˣ) :
    unitEmbedding e (unitNegation E u) = unitNegation L (unitEmbedding e u) := by
  apply Units.ext
  ext a b
  rfl

theorem unitEmbedding_oppositeRootHom (i : Fin 8) (t : E) :
    unitEmbedding e (oppositeRootHom E i (Multiplicative.ofAdd t)) =
      oppositeRootHom L i (Multiplicative.ofAdd (e t)) := by
  change unitEmbedding e (unitNegation E (rootHom E i (Multiplicative.ofAdd t))) =
    unitNegation L (rootHom L i (Multiplicative.ofAdd (e t)))
  rw [unitEmbedding_unitNegation, unitEmbedding_rootHom]

theorem unitEmbedding_simpleUnit (i : Fin 8) :
    unitEmbedding e (simpleUnit E i) = simpleUnit L i := by
  simp only [simpleUnit, map_mul, unitEmbedding_rootHom, unitEmbedding_oppositeRootHom,
    map_one, map_neg]

theorem unitEmbedding_wordUnit (w : List (Fin 8)) :
    unitEmbedding e (wordUnit E w) = wordUnit L w := by
  induction w with
  | nil => simp only [wordUnit_nil, map_one]
  | cons i w ih => rw [wordUnit_cons, map_mul, ih, unitEmbedding_simpleUnit, wordUnit_cons]

theorem unitEmbedding_quarterTurnUnit :
    unitEmbedding e (quarterTurnUnit E) = quarterTurnUnit L :=
  unitEmbedding_wordUnit e _

theorem unitEmbedding_positiveLiftUnit :
    unitEmbedding e (positiveLiftUnit E) = positiveLiftUnit L := by
  rw [positiveLiftUnit, map_mul, unitEmbedding_quarterTurnUnit,
    unitEmbedding_wordUnit, positiveLiftUnit]

theorem rootGenerated_le_finiteMatrixSubgroup :
    rootGenerated E ≤ finiteMatrixSubgroup e := by
  change Subgroup.closure _ ≤ _
  apply (Subgroup.closure_le _).mpr
  rintro u (⟨⟨i, t⟩, rfl⟩ | ⟨⟨i, t⟩, rfl⟩)
  · change unitEmbedding e (rootHom E i (Multiplicative.ofAdd t)) ∈ rootGenerated L
    rw [unitEmbedding_rootHom]
    exact rootHom_mem L i (e t)
  · change unitEmbedding e (oppositeRootHom E i (Multiplicative.ofAdd t)) ∈ rootGenerated L
    rw [unitEmbedding_oppositeRootHom]
    exact oppositeRootHom_mem L i (e t)

def rootGeneratedInFiniteMatrices : rootGenerated E →* finiteMatrixSubgroup e :=
  Subgroup.inclusion (rootGenerated_le_finiteMatrixSubgroup e)

theorem rootGeneratedInFiniteMatrices_val (u : rootGenerated E) :
    (rootGeneratedInFiniteMatrices e u).val = u.val := rfl

theorem rootGeneratedInFiniteMatrices_injective :
    Function.Injective (rootGeneratedInFiniteMatrices e) := by
  exact Subgroup.inclusion_injective (rootGenerated_le_finiteMatrixSubgroup e)

end Feit.TypeA4PairRootFieldEmbeddingR22
