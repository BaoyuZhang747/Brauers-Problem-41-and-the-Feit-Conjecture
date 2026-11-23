import Feit.TypeA4PairRankOneFrobeniusDescentR22
import Feit.TypeA4PairRankOneSL2TorusR22

/-! The fixed-subfield SL2 equivalence has the original root, opposite-root,
coroot and inverse-Weyl values in the same ambient matrix units.
The scalar inclusion is the canonical fixed-subfield subtype map. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairFixedRankOneSL2DictionaryR23
open TypeA4PairRootDatumR21 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRootParametersR21 TypeA4PairOppositeRootParametersR21
open TypeA4PairCorootTorusR21 TypeA4PairSignedWeylActionR21
open TypeA4PairRootFieldEmbeddingR22 TypeA4PairRankOneCellFieldDescentR22
open TypeA4PairRankOneSL2MapR22 TypeA4PairRankOneSL2TorusR22
open TypeA4PairRankOneFrobeniusDescentR22 FrobeniusFixedSubfieldR22
open FiniteFieldFixedMatricesR3 SL2BruhatCoordinatesR19

attribute [local instance] rootFintype

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  [PerfectRing L p] (f : ℕ) (hf : f ≠ 0)

theorem specialLinearEquiv_ambient (i : Fin 8)
    (g : Matrix.SpecialLinearGroup (Fin 2) (fixedSubfield L p f)) :
    (specialLinearEquiv L p f hf i g).val.val =
      unitEmbedding (fixedSubfield L p f).subtype
        (sl2Hom (fixedSubfield L p f) i g) := rfl

theorem specialLinearEquiv_upper (i : Fin 8) (s : fixedSubfield L p f) :
    (specialLinearEquiv L p f hf i (upper s)).val.val =
      rootHom L i (Multiplicative.ofAdd s.val) := by
  rw [specialLinearEquiv_ambient, sl2Hom_upper, unitEmbedding_rootHom]
  rfl

theorem specialLinearEquiv_lower (i : Fin 8) (t : fixedSubfield L p f) :
    (specialLinearEquiv L p f hf i (lower t)).val.val =
      oppositeRootHom L i (Multiplicative.ofAdd t.val) := by
  rw [specialLinearEquiv_ambient, sl2Hom_lower, unitEmbedding_oppositeRootHom]
  rfl

theorem specialLinearEquiv_diagonal (i : Fin 8) (a : (fixedSubfield L p f)ˣ) :
    (specialLinearEquiv L p f hf i (diagonal a.val a.ne_zero)).val.val =
      corootUnit L (basisRoot i)
        (Units.map (fixedSubfield L p f).subtype.toMonoidHom a) := by
  rw [specialLinearEquiv_ambient, sl2Hom_diagonal_unit, unitEmbedding_corootUnit]

theorem specialLinearEquiv_weyl (i : Fin 8) :
    (specialLinearEquiv L p f hf i weyl).val.val = (simpleUnit L i)⁻¹ := by
  rw [specialLinearEquiv_ambient, sl2Hom_weyl, map_inv, unitEmbedding_simpleUnit]

theorem specialLinearEquiv_weyl_inv (i : Fin 8) :
    (specialLinearEquiv L p f hf i weyl⁻¹).val.val = simpleUnit L i := by
  rw [specialLinearEquiv_ambient, sl2Hom_weyl_inv, unitEmbedding_simpleUnit]

end Feit.TypeA4PairFixedRankOneSL2DictionaryR23
