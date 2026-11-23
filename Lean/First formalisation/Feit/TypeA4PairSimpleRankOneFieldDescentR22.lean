import Feit.TypeA4PairRankOneFieldDescentR22
import Feit.TypeA4PairRankOneSL2EquivalenceR22

/-! Descent for every original simple-root rank-one subgroup. The coordinate
neighbor is supplied by the proved original Cartan table, not by a hypothesis. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairSimpleRankOneFieldDescentR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneGeneratedCellsR22
open TypeA4PairRankOneSL2EquivalenceR22 FiniteFieldFixedMatricesR3

attribute [local instance] rootFintype

variable {E L : Type*} [Field E] [Field L] (e : E →+* L)

theorem rankOneGenerated_comap (i : Fin 8) :
    (rankOneGenerated L i).comap (unitEmbedding e) = rankOneGenerated E i :=
  TypeA4PairRankOneFieldDescentR22.rankOneGenerated_comap e i
    (neighbor i) (neighbor_pairing i)

end Feit.TypeA4PairSimpleRankOneFieldDescentR22
