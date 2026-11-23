import Feit.TypeA4PairAdjacentChartCoordinatesR22
import Feit.A2ParameterChartR22

/-! The actual positive adjacent A2 chart is a subgroup of the original
matrix units. Its product, inverse and unique coordinates are all derived
from the original parameter maps and the proved Chevalley relation. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAdjacentChartR22
open TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairAdjacentRootUnitsR22 TypeA4PairAdjacentChevalleyProductR22
open TypeA4PairAdjacentChartCoordinatesR22

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

theorem rootHom_adjacentRootHom (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s u : k) :
    rootHom k i (Multiplicative.ofAdd s) * adjacentRootHom k i j (Multiplicative.ofAdd u) =
      adjacentRootHom k i j (Multiplicative.ofAdd u) * rootHom k i (Multiplicative.ofAdd s) :=
  A2ParameterChartR22.x_z (rootHom k i) (rootHom k j) (adjacentRootHom k i j)
    (adjacent_rootHom_product k i j hij hc) s u

theorem rightRootHom_adjacentRootHom (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (t u : k) :
    rootHom k j (Multiplicative.ofAdd t) * adjacentRootHom k i j (Multiplicative.ofAdd u) =
      adjacentRootHom k i j (Multiplicative.ofAdd u) * rootHom k j (Multiplicative.ofAdd t) :=
  A2ParameterChartR22.y_z (rootHom k i) (rootHom k j) (adjacentRootHom k i j)
    (adjacent_rootHom_product k i j hij hc) t u

theorem chart_mul (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s u t s' u' t' : k) :
    chart k i j s u t * chart k i j s' u' t' =
      chart k i j (s + s') (u + u' + s * t') (t + t') :=
  A2ParameterChartR22.chart_mul (rootHom k i) (rootHom k j) (adjacentRootHom k i j)
    (adjacent_rootHom_product k i j hij hc) s u t s' u' t'

theorem chart_zero (i j : Fin 8) : chart k i j 0 0 0 = 1 := by
  change rootHom k j 1 * adjacentRootHom k i j 1 * rootHom k i 1 = 1
  simp only [map_one, mul_one]

theorem chart_inv (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) (s u t : k) :
    (chart k i j s u t)⁻¹ = chart k i j (-s) (-u + s * t) (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [chart_mul k i j hij hc]
  have hu : u + (-u + s * t) + s * (-t) = 0 := by ring
  simp only [add_neg_cancel, hu, chart_zero]

def chartSubgroup (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    Subgroup (Matrix Index Index k)ˣ where
  carrier := {a | ∃ s u t, chart k i j s u t = a}
  one_mem' := ⟨0, 0, 0, chart_zero k i j⟩
  mul_mem' := by
    rintro a b ⟨s, u, t, rfl⟩ ⟨s', u', t', rfl⟩
    exact ⟨s + s', u + u' + s * t', t + t', (chart_mul k i j hij hc s u t s' u' t').symm⟩
  inv_mem' := by
    rintro a ⟨s, u, t, rfl⟩
    exact ⟨-s, -u + s * t, -t, (chart_inv k i j hij hc s u t).symm⟩

theorem chart_unique_coordinates (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1)
    (a : chartSubgroup k i j hij hc) :
    ∃! q : k × k × k, chart k i j q.1 q.2.1 q.2.2 = a.val := by
  rcases a.property with ⟨s, u, t, h⟩
  refine ⟨(s, u, t), h, ?_⟩
  rintro ⟨s', u', t'⟩ hq
  have he := (chart_eq_iff k i j hij hc s' u' t' s u t).mp (hq.trans h.symm)
  rcases he with ⟨rfl, rfl, rfl⟩
  rfl

end Feit.TypeA4PairAdjacentChartR22
