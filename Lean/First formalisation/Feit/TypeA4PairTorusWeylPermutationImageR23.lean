import Feit.TypeA4PairTorusWeylRootActionR23
import Feit.TypeA4PairWeylPermutationGenerationR23

/-! The derived action of the actual matrix quotient has exactly the image
of the original integral Weyl group on its original root indices. Literal
matrix words agree with the same chronological integral words. Kernel
equality and faithfulness of the matrix quotient remain separate. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusWeylPermutationImageR23
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairSignedWeylActionR21
open TypeA4PairQuarterTurnUnitR21 TypeA4PairQuarterTurnReflectionWordR20
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairTorusWeylSubgroupR23
open TypeA4PairTorusWeylQuotientR23 TypeA4PairTorusWeylRootActionR23
open TypeA4PairWeylPermutationGenerationR23

attribute [local instance] rootFintype matrixTorus_normal_in_matrixN
variable (k : Type*) [CommRing k] [Nontrivial k]

theorem range_quotientRootLabelAction_simpleClosure :
    (quotientRootLabelAction k).range =
      Subgroup.closure (Set.range (fun i : Fin 8 => reflectionPerm (basisRoot i))) := by
  have hi : quotientRootLabelAction k '' Set.range (simpleClass k) =
      Set.range (fun i : Fin 8 => reflectionPerm (basisRoot i)) := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (quotientRootLabelAction_simple k i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨simpleClass k i, ⟨i, rfl⟩, quotientRootLabelAction_simple k i⟩
  rw [MonoidHom.range_eq_map, ← simpleClass_generates k, MonoidHom.map_closure, hi]

theorem range_quotientRootLabelAction :
    (quotientRootLabelAction k).range = datum.weylGroupToPerm.range := by
  rw [range_quotientRootLabelAction_simpleClosure,
    range_weylGroupToPerm_eq_simpleClosure]

def quotientToWeylPermutationImage : TorusQuotient k →* datum.weylGroupToPerm.range :=
  (quotientRootLabelAction k).codRestrict _ (fun q => by
    rw [← range_quotientRootLabelAction k]
    exact ⟨q, rfl⟩)

theorem quotientToWeylPermutationImage_val (q : TorusQuotient k) :
    (quotientToWeylPermutationImage k q).val = quotientRootLabelAction k q := rfl

theorem quotientToWeylPermutationImage_surjective :
    Function.Surjective (quotientToWeylPermutationImage k) := by
  intro y
  have hy : y.val ∈ (quotientRootLabelAction k).range := by
    rw [range_quotientRootLabelAction k]
    exact y.property
  obtain ⟨q, hq⟩ := hy
  exact ⟨q, Subtype.ext hq⟩

theorem rootLabelAction_word (w : List (Fin 8)) :
    rootLabelAction k ⟨wordUnit k w, wordUnit_mem_matrixN k w⟩ = wordPermutation w := by
  induction w with
  | nil =>
      change rootLabelAction k 1 = 1
      exact map_one _
  | cons i w ih =>
      have he : (⟨wordUnit k (i :: w), wordUnit_mem_matrixN k (i :: w)⟩ : matrixN k) =
          ⟨wordUnit k w, wordUnit_mem_matrixN k w⟩ * simpleInN k i := by
        apply Subtype.ext
        exact wordUnit_cons k i w
      rw [he, map_mul, ih, rootLabelAction_simple, wordPermutation_cons]

theorem quotientRootLabelAction_word (w : List (Fin 8)) :
    quotientRootLabelAction k
        (QuotientGroup.mk' ((matrixTorus k).subgroupOf (matrixN k))
          ⟨wordUnit k w, wordUnit_mem_matrixN k w⟩) = wordPermutation w := by
  change rootLabelAction k ⟨wordUnit k w, wordUnit_mem_matrixN k w⟩ = _
  exact rootLabelAction_word k w

theorem rootLabelAction_word_val (w : List (Fin 8)) (r : Root) :
    (rootLabelAction k ⟨wordUnit k w, wordUnit_mem_matrixN k w⟩ r).val =
      wordAction w r.val := by
  rw [rootLabelAction_word, wordPermutation_val]

end Feit.TypeA4PairTorusWeylPermutationImageR23
