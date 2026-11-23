import Feit.TypeA4PairTorusWeylPermutationImageR23

/-! The original integral Weyl action on roots is faithful because the original
simple roots form a lattice basis. The already derived matrix quotient image
therefore gives a surjection onto this same Weyl group. Injectivity of the
matrix quotient map and its kernel description remain separate. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusWeylSurjectionR23
open TypeA4PairGlueLatticeR20 TypeA4PairE8BasisR20 TypeA4PairRootDatumR21
open TypeA4PairActualWeylR21 TypeA4PairWeylPermutationGenerationR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairQuarterTurnUnitR21
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4PairQuarterTurnTorusInversionR22
open TypeA4PairTorusWeylSubgroupR23 TypeA4PairTorusWeylQuotientR23
open TypeA4PairTorusWeylRootActionR23 TypeA4PairTorusWeylPermutationImageR23

attribute [local instance] rootFintype matrixTorus_normal_in_matrixN

theorem weylGroupToPerm_injective : Function.Injective datum.weylGroupToPerm := by
  intro x y h
  apply weight_injective
  apply rootBasis.ext'
  intro i
  change x • datum.root (basisRoot i) = y • datum.root (basisRoot i)
  rw [RootPairing.weylGroup_apply_root, RootPairing.weylGroup_apply_root, h]

def weylPermutationEquiv : datum.weylGroup ≃* datum.weylGroupToPerm.range :=
  MonoidHom.ofInjective weylGroupToPerm_injective

theorem weylPermutationEquiv_val (w : datum.weylGroup) :
    (weylPermutationEquiv w).val = datum.weylGroupToPerm w := rfl

variable (k : Type*) [CommRing k] [Nontrivial k]

def quotientToWeyl : TorusQuotient k →* datum.weylGroup :=
  weylPermutationEquiv.symm.toMonoidHom.comp (quotientToWeylPermutationImage k)

theorem quotientToWeyl_permutation (q : TorusQuotient k) :
    datum.weylGroupToPerm (quotientToWeyl k q) = quotientRootLabelAction k q := by
  exact MonoidHom.apply_ofInjective_symm weylGroupToPerm_injective
    (quotientToWeylPermutationImage k q)

theorem quotientToWeyl_surjective : Function.Surjective (quotientToWeyl k) := by
  intro w
  obtain ⟨q, hq⟩ := quotientToWeylPermutationImage_surjective k (weylPermutationEquiv w)
  refine ⟨q, ?_⟩
  change weylPermutationEquiv.symm (quotientToWeylPermutationImage k q) = w
  rw [hq, MulEquiv.symm_apply_apply]

theorem quotientToWeyl_simple (i : Fin 8) :
    quotientToWeyl k (simpleClass k i) = simpleWeyl i := by
  apply weylGroupToPerm_injective
  rw [quotientToWeyl_permutation, quotientRootLabelAction_simple]
  rfl

theorem quotientToWeyl_word (w : List (Fin 8)) :
    quotientToWeyl k
        (QuotientGroup.mk' ((matrixTorus k).subgroupOf (matrixN k))
          ⟨wordUnit k w, wordUnit_mem_matrixN k w⟩) = wordWeyl w := by
  apply weylGroupToPerm_injective
  rw [quotientToWeyl_permutation, quotientRootLabelAction_word]
  rfl

theorem quotientToWeyl_word_weight (w : List (Fin 8)) :
    weight (quotientToWeyl k
        (QuotientGroup.mk' ((matrixTorus k).subgroupOf (matrixN k))
          ⟨wordUnit k w, wordUnit_mem_matrixN k w⟩)) = wordAction w := by
  rw [quotientToWeyl_word, weight_wordWeyl]

end Feit.TypeA4PairTorusWeylSurjectionR23
