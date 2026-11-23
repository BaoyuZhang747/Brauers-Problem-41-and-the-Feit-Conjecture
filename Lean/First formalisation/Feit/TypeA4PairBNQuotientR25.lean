import Feit.CarterSplitRootCarrierR14
import Feit.TypeA4PairPositiveBMatrixNIntersectionR23
import Feit.TypeA4PairTorusWeylEquivalenceR25
import Feit.TypeA4PairIntegralRationalWeylEquivalenceR25

/-! The literal positive B, matrix normalizer and positive U inside the SAME
root-generated group. Its B-subgroup quotient is identified with the existing
torus quotient and hence both actual Weyl groups. No original-group matching,
root-coordinate package, lift coherence or split BN assertion is supplied. -/
noncomputable section
namespace Feit.TypeA4PairBNQuotientR25
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairPositiveGeneratedHeightR23 TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairTorusWeylSubgroupR23
open TypeA4PairTorusWeylQuotientR23 TypeA4PairPositiveBMatrixNIntersectionR23
open TypeA4PairTorusWeylSurjectionR23 TypeA4PairTorusWeylEquivalenceR25
open CarterSplitRootCarrierR14

attribute [local instance] rootFintype matrixTorus_normal_in_matrixN

variable (k : Type*) [CommRing k]

def borel : Subgroup (rootGenerated k) := (positiveB k).subgroupOf (rootGenerated k)

def normalizer : Subgroup (rootGenerated k) := (matrixN k).subgroupOf (rootGenerated k)

def unipotent : Subgroup (rootGenerated k) :=
  (positiveGenerated k).subgroupOf (rootGenerated k)

def normalizerEquiv : normalizer k ≃* matrixN k :=
  Subgroup.subgroupOfEquivOfLe (matrixN_le_rootGenerated k)

theorem normalizerEquiv_val (n : normalizer k) :
    (normalizerEquiv k n).val = n.val.val := rfl

theorem denominator_eq_comap :
    (borel k).subgroupOf (normalizer k) =
      ((matrixTorus k).subgroupOf (matrixN k)).comap (normalizerEquiv k).toMonoidHom := by
  ext n
  change n.val.val ∈ positiveB k ↔ n.val.val ∈ matrixTorus k
  constructor
  · intro hb
    have h : n.val.val ∈ positiveB k ⊓ matrixN k := ⟨hb, n.property⟩
    rw [positiveB_inf_matrixN] at h
    exact h
  · exact fun ht => (show matrixTorus k ≤ positiveB k from le_sup_left) ht

theorem denominator_normal : ((borel k).subgroupOf (normalizer k)).Normal := by
  rw [denominator_eq_comap]
  exact (matrixTorus_normal_in_matrixN k).comap (normalizerEquiv k).toMonoidHom

def subgroups : BNSubgroups (rootGenerated k) where
  B := borel k
  N := normalizer k
  U := unipotent k
  torusNormal := denominator_normal k

theorem torus_eq : (subgroups k).T = (matrixTorus k).subgroupOf (rootGenerated k) := by
  ext x
  change x.val ∈ positiveB k ⊓ matrixN k ↔ x.val ∈ matrixTorus k
  rw [positiveB_inf_matrixN]

theorem denominator_map :
    ((borel k).subgroupOf (normalizer k)).map (normalizerEquiv k).toMonoidHom =
      (matrixTorus k).subgroupOf (matrixN k) := by
  rw [denominator_eq_comap]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    refine ⟨(normalizerEquiv k).symm y, ?_, (normalizerEquiv k).apply_symm_apply y⟩
    change normalizerEquiv k ((normalizerEquiv k).symm y) ∈
      (matrixTorus k).subgroupOf (matrixN k)
    rw [MulEquiv.apply_symm_apply]
    exact hy

def quotientEquiv : (subgroups k).W ≃* TorusQuotient k :=
  QuotientGroup.congr ((subgroups k).B.subgroupOf (subgroups k).N)
    ((matrixTorus k).subgroupOf (matrixN k)) (normalizerEquiv k) (denominator_map k)

theorem quotientEquiv_mk (n : (subgroups k).N) :
    quotientEquiv k (QuotientGroup.mk' ((subgroups k).B.subgroupOf (subgroups k).N) n) =
      QuotientGroup.mk' ((matrixTorus k).subgroupOf (matrixN k)) (normalizerEquiv k n) := rfl

def simpleRepresentative (i : Fin 8) : (subgroups k).N :=
  (normalizerEquiv k).symm (simpleInN k i)

theorem simpleRepresentative_val (i : Fin 8) :
    (simpleRepresentative k i).val.val = TypeA4PairSignedWeylActionR21.simpleUnit k i := rfl

def simpleQuotient (i : Fin 8) : (subgroups k).W :=
  QuotientGroup.mk' ((subgroups k).B.subgroupOf (subgroups k).N) (simpleRepresentative k i)

theorem quotientEquiv_simple (i : Fin 8) :
    quotientEquiv k (simpleQuotient k i) = simpleClass k i := by
  change QuotientGroup.mk' ((matrixTorus k).subgroupOf (matrixN k))
    (normalizerEquiv k ((normalizerEquiv k).symm (simpleInN k i))) = simpleClass k i
  rw [MulEquiv.apply_symm_apply]
  rfl

variable [Nontrivial k]

def integralWeylEquiv : (subgroups k).W ≃* TypeA4PairRootDatumR21.datum.weylGroup :=
  (quotientEquiv k).trans (quotientWeylEquiv k)

def rationalWeylEquiv : (subgroups k).W ≃* TypeA4PairRationalRootPairingR21.pairing.weylGroup :=
  (integralWeylEquiv k).trans TypeA4PairIntegralRationalWeylEquivalenceR25.weylEquiv

theorem integralWeylEquiv_simple (i : Fin 8) :
    integralWeylEquiv k (simpleQuotient k i) = TypeA4PairActualWeylR21.simpleWeyl i := by
  change quotientWeylEquiv k (quotientEquiv k (simpleQuotient k i)) = _
  rw [quotientEquiv_simple]
  exact quotientWeylEquiv_simple k i

theorem rationalWeylEquiv_simple (i : Fin 8) :
    rationalWeylEquiv k (simpleQuotient k i) = TypeA4PairRationalWeylR21.simpleWeyl i := by
  change TypeA4PairIntegralRationalWeylEquivalenceR25.weylEquiv
    (integralWeylEquiv k (simpleQuotient k i)) = _
  rw [integralWeylEquiv_simple]
  exact TypeA4PairIntegralRationalWeylEquivalenceR25.weylEquiv_simple i

theorem rationalWeylEquiv_permutation (q : (subgroups k).W) :
    TypeA4PairRationalRootPairingR21.pairing.weylGroupToPerm (rationalWeylEquiv k q) =
      TypeA4PairTorusWeylRootActionR23.quotientRootLabelAction k (quotientEquiv k q) :=
  (TypeA4PairIntegralRationalWeylEquivalenceR25.weylEquiv_permutation
    (integralWeylEquiv k q)).trans (quotientToWeyl_permutation k (quotientEquiv k q))

end Feit.TypeA4PairBNQuotientR25
