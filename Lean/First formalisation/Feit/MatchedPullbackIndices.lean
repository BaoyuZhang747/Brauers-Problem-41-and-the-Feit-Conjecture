import Feit.MatchedPullbackData
import Feit.MatchedIntermediateGroups

/-!
# Exact indices for the actual matched pullback

The intermediate index is the index in the original matched pair, even when
the normal groups are identified by an explicit isomorphism. This proves the
strict index assertion of `red:compositum` for every intermediate subgroup.
-/

noncomputable section
namespace Feit.MatchedPullbackData

variable {Ω V : Type*} [Group Ω] [Finite Ω] [Group V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]

theorem lower_subgroupOf_normal (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) :
    (lowerSubgroup P c).subgroupOf N' = (H.subgroupOf N).comap e.toMonoidHom := by
  ext n
  exact (data P e c hc).lower_compat n

theorem normal_intersection_index (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c) :
    (N' ⊓ lowerSubgroup P c).relIndex N' = (N ⊓ H).relIndex N := by
  simp only [Subgroup.inf_relIndex_left]
  change ((lowerSubgroup P c).subgroupOf N').index = (H.subgroupOf N).index
  rw [lower_subgroupOf_normal P e c hc]
  exact Subgroup.index_comap_of_surjective _ e.surjective

theorem intermediate_index (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c)
    (J : Subgroup V) (hNJ : N' ≤ J) :
    (J ⊓ lowerSubgroup P c).relIndex J = (N ⊓ H).relIndex N := by
  rw [Feit.intermediate_index_of_factor N' (lowerSubgroup P c) J hNJ
    (data P e c hc).cover]
  exact normal_intersection_index P e c hc

theorem intermediate_index_gt_one (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c)
    (J : Subgroup V) (hNJ : N' ≤ J) :
    1 < (J ⊓ lowerSubgroup P c).relIndex J := by
  rw [intermediate_index P e c hc J hNJ]
  apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  constructor
  · exact Subgroup.index_ne_zero_of_finite
  · intro hOne
    exact (not_le_of_gt P.geometry.lower_proper) (Subgroup.relIndex_eq_one.mp hOne)

theorem intermediate_lower_proper (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c)
    (J : Subgroup V) (hNJ : N' ≤ J) : J ⊓ lowerSubgroup P c < J := by
  apply lt_of_le_of_ne inf_le_left
  intro heq
  have h := intermediate_index_gt_one P e c hc J hNJ
  rw [heq, Subgroup.relIndex_self] at h
  exact (lt_irrefl 1 h)

/-- The actual lower/upper quotient equivalence, instantiated from the matched
pair without an additional factorisation hypothesis. -/
def quotientEquivAt (P : CyclotomicMatchedPairData N H theta A)
    (e : N' ≃* N) (c : V →* A) (hc : ConjugationCompatible e c)
    (J : Subgroup V) (hNJ : N' ≤ J) :
    (J ⊓ lowerSubgroup P c : Subgroup V) ⧸ N'.subgroupOf (J ⊓ lowerSubgroup P c) ≃*
      J ⧸ N'.subgroupOf J :=
  Feit.intermediateQuotientEquiv N' (lowerSubgroup P c) J hNJ (data P e c hc).cover

end Feit.MatchedPullbackData
