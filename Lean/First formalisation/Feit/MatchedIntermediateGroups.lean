import Feit.SubgroupIndex
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The genuine intermediate quotient in the matched-pair construction

For a factorisation V = N U and N ≤ J, derive J = N (J ∩ U), the actual
quotient isomorphism (J ∩ U)/(N ∩ U) ≃ J/N, and the index equality used in
round-08 `red:compositum`. The quotient map is induced by subgroup inclusion;
neither quotient equivalence nor intermediate factorisation is an input.
-/

noncomputable section
namespace Feit

variable {V : Type*} [Group V] (N U J : Subgroup V)

/-- The original supplement restricts to every intermediate subgroup. -/
theorem intermediate_factor_of_factor (hNJ : N ≤ J)
    (factor : ∀ v : V, ∃ n : N, ∃ u : U, v = (n : V) * (u : V))
    (j : J) : ∃ n : N, ∃ u : (J ⊓ U : Subgroup V),
      (j : V) = (n : V) * (u : V) := by
  obtain ⟨n, u, hj⟩ := factor j
  have huJ : (u : V) ∈ J := by
    have heq : (u : V) = (n : V)⁻¹ * (j : V) := by rw [hj, inv_mul_cancel_left]
    rw [heq]
    exact J.mul_mem (J.inv_mem (hNJ n.property)) j.property
  exact ⟨n, ⟨u, huJ, u.property⟩, hj⟩

variable [N.Normal]

/-- The literal inclusion of the lower group followed by the quotient map. -/
def intermediateQuotientMap : (J ⊓ U : Subgroup V) →* J ⧸ N.subgroupOf J :=
  (QuotientGroup.mk' (N.subgroupOf J)).comp (Subgroup.inclusion inf_le_left)

theorem intermediateQuotientMap_surjective (hNJ : N ≤ J)
    (factor : ∀ v : V, ∃ n : N, ∃ u : U, v = (n : V) * (u : V)) :
    Function.Surjective (intermediateQuotientMap N U J) := by
  intro q
  obtain ⟨j, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf J) q
  obtain ⟨n, u, hju⟩ := intermediate_factor_of_factor N U J hNJ factor j
  refine ⟨u, ?_⟩
  have hj : j = Subgroup.inclusion hNJ n * Subgroup.inclusion inf_le_left u :=
    Subtype.ext hju
  have hn : QuotientGroup.mk' (N.subgroupOf J) (Subgroup.inclusion hNJ n) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr n.property
  change QuotientGroup.mk' (N.subgroupOf J) (Subgroup.inclusion inf_le_left u) = _
  rw [hj, map_mul, hn, one_mul]

theorem intermediateQuotientMap_kernel :
    (intermediateQuotientMap N U J).ker = N.subgroupOf (J ⊓ U) := by
  ext u
  change QuotientGroup.mk' (N.subgroupOf J) (Subgroup.inclusion inf_le_left u) = 1 ↔ _
  exact QuotientGroup.eq_one_iff _

/-- The shared quotient for the two actual Clifford parametrisations. -/
def intermediateQuotientEquiv (hNJ : N ≤ J)
    (factor : ∀ v : V, ∃ n : N, ∃ u : U, v = (n : V) * (u : V)) :
    (J ⊓ U : Subgroup V) ⧸ N.subgroupOf (J ⊓ U) ≃* J ⧸ N.subgroupOf J :=
  (QuotientGroup.quotientMulEquivOfEq (intermediateQuotientMap_kernel N U J).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (intermediateQuotientMap N U J)
      (intermediateQuotientMap_surjective N U J hNJ factor))

@[simp]
theorem intermediateQuotientEquiv_mk (hNJ : N ≤ J)
    (factor : ∀ v : V, ∃ n : N, ∃ u : U, v = (n : V) * (u : V))
    (u : (J ⊓ U : Subgroup V)) :
    intermediateQuotientEquiv N U J hNJ factor
      (QuotientGroup.mk' (N.subgroupOf (J ⊓ U)) u) =
      QuotientGroup.mk' (N.subgroupOf J) (Subgroup.inclusion inf_le_left u) := rfl

omit [N.Normal] in
theorem intermediate_index_of_factor (hNJ : N ≤ J)
    (factor : ∀ v : V, ∃ n : N, ∃ u : U, v = (n : V) * (u : V)) :
    (J ⊓ U).relIndex J = (N ⊓ U).relIndex N :=
  intermediate_intersection_relIndex_eq N J U hNJ
    (intermediate_factor_of_factor N U J hNJ factor)

omit [N.Normal] in
theorem intermediate_index_gt_one_of_factor [Finite V] (hNJ : N ≤ J)
    (factor : ∀ v : V, ∃ n : N, ∃ u : U, v = (n : V) * (u : V))
    (hproper : N ⊓ U < N) : 1 < (J ⊓ U).relIndex J :=
  intermediate_intersection_relIndex_gt_one N J U hNJ
    (intermediate_factor_of_factor N U J hNJ factor) hproper

end Feit
