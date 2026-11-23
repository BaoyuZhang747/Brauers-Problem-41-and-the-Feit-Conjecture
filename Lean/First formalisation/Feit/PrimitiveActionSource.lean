import Feit.ComponentMatchedPair
import Feit.OuterActions

/-!+# The actual ambient conjugation image in the primitive source branch

The inner subgroup used by the component theorem is identified with the
one in the literal outer-action quotient. Nilpotence passes through an
actual quotient isomorphism and the proved surjective outer-action map.
The final theorem applies the already constructed component matched pair;
it neither assumes such a pair nor introduces a primitive-descent input.
-/

noncomputable section
namespace Feit.PrimitiveActionSource

variable {V : Type*} [Group V] (N : Subgroup V) [N.Normal]

/-- Every actual inner automorphism is induced by an element of the ambient group. -/
theorem inner_mem_image (n : N) : MulAut.conj n ∈ conjugationImage N := by
  refine ⟨n.val, ?_⟩
  exact congrArg (fun f : N →* MulAut N => f n) (conjugationAction_comp_subtype N)

/-- The two existing concrete definitions of the inner subgroup coincide. -/
theorem inner_subgroup_eq : innerActionSubgroup N =
    ComponentWreathEmbedding.innerSubgroup (conjugationImage N) := by
  apply Subgroup.map_injective (conjugationImage N).subtype_injective
  rw [innerActionSubgroup_map_subtype]
  change innerAutomorphisms N =
    ((innerAutomorphisms N).subgroupOf (conjugationImage N)).map (conjugationImage N).subtype
  symm
  apply Subgroup.map_subgroupOf_eq_of_le
  rintro a ⟨n, rfl⟩
  exact inner_mem_image N n

/-- Invariance under actual ambient conjugation gives invariance under exactly
its image, without a larger automorphism-invariance assumption. -/
theorem invariant_image (θ : OrdinaryIrreducibleCharacter N)
    (hθ : ∀ v : V, ∀ n : N, θ.character (conjugationAction N v n) = θ.character n) :
    ∀ a : conjugationImage N, ∀ n : N, θ.character ((a : MulAut N) n) = θ.character n := by
  intro a n
  obtain ⟨v, hv⟩ := a.property
  rw [← hv]
  exact hθ v n

/-- The actual source action has nilpotent outer quotient whenever V/(NC)
is actually isomorphic to a nilpotent group. -/
theorem outer_nilpotent {Q : Type*} [Group Q] [Group.IsNilpotent Q]
    (C : Subgroup V) [(N ⊔ C).Normal]
    (hC : C ≤ Subgroup.centralizer (N : Set V))
    (e : (V ⧸ (N ⊔ C)) ≃* Q) :
    Group.IsNilpotent ((conjugationImage N) ⧸
      ComponentWreathEmbedding.innerSubgroup (conjugationImage N)) := by
  let : Group.IsNilpotent (V ⧸ (N ⊔ C)) := Group.nilpotent_of_mulEquiv e.symm
  let : Group.IsNilpotent ((conjugationImage N) ⧸ innerActionSubgroup N) :=
    outerActionQuotient_isNilpotent N C hC
  exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientMulEquivOfEq (inner_subgroup_eq N))

end Feit.PrimitiveActionSource

namespace Feit.PrimitiveActionSource

variable {V S T Q : Type} [Group V] [Finite V] [Group S] [Finite S] [IsSimpleGroup S]
  [Group T] [Finite T] [Group Q] [Group.IsNilpotent Q]
  (N : Subgroup V) [N.Normal] [Group.IsPerfect N]
  (C : Subgroup V) [(N ⊔ C).Normal]
  (hC : C ≤ Subgroup.centralizer (N : Set V))
  (equiv : (V ⧸ (N ⊔ C)) ≃* Q)
  (cover : UniversalPerfectCentralCover T S)
  (hna : ∃ x y : S, x * y ≠ y * x) {d : ℕ}
  (e : N ⧸ Subgroup.center N ≃* (Fin d → S))
  (θ : OrdinaryIrreducibleCharacter N)
  (hθ : ∀ v : V, ∀ n : N, θ.character (conjugationAction N v n) = θ.character n)
  (hfaithful : Function.Injective θ.centralCharacter) (i₀ : Fin d)

local notation "p" => ComponentMatchedAssembly.quotientPermutation hna
  (ComponentMatchedAssembly.centerQuotientProjection e)
  (ComponentMatchedAssembly.centerQuotientProjection_central e)
  (conjugationImage N) (ComponentMatchedAssembly.centerQuotientProjection_surjective e)

include hC equiv hθ hfaithful in
/-- Apply the component construction to the prescribed ordinary character and
the actual ambient action. Transitivity is supplied on the original ambient
group, then descends to its genuine image; no ambient action lift is assumed. -/
theorem exists_matchedPair
    (htrans : ∀ i, ∃ v : V, p ((conjugationAction N).rangeRestrict v) i₀ = i)
    (hsource : CyclotomicSourceConditionOnCover cover) :
    Nonempty (CyclotomicMatchedPairRealization N θ (conjugationImage N)) := by
  let := outer_nilpotent N C hC equiv
  apply ComponentMatchedAssembly.exists_matchedPair_of_center_quotient cover hna e
    (conjugationImage N) (inner_mem_image N) θ (invariant_image N θ hθ) hfaithful i₀ ?_ hsource
  intro i
  obtain ⟨v, hv⟩ := htrans i
  exact ⟨(conjugationAction N).rangeRestrict v, hv⟩

end Feit.PrimitiveActionSource
