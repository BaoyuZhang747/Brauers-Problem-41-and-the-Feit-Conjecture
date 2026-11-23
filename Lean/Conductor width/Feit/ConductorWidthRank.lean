import Feit.ConductorWidthRecover
import Mathlib.GroupTheory.Rank

/-! # Remaining values are bounded by the rank of the actual stabilizer

This realizes the dual-basis step of threshold rigidity on the original
character-field automorphisms. Finite complex duality and character extension
are proved inputs; no value-selection or conductor conclusion is assumed.
-/

noncomputable section
namespace Feit.ConductorWidth

theorem exists_separating_characters (A : Type*) [CommGroup A] [Finite A] :
    ∃ n : ℕ, n ≤ Group.rank A ∧ ∃ η : Fin n → A →* ℂˣ,
      ∀ a : A, (∀ i, η i a = 1) → a = 1 := by
  classical
  letI := complexDual_finite (A := A)
  let D := A →* ℂˣ
  obtain ⟨s, hs, hgen⟩ := Group.rank_spec D
  let η : Fin s.card → D := fun i => (s.equivFin.symm i).val
  have hrange : Set.range η = (s : Set D) := by
    ext θ
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).property
    · intro hθ
      refine ⟨s.equivFin ⟨θ, hθ⟩, ?_⟩
      exact congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨θ, hθ⟩)
  have hn : s.card ≤ Group.rank A := by
    rw [hs]
    exact le_of_eq (Group.rank_congr (complexDualEquiv (A := A)))
  refine ⟨s.card, hn, η, ?_⟩
  intro a ha
  let ev : D →* ℂˣ :=
    { toFun := fun θ => θ a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hsub : Subgroup.closure (Set.range η) ≤ ev.ker := by
    apply (Subgroup.closure_le (K := ev.ker)).mpr
    rintro θ ⟨i, rfl⟩
    exact ha i
  rw [hrange, hgen] at hsub
  by_contra hne
  obtain ⟨θ, hθ⟩ := complexDual_separates hne
  exact hθ (hsub (Subgroup.mem_top θ))

end Feit.ConductorWidth

namespace Feit.ConductorWidthTrace
open ConductorWidth
variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)

def localValueStabilizer (U : Subgroup (χ.field ≃ₐ[ℚ] χ.field)) (g : G) :
    Subgroup (χ.field ≃ₐ[ℚ] χ.field) :=
  U ⊓ MulAction.stabilizer (χ.field ≃ₐ[ℚ] χ.field) (ConductorWidthGalois.value χ g)

open scoped IsMulCommutative in
theorem width_le_stabilizer_rank_add_one
    (U : Subgroup (χ.field ≃ₐ[ℚ] χ.field))
    (hcontains : ∀ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p ≤ U) (g : G) :
    letI := field_finiteDimensional χ.hasCyclotomicConductor
    width χ.character ≤ Group.rank (localValueStabilizer χ U g) + 1 := by
  classical
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := field_isAbelianGalois χ.hasCyclotomicConductor
  let H := localValueStabilizer χ U g
  obtain ⟨n, hn, η, hη⟩ := exists_separating_characters H
  choose θ hθ using fun i => complexDual_extension H (η i)
  have hsep : ∀ p ∈ (characterConductor χ.character).primeFactors,
      ∀ σ ∈ localGroup χ.field p,
        σ (ConductorWidthGalois.value χ g) = ConductorWidthGalois.value χ g →
        (∀ i, θ i σ = 1) → σ = 1 := by
    intro p hp σ hσ hg hall
    have hm : σ ∈ H := ⟨hcontains p hp hσ, hg⟩
    have he : (⟨σ, hm⟩ : H) = 1 := by
      apply hη
      intro i
      exact (DFunLike.congr_fun (hθ i) ⟨σ, hm⟩).symm.trans (hall i)
    exact congrArg Subtype.val he
  exact (width_le_one_add_of_separates χ g θ hsep).trans (Nat.add_le_add_right hn 1)

end Feit.ConductorWidthTrace
