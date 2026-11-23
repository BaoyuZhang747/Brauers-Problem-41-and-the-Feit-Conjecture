import Feit.ConductorWidthCyclicRecover
import Feit.ConductorWidthRank

/-! # Cyclic width is bounded by the original power-family stabilizer rank -/
noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth
variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)

def localCyclicStabilizer (U : Subgroup (χ.field ≃ₐ[ℚ] χ.field)) (g : G) :
    Subgroup (χ.field ≃ₐ[ℚ] χ.field) :=
  U ⊓ MulAction.stabilizer (χ.field ≃ₐ[ℚ] χ.field)
    (fun j : ℤ => ConductorWidthGalois.value χ (g ^ j))

open scoped IsMulCommutative in
theorem cyclicWidth_le_stabilizer_rank_add_one
    (U : Subgroup (χ.field ≃ₐ[ℚ] χ.field))
    (hcontains : ∀ p ∈ (characterConductor χ.character).primeFactors,
      localGroup χ.field p ≤ U) (g : G) :
    letI := field_finiteDimensional χ.hasCyclotomicConductor
    cyclicWidth χ.character ≤ Group.rank (localCyclicStabilizer χ U g) + 1 := by
  classical
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := field_isAbelianGalois χ.hasCyclotomicConductor
  let H := localCyclicStabilizer χ U g
  obtain ⟨n, hn, η, hη⟩ := exists_separating_characters H
  choose θ hθ using fun i => complexDual_extension H (η i)
  have hsep : ∀ p ∈ (characterConductor χ.character).primeFactors,
      ∀ σ ∈ localGroup χ.field p,
        (∀ j : ℤ, σ (ConductorWidthGalois.value χ (g ^ j)) =
          ConductorWidthGalois.value χ (g ^ j)) →
        (∀ i, θ i σ = 1) → σ = 1 := by
    intro p hp σ hσ hg hall
    have hm : σ ∈ H := ⟨hcontains p hp hσ, funext hg⟩
    have he : (⟨σ, hm⟩ : H) = 1 := by
      apply hη
      intro i
      exact (DFunLike.congr_fun (hθ i) ⟨σ, hm⟩).symm.trans (hall i)
    exact congrArg Subtype.val he
  exact (cyclicWidth_le_one_add_of_separates χ g θ hsep).trans
    (Nat.add_le_add_right hn 1)

end Feit.ConductorWidthTrace
