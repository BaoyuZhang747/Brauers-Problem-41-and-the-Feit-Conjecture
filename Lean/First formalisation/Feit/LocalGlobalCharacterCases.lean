import Feit.LocalGlobalCharacterReturns
import Feit.CyclotomicCyclicAction

/-! Odd-order and fourth-root cases of the actual character-return
construction. The explicitly stated pointwise return hypothesis still
requires the separate arithmetic Chebotarev/local-completion argument. -/

noncomputable section
namespace Feit.LocalGlobalCharacterReturns

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (θ : Irr N)
  (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure) (hθ : θ.field ≤ K)
  (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)
  (t : cyclotomicClosureˣ)
  (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)

include hθ

theorem exists_of_pointwise_odd_or_I
    (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ n : N, θ (conjugationAction N a n) = θ n)
    (hloc : ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ X : CharacterExtensions N θ,
        Irr.galoisConjugate h σ.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K hK t ht σ).comp (QuotientGroup.mk' N)))
    (hcase : Odd (Nat.card (A ⧸ N)) ∨ Complex.I ∈ K) :
    ∃ X : CharacterExtensions N θ,
      ∀ σ : (IntermediateField.restrict hK).fixingSubgroup,
        Irr.galoisConjugate h σ.val X.val = X.val.twist
          ((CyclotomicKummerCocycle.line hg K hK t ht σ).comp (QuotientGroup.mk' N)) := by
  apply exists_of_pointwise N θ K hK hθ g hg t ht h hinv hloc
  have hζ := CanonicalCyclicExtension.primitiveRoot_isPrimitive (Nat.card (A ⧸ N))
  rcases hcase with hodd | hI
  · let : CommGroup (IntermediateField.restrict hK).fixingSubgroup :=
      { toGroup := inferInstance
        mul_comm σ τ := Subtype.ext
          (@mul_comm' (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) _
            cyclotomicClosure_isAbelianGalois.toIsMulCommutative σ.val τ.val) }
    exact CyclotomicCyclicAction.twoPrimary_range_isCyclic_of_odd hodd
      (CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hζ)
  · exact CyclotomicCyclicAction.twoPrimary_range_isCyclic_of_I_mem K hK hI hζ

end Feit.LocalGlobalCharacterReturns
