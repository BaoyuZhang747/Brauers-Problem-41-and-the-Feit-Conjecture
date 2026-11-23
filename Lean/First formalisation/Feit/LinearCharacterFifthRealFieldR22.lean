import Feit.LinearCharacterFifthFieldR21
import Feit.FifthRootRealFieldR21

/-! The symmetrized values of the SAME order-five line generate the literal
rational quadratic field. No geometric return or constituent label is used. -/

noncomputable section
namespace Feit.LinearCharacterFifthRealFieldR22

variable {G : Type*} [Group G] [Finite G]

theorem trace_value_mem_sqrt (lam : G →* ℂˣ) (horder : orderOf lam = 5) (g : G) :
    (lam g : ℂ) + (lam g : ℂ)⁻¹ ∈
      IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℂ)} := by
  classical
  by_cases h : (lam g : ℂ) = 1
  · rw [h, inv_one]
    exact (IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℂ)}).add_mem
      (IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℂ)}).one_mem
      (IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℂ)}).one_mem
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp : IsPrimitiveRoot (lam g : ℂ) 5 := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_prime _ h
    simpa only [LinearCharacterFifthFieldR21.image_card_eq_five lam horder] using
      linearCharacter_value_pow_imageOrder lam g
  exact (FifthRootRealFieldR21.sqrt_mem_iff hp _).mp
    (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

theorem trace_field_eq_sqrt (lam : G →* ℂˣ) (horder : orderOf lam = 5) :
    characterField (fun g => (lam g : ℂ) + (lam g : ℂ)⁻¹) =
      IntermediateField.adjoin ℚ {(Real.sqrt 5 : ℂ)} := by
  apply le_antisymm
  · exact characterField_le_iff.mpr (trace_value_mem_sqrt lam horder)
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    obtain ⟨g, hg⟩ := LinearCharacterFifthFieldR21.exists_primitive_value lam horder
    exact (FifthRootRealFieldR21.sqrt_mem_iff hg _).mpr
      (mem_characterField (fun g => (lam g : ℂ) + (lam g : ℂ)⁻¹) g)

end Feit.LinearCharacterFifthRealFieldR22
