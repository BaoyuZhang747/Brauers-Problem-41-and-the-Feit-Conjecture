import Feit.SplitDProductExtensionsR37
import Feit.SplitDProductReturnsR37

/-! One split E6 extension is chosen before all coefficient automorphisms.
The graph extension need only be K-valued, including the quadratic and cubic
cases. The field-factor return is an already proved native dependency. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6SplitSameExtensionR38
open CharacterExtensions

theorem exists_same_extension
    {A : Type*} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] (theta : Irr N)
    (E1 E2 : Subgroup (A ⧸ N)) (e : A ⧸ N ≃* E1 × E2)
    (he1 : ∀ x : E1, e (x : A ⧸ N) = (x, 1))
    (he2 : ∀ y : E2, e (y : A ⧸ N) = (1, y))
    (X0 : CharacterExtensions N theta)
    (Y1 : OnPreimage N theta E1) (Y2 : OnPreimage N theta E2)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (htheta : theta.field ≤ K) (hY2 : Y2.val.field ≤ K)
    (hA : BrauerRealisationInput A)
    (hB1 : BrauerRealisationInput (quotientPreimage N E1))
    (hB2 : BrauerRealisationInput (quotientPreimage N E2))
    (t : E1) (r : (IntermediateField.restrict hK).fixingSubgroup → ℂˣ)
    (hfield : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ ell1 : E1 →* ℂˣ,
        Irr.galoisConjugate hB1 sigma.val Y1.val =
          (ell1.comp (preimageQuotientEquiv N E1).toMonoidHom • Y1).val ∧
        ell1 t = r sigma) :
    ∃ X : CharacterExtensions N theta,
      restrictionToPreimage N theta E1 X = Y1 ∧
      restrictionToPreimage N theta E2 X = Y2 ∧
      ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
        ∃ ell : A ⧸ N →* ℂˣ,
          Irr.galoisConjugate hA sigma.val X.val = (ell • X).val ∧
          ell (t : A ⧸ N) = r sigma ∧
          (∀ y : E2, ell (y : A ⧸ N) = 1) := by
  obtain ⟨twist, h1, h2⟩ :=
    SplitDProductExtensionsR37.exists_twist_restrictions N theta E1 E2 e he1 he2
      X0 Y1 Y2
  let X := twist • X0
  have hr1 : restrictionToPreimage N theta E1 X = Y1 := h1
  have hr2 : restrictionToPreimage N theta E2 X = Y2 := h2
  refine ⟨X, hr1, hr2, ?_⟩
  intro sigma
  obtain ⟨ell1, hfield1, ht⟩ := hfield sigma
  have hfix : FixesFieldInCyclotomicClosure theta.field sigma.val := by
    intro z hz
    exact (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property z
      ((IntermediateField.mem_restrict hK z).mpr (htheta hz))
  have hreturn1 :
      galois (N.subgroupOf (quotientPreimage N E1))
        (normalCharacter N theta _ (le_quotientPreimage N E1)) hB1 sigma.val
        (by rwa [normalCharacter_field]) (restrictionToPreimage N theta E1 X) =
      ell1.comp (preimageQuotientEquiv N E1).toMonoidHom •
        restrictionToPreimage N theta E1 X := by
    rw [hr1]
    exact Subtype.ext hfield1
  have hreturn2 :
      galois (N.subgroupOf (quotientPreimage N E2))
        (normalCharacter N theta _ (le_quotientPreimage N E2)) hB2 sigma.val
        (by rwa [normalCharacter_field]) (restrictionToPreimage N theta E2 X) =
      restrictionToPreimage N theta E2 X := by
    rw [hr2]
    apply Subtype.ext
    apply (Irr.galoisConjugate_eq_self_iff hB2 sigma.val Y2.val).mpr
    intro z hz
    exact (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property z
      ((IntermediateField.mem_restrict hK z).mpr (hY2 hz))
  obtain ⟨ell, hreturn, hleft, hright, _⟩ :=
    SplitDProductReturnsR37.same_extension_return N theta E1 E2 e he1 he2 X
      hA hB1 hB2 sigma.val hfix ell1 hreturn1 hreturn2
  exact ⟨ell, congrArg Subtype.val hreturn, (hleft t).trans ht, hright⟩

end Feit.E6SplitSameExtensionR38
