import Feit.E8RankOneOriginalPairR48
import Feit.E6TwistedTwoHeckeDegreesR46
import Feit.RelativePrimarySeparation

/-! The field containment in the original E8 e7a1 induction argument.
This keeps the same lower character on the literal parabolic intersection.
Its conductor supplies a finite coefficient field; the native degree and
induction calculation forces both original constituents to be fixed over it.
No field containment, rationality, or final invariant constituent is assumed.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8RankOneOriginalFieldsR48
open MultiplicityOneTheoremR6

theorem original_pair_field_le
    {A : Type} [Group A] [Finite A] (N H : Subgroup A)
    (theta : Irr (N.subgroupOf H)) (chi psi : Irr N)
    (q : ℕ) (hq : 1 < q) (hGM : psi.degree = q * chi.degree)
    (hdecomp : inducedCharacterFunction (H.subgroupOf N)
      (intersectionCharacter N H theta) = fun n => chi n + psi n)
    (hN : BrauerRealisationInput N) :
    chi.field ≤ theta.field ∧ psi.field ≤ theta.field := by
  have hdegree : chi.degree ≠ psi.degree :=
    E6TwistedTwoHeckeDegreesR46.degree_ne chi psi q 1 hq (by decide)
      (Or.inl (by simpa only [pow_one] using hGM))
  have hK : theta.field ≤ cyclotomicClosure := by
    rw [← theta.realization_field]
    exact theta.realization.hasCyclotomicConductor.le_closure
  letI : NeZero (Nat.card (N.subgroupOf H)) := ⟨Nat.card_pos.ne'⟩
  letI : FiniteDimensional ℚ theta.field := RelativePrimarySeparation.finite_of_le
    (show theta.field ≤ cyclotomicField (Nat.card (N.subgroupOf H)) by
      rw [← theta.realization_field]
      exact theta.realization.field_le_cyclotomic_card)
  let t : H.subgroupOf N → cyclotomicClosure := fun m =>
    theta.closureValue ⟨⟨((m : N) : A), m.property⟩, (m : N).property⟩
  have ht : (fun m => (t m : ℂ)) = intersectionCharacter N H theta := by
    funext m
    exact Irr.closureValue_coe theta _
  have hclosure (n : N) : inducedCharacterFunctionOver (H.subgroupOf N) t n =
      chi.closureValue n + psi.closureValue n := by
    apply Subtype.ext
    rw [cyclotomic_inducedCharacterFunction_coe, ht]
    simpa only [Irr.closureValue_coe, IntermediateField.coe_add] using congrFun hdecomp n
  have hfixed (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
      Irr.galoisConjugate hN sigma.val chi = chi ∧
      Irr.galoisConjugate hN sigma.val psi = psi := by
    have hfix : FixesFieldInCyclotomicClosure theta.field sigma.val :=
      (fixesFieldInCyclotomicClosure_iff hK sigma.val).mpr
        ((IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property)
    have htfix := (theta.fixes_field_iff_fixes_closureValue sigma.val).mp hfix
    apply E6TwistedTwoDegreeFixedR45.coefficient_fixed chi psi hdegree hN sigma.val
    intro n
    rw [← hclosure]
    exact cyclotomic_induced_fixed_of_fixed (H.subgroupOf N) t sigma.val
      (fun m => htfix _) n
  exact ⟨(Irr.field_le_iff_galois_fixed_numberField_r2 hN chi theta.field hK).mpr
      (fun sigma => (hfixed sigma).1),
    (Irr.field_le_iff_galois_fixed_numberField_r2 hN psi theta.field hK).mpr
      (fun sigma => (hfixed sigma).2)⟩

#check original_pair_field_le
end Feit.E8RankOneOriginalFieldsR48
