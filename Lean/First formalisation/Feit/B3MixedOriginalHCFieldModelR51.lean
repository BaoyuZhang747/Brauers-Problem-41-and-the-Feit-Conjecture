import Feit.VirtualFieldModelR12
import Feit.CoinducedScalarExtensionR13
import Feit.MultiplicityOneMackeyR6

/-! The ninth mixed B3 constituent is selected from an ACTUAL prescribed-field
module on the original parabolic-by-field subgroup. Scalar extension of its
literal induction has the same ordinary character. The normal multiplicity-one
identity then gives an absolutely irreducible upper K-model. The field action
is already the action of the SAME elements of H inside A; no value-field model,
new ambient actor or Schur-index conclusion is assumed. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
open scoped Classical BigOperators TensorProduct
namespace Feit.B3MixedOriginalHCFieldModelR51
open Representation

theorem exists_original_upper_model {A : Type} [Group A] [Fintype A]
    (N H : Subgroup A) [N.Normal] (K : IntermediateField ℚ ℂ)
    (chi : Irr N) (hfield : chi.field ≤ K) (d : ℕ)
    (Xi : Representation K H (Fin d → K))
    (Y : OrdinaryIrreducibleCharacter H)
    (hXi : (coordinateScalarExtension K.subtype Xi).character = Y.character)
    (cover : ∀ a : A, ∃ n : N, ∃ h : H, a = (n : A) * (h : A))
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (hmult : characterInnerProduct (chi : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N)
        (fun c => Y.character ⟨((c : N) : A), c.property⟩)) = 1) :
    ∃ (n : ℕ) (T : Representation K A (Fin n → K)),
      IsIrreducible T ∧ IsIrreducible (coordinateScalarExtension K.subtype T) ∧
      ∀ x : N, (coordinateScalarExtension K.subtype T).character (x : A) = chi x := by
  classical
  let W : Type := Representation.coindV H.subtype Xi
  let V : Representation K A W := Representation.coind H.subtype Xi
  let e : (IntegralReduction.baseChange (k := ℂ) (V.comp N.subtype)).Equiv
      ((Representation.coind H.subtype
        (coordinateScalarExtension K.subtype Xi)).comp N.subtype) :=
    Representation.Equiv.mk
      (CoinducedScalarExtensionR13.baseChangeEquiv (L := ℂ) H.subtype Xi)
      (fun n => LinearMap.ext (fun t =>
        CoinducedScalarExtensionR13.baseChangeEquiv_right (L := ℂ) H.subtype Xi (n : A) t))
  have he := Representation.char_iso e
  have hInd := coind_character_eq_inducedCharacterFunction H
    (coordinateScalarExtension K.subtype Xi)
  have hrestrict : (IntegralReduction.baseChange (k := ℂ) (V.comp N.subtype)).character =
      inducedCharacterFunction (H.subgroupOf N)
        (fun c => Y.character ⟨((c : N) : A), c.property⟩) := by
    funext n
    calc
      _ = (Representation.coind H.subtype
          (coordinateScalarExtension K.subtype Xi)).character (n : A) := congrFun he n
      _ = inducedCharacterFunction H
          (coordinateScalarExtension K.subtype Xi).character (n : A) :=
        congrFun hInd (n : A)
      _ = inducedCharacterFunction H Y.character (n : A) := by rw [hXi]
      _ = _ := MultiplicityOneMackeyR6.restrict_induced H N cover Y n
  apply VirtualFieldModelR12.exists_extension N K chi hfield
    (fun _ : Unit => W) (fun _ => V) (fun _ => (1 : ℤ)) hinv
  simpa only [hrestrict, hmult, Int.cast_one, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_unit, one_smul]

set_option pp.maxSteps 20000 in
#check exists_original_upper_model
end Feit.B3MixedOriginalHCFieldModelR51
