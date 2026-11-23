import Feit.E6TwistedTwoCommonReturnR45
import Feit.ExtensionGaloisActions

/-! E8 E7*A1 rank-one pair on the original normal group/parabolic carrier.
This is the necessary lower-field generalization of the already checked
rational-lower E6 selection: ONE lower extension and BOTH upper components
are selected before coefficient automorphisms; the SAME quotient line
returns all three whenever the automorphism fixes the actual lower field.
No chosen extension, upper invariance, field containment or return line is
an input. The literal original HC decomposition, distinct degrees, and
invariance of the inflated epsilon*rho remain precise cited inputs.
Source: updated e8_split.tex e8:e7a1; GM Cor4.7.6 (some compatible Jordan
choice, including the E7A1 exception), Prop2.6.6 and central-isotypy ordinary
HC coset compatibility. This helper alone is not the entire manuscript lemma.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8RankOneOriginalPairR48
open scoped Classical BigOperators
open MultiplicityOneSelectionR6 MultiplicityOneTheoremR6
open OrdinaryFiniteCharacterExpansionR6 E6TwistedTwoCommonReturnR45
variable {A : Type} [Group A] [Finite A]

theorem exists_original_pair_over_lower_field
    (N H : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)]
    (hcover : N ⊔ H = ⊤)
    (theta : Irr (N.subgroupOf H))
    (htheta : ∀ a : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) a m) = theta m)
    (chi psi : Irr N) (hdegree : chi.degree ≠ psi.degree)
    (hdecomp : inducedCharacterFunction (H.subgroupOf N)
      (intersectionCharacter N H theta) = fun n => chi n + psi n)
    (hN : BrauerRealisationInput N) (hH : BrauerRealisationInput H) :
    ∃ (Y : OrdinaryIrreducibleCharacter H) (X : Bool → OrdinaryIrreducibleCharacter A),
      (∀ m : N.subgroupOf H, Y.character (m : H) = theta m) ∧
      (∀ b (n : N), (X b).character (n : A) = branch chi psi b n) ∧
      ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure theta.field sigma → ∃ delta : A ⧸ N →* cyclotomicClosureˣ,
          (∀ h : H, sigma (Y.closureCharacter h) =
            (delta (QuotientGroup.mk' N (h : A)) : cyclotomicClosure) * Y.closureCharacter h) ∧
          ∀ b a, sigma ((X b).closureCharacter a) =
            (delta (QuotientGroup.mk' N a) : cyclotomicClosure) * (X b).closureCharacter a := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  let e := CharacterExtensions.commonQuotientEquiv N H hcover
  letI : IsCyclic (H ⧸ N.subgroupOf H) :=
    isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  obtain ⟨Y, _, hY0⟩ := CyclicIrreducibleExtension.exists_ordinary
    (N.subgroupOf H) theta.realization (by
      simpa only [Irr.realization_character] using htheta)
  have hY (m : N.subgroupOf H) : Y.character (m : H) = theta m :=
    (hY0 m).trans (congrFun theta.realization_character m)
  let R := Representation.coind H.subtype Y.representation
  have hR : R.character = inducedCharacterFunction H Y.character :=
    coind_character_eq_inducedCharacterFunction H Y.representation
  have hRN : R.character ∘ N.subtype = inducedCharacterFunction (H.subgroupOf N)
      (intersectionCharacter N H theta) := by
    funext n
    change R.character (n : A) = _
    rw [hR, MultiplicityOneMackeyR6.restrict_induced H N (product_cover N H hcover) Y n]
    congr 1
    funext m
    exact hY ⟨⟨((m : N) : A), m.property⟩, (m : N).property⟩
  have hsum : R.character ∘ N.subtype = fun n => chi n + psi n := hRN.trans hdecomp
  have hinv (b : Bool) (a : A) (n : N) :
      branch chi psi b (conjugationAction N a n) = branch chi psi b n := by
    have hfixed := E6TwistedTwoDegreeFixedR45.domain_fixed chi psi hdegree
      (conjugationAction N a) (fun x => by
        rw [← congrFun hsum (conjugationAction N a x), ← congrFun hsum x]
        exact R.char_conj x a)
    have hb : Irr.domainConjugate (conjugationAction N a) (branch chi psi b) =
        branch chi psi b := by
      cases b
      · exact hfixed.1
      · exact hfixed.2
    simpa only [Irr.domainConjugate_apply] using congrArg (fun c : Irr N => c n) hb
  have hne : chi ≠ psi := fun he => hdegree (congrArg Irr.degree he)
  have hadd (eta : Irr N) :
      characterInnerProduct (eta : N → ℂ) (fun n => chi n + psi n) =
        characterInnerProduct (eta : N → ℂ) (chi : N → ℂ) +
          characterInnerProduct (eta : N → ℂ) (psi : N → ℂ) := by
    unfold characterInnerProduct
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
  have hmult (b : Bool) : characterInnerProduct (branch chi psi b : N → ℂ)
      (R.character ∘ N.subtype) = 1 := by
    rw [hsum, hadd, irreducible_pairing, irreducible_pairing]
    cases b <;> simp [branch, hne, Ne.symm hne]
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
  have hcoeff (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hfix : FixesFieldInCyclotomicClosure theta.field sigma) :
      ∀ m, sigma (theta.closureValue m) = theta.closureValue m :=
    (theta.fixes_field_iff_fixes_closureValue sigma).mp hfix
  have hchiCoeff (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hfix : FixesFieldInCyclotomicClosure theta.field sigma) (b : Bool) (n : N) :
      sigma ((branch chi psi b).closureValue n) = (branch chi psi b).closureValue n := by
    have hfixed := E6TwistedTwoDegreeFixedR45.coefficient_fixed chi psi hdegree hN sigma
      (fun x => by
        rw [← hclosure]
        exact cyclotomic_induced_fixed_of_fixed (H.subgroupOf N) t sigma
          (fun m => hcoeff sigma hfix _) x)
    have hb : Irr.galoisConjugate hN sigma (branch chi psi b) = branch chi psi b := by
      cases b
      · exact hfixed.1
      · exact hfixed.2
    simpa only [Irr.closureValue_galoisConjugate] using
      congrArg (fun c : Irr N => c.closureValue n) hb
  let X (b : Bool) := selected N (branch chi psi b) (hinv b) R (hmult b)
  let f := inducedCharacterFunctionOver H Y.closureCharacter
  have hf (a : A) : (f a : ℂ) = R.character a := by
    rw [hR]
    exact cyclotomic_inducedCharacterFunction_coe H Y.closureCharacter a
  refine ⟨Y, X, hY, ?_, ?_⟩
  · intro b n
    exact selected_extends N (branch chi psi b) (hinv b) R (hmult b) n
  · intro sigma hfix
    obtain ⟨delta, hdelta⟩ := MultiplicityOneCyclotomicR6.chosen_extension_closure_return
      N H hcover theta Y hY (hH.realise Y) sigma (hcoeff sigma hfix)
    refine ⟨delta, hdelta, ?_⟩
    intro b a
    exact MultiplicityOneCyclotomicR6.selected_closure_return
      N (branch chi psi b) (hinv b) R (hmult b) f hf sigma (hchiCoeff sigma hfix b) delta
      (fun x => MultiplicityOneCyclotomicR6.induced_closure_return H Y.closureCharacter
        sigma (delta.comp (QuotientGroup.mk' N)) hdelta x) a


#check exists_original_pair_over_lower_field
end Feit.E8RankOneOriginalPairR48
