import Feit.E6TwistedTwoCommonReturnR45
import Feit.ExtensionGaloisActions
import Feit.TrialityOriginalJoinedMatchedR48

/-! The original irreducibly induced E7-centralizer branch of e8:split-prime.
On the literal original normal group and parabolic carrier, choose the lower
extension once. Its ambient induction restricts to the prescribed original
irreducible chi, so the native multiplicity-one selection constructs the same
upper extension and common return over the actual lower field. Original HC
irreducibility is a precise GM3.3.22 application; no extension, invariance of
chi, field containment or final matched pair is supplied as an input.
This is one branch of e8:split-prime, not the entire proposition.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8OriginalIrreducibleInductionR48
open MultiplicityOneSelectionR6 MultiplicityOneTheoremR6
open OrdinaryFiniteCharacterExpansionR6 CoprimeMultiplicitySourceGeometryR2

theorem original_induced_matched
    {A : Type} [Group A] [Finite A] (N H : Subgroup A)
    [N.Normal] [IsCyclic (A ⧸ N)]
    (hcover : N ⊔ H = ⊤) (hproper : N ⊓ H < N)
    (hcentral : Subgroup.centralizer (N : Set A) = ⊥)
    (theta : Irr (N.subgroupOf H))
    (htheta : ∀ a : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) a m) = theta m)
    (chi : Irr N)
    (hdecomp : inducedCharacterFunction (H.subgroupOf N)
      (intersectionCharacter N H theta) = (chi : N → ℂ))
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H) :
    ∃ P : CyclotomicMatchedPairData N H chi.realization (conjugationImage N),
      P.alpha = theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm ∧
      P.alpha.field = theta.field ∧ chi.field ≤ theta.field := by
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
  have hsum : R.character ∘ N.subtype = (chi : N → ℂ) := hRN.trans hdecomp
  have hinv (a : A) (n : N) : chi (conjugationAction N a n) = chi n := by
    rw [← congrFun hsum (conjugationAction N a n), ← congrFun hsum n]
    exact R.char_conj n a
  have hmult : characterInnerProduct (chi : N → ℂ) (R.character ∘ N.subtype) = 1 := by
    rw [hsum, irreducible_pairing]
    simp
  let t : H.subgroupOf N → cyclotomicClosure := fun m =>
    theta.closureValue ⟨⟨((m : N) : A), m.property⟩, (m : N).property⟩
  have ht : (fun m => (t m : ℂ)) = intersectionCharacter N H theta := by
    funext m
    exact Irr.closureValue_coe theta _
  have hclosure (n : N) : inducedCharacterFunctionOver (H.subgroupOf N) t n =
      chi.closureValue n := by
    apply Subtype.ext
    rw [cyclotomic_inducedCharacterFunction_coe, ht]
    exact (congrFun hdecomp n).trans (Irr.closureValue_coe chi n).symm
  let X := selected N chi hinv R hmult
  let f := inducedCharacterFunctionOver H Y.closureCharacter
  have hf (a : A) : (f a : ℂ) = R.character a := by
    rw [hR]
    exact cyclotomic_inducedCharacterFunction_coe H Y.closureCharacter a
  let XX : CharacterExtensions N chi := ⟨Irr.ofOrdinary X, fun n => by
    simpa only [Irr.coe_ofOrdinary] using selected_extends N chi hinv R hmult n⟩
  let YY : CharacterExtensions (N.subgroupOf H) theta := ⟨Irr.ofOrdinary Y,
    fun m => by simpa only [Irr.coe_ofOrdinary] using hY m⟩
  obtain ⟨P, hp, hfield, _, _⟩ := TrialityOriginalJoinedMatchedR48.same_pair_to_matched
    N H hcover hproper hcentral chi theta XX YY hA hH (by
      intro sigma hfix
      have hcoeff := (theta.fixes_field_iff_fixes_closureValue sigma).mp hfix
      have hchiCoeff (n : N) : sigma (chi.closureValue n) = chi.closureValue n := by
        rw [← hclosure]
        exact cyclotomic_induced_fixed_of_fixed (H.subgroupOf N) t sigma
          (fun m => hcoeff _) n
      obtain ⟨delta, hdelta⟩ := MultiplicityOneCyclotomicR6.chosen_extension_closure_return
        N H hcover theta Y hY (hH.realise Y) sigma hcoeff
      have hXreturn (a : A) : sigma (X.closureCharacter a) =
          (delta (QuotientGroup.mk' N a) : cyclotomicClosure) * X.closureCharacter a :=
        MultiplicityOneCyclotomicR6.selected_closure_return N chi hinv R hmult f hf
          sigma hchiCoeff delta (fun x =>
            MultiplicityOneCyclotomicR6.induced_closure_return H Y.closureCharacter
              sigma (delta.comp (QuotientGroup.mk' N)) hdelta x) a
      let line : A ⧸ N →* ℂˣ :=
        (Units.map cyclotomicClosure.subtype.toMonoidHom).comp delta
      have hXclosure (a : A) : XX.val.closureValue a = X.closureCharacter a := by
        apply Subtype.ext
        simp only [Irr.closureValue_coe, OrdinaryIrreducibleCharacter.closureCharacter_coe]
        rfl
      have hYclosure (h : H) : YY.val.closureValue h = Y.closureCharacter h := by
        apply Subtype.ext
        simp only [Irr.closureValue_coe, OrdinaryIrreducibleCharacter.closureCharacter_coe]
        rfl
      refine ⟨line, ?_, ?_⟩
      · intro a
        rw [hXclosure, hXreturn]
        rfl
      · intro h
        rw [hYclosure, hdelta]
        rfl)
  refine ⟨P, hp, hfield, ?_⟩
  change characterField (chi : N → ℂ) ≤ characterField (theta : N.subgroupOf H → ℂ)
  rw [← hdecomp]
  exact (characterField_induced_le (H.subgroupOf N) _).trans
    (characterField_comp_le (theta : N.subgroupOf H → ℂ)
      (fun m : H.subgroupOf N => ⟨⟨((m : N) : A), m.property⟩, (m : N).property⟩))

#check original_induced_matched
end Feit.E8OriginalIrreducibleInductionR48
