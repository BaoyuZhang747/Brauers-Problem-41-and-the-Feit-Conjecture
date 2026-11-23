import Feit.E6ZeroSplitRegularExtensionR56

/-! Original ZERO length-three diagonal orbit, manuscript Step 5.
CE selects the upper character on the actual simply connected N. This file
uses the retained normal-trace descent on that SAME upper character through
the actual equivariant map N -> S. It preserves every value, the whole field,
the conductor, and each literal graph-restriction field. It neither selects a
second upper character nor applies CE on S in place of N. The actual quotient,
original chi trace and actor interpretation remain structural application
inputs; split CS3.10 ordinary extendibility is a separate upstream obligation.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrbitUpperDescentR57
open AbelianTwoSemidirectGeometry

variable {N S O P : Type} [Group N] [Group S] [Group O] [Group P]
    (phi : O × P →* MulAut N) (psi : O × P →* MulAut S)
    (q : N →* S)
    (hcompat : ∀ e, q.comp (phi e).toMonoidHom = (psi e).toMonoidHom.comp q)

/-- The original quotient keeps the outer coordinate literally unchanged. -/
def ambientQuotient : Ambient phi →* Ambient psi :=
  SemidirectProduct.map q (MonoidHom.id (O × P)) hcompat

/-- The same map on the embedded normal subgroups. -/
def normalQuotient : normalN phi →* normalN psi :=
  (normalEquiv psi).toMonoidHom.comp (q.comp (normalEquiv phi).symm.toMonoidHom)

theorem ambientQuotient_surjective (hq : Function.Surjective q) :
    Function.Surjective (ambientQuotient phi psi q hcompat) := by
  intro a
  obtain ⟨n, hn⟩ := hq a.left
  refine ⟨⟨n, a.right⟩, ?_⟩
  exact SemidirectProduct.ext hn rfl

theorem normalQuotient_surjective (hq : Function.Surjective q) :
    Function.Surjective (normalQuotient phi psi q) :=
  (normalEquiv psi).surjective.comp (hq.comp (normalEquiv phi).symm.surjective)

theorem normalQuotient_square (n : normalN phi) :
    (normalQuotient phi psi q n : Ambient psi) =
      ambientQuotient phi psi q hcompat (n : Ambient phi) := by
  apply SemidirectProduct.ext
  · rfl
  · exact n.property.symm

theorem ambientQuotient_kernel :
    (ambientQuotient phi psi q hcompat).ker ≤ normalN phi := by
  intro a ha
  exact congrArg (fun x : Ambient psi => x.right) ha

include hcompat in
/-- Every graph subgroup retains its full value field under the SAME quotient.
No order-two or pure-field lift equation is used in this trace equality. -/
theorem graph_field_eq (hq : Function.Surjective q)
    (X : Irr (Ambient phi)) (Y : Irr (Ambient psi))
    (hvalues : ∀ a, Y (ambientQuotient phi psi q hcompat a) = X a)
    (t : O × P) :
    characterField (fun a : involutionGroup psi t => Y (a : Ambient psi)) =
      characterField (fun a : involutionGroup phi t => X (a : Ambient phi)) := by
  let f : involutionGroup phi t → involutionGroup psi t := fun a =>
    ⟨ambientQuotient phi psi q hcompat a.val, a.property⟩
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨n, hn⟩ := hq (a : Ambient psi).left
    refine ⟨⟨⟨n, (a : Ambient psi).right⟩, a.property⟩, ?_⟩
    apply Subtype.ext
    exact SemidirectProduct.ext hn rfl
  have hv : (fun a : involutionGroup psi t => Y (a : Ambient psi)) ∘ f =
      (fun a : involutionGroup phi t => X (a : Ambient phi)) := by
    funext a
    exact hvalues a.val
  have he := characterField_comp_eq_of_surjective
    (fun a : involutionGroup psi t => Y (a : Ambient psi)) f hf
  rw [hv] at he
  exact he.symm

variable [Finite N] [Finite S] [Finite O] [Finite P]

/-- Descend the already selected original X, deriving kernel triviality from
its normal restriction. The actual original trace rho(q n)=chi n is retained;
no descent, field bound or new extension is supplied as a premise. -/
theorem exists_same_upper_descent (hq : Function.Surjective q)
    (chi : Irr N) (rho : Irr S) (htrace : ∀ n, rho (q n) = chi n)
    (X : CharacterExtensions (normalN phi) (bottomCharacter phi chi)) :
    ∃ Y : CharacterExtensions (normalN psi) (bottomCharacter psi rho),
      (∀ a, Y.val (ambientQuotient phi psi q hcompat a) = X.val a) ∧
      Y.val.field = X.val.field ∧ Y.val.conductor = X.val.conductor ∧
      ∀ t : O × P,
        characterField (fun a : involutionGroup psi t => Y.val (a : Ambient psi)) =
          characterField (fun a : involutionGroup phi t => X.val (a : Ambient phi)) := by
  let qN := normalQuotient phi psi q
  have hqN := normalQuotient_surjective phi psi q hq
  have hbottom : VirtualCharacter.inflateIrr qN hqN (bottomCharacter psi rho) =
      bottomCharacter phi chi := by
    apply Irr.ext
    intro n
    rw [VirtualCharacter.inflateIrr_apply, bottomCharacter_apply, bottomCharacter_apply]
    exact htrace ((normalEquiv phi).symm n)
  let Xt : CharacterExtensions (normalN phi)
      (VirtualCharacter.inflateIrr qN hqN (bottomCharacter psi rho)) :=
    ⟨X.val, fun n => (X.property n).trans (congrArg (fun c : Irr (normalN phi) => c n) hbottom).symm⟩
  obtain ⟨Y, hY⟩ := E6ZeroSplitRegularExtensionR56.descend_same_extension
    (normalN phi) (normalN psi) (ambientQuotient phi psi q hcompat)
    (ambientQuotient_surjective phi psi q hcompat hq) qN hqN
    (normalQuotient_square phi psi q hcompat) (ambientQuotient_kernel phi psi q hcompat)
    (bottomCharacter psi rho) Xt
  have hvalues : ∀ a, Y.val (ambientQuotient phi psi q hcompat a) = X.val a := hY
  have hv : (fun a => Y.val a) ∘ ambientQuotient phi psi q hcompat =
      (fun a => X.val a) := funext hvalues
  have hf := characterField_comp_eq_of_surjective (fun a => Y.val a)
    (ambientQuotient phi psi q hcompat) (ambientQuotient_surjective phi psi q hcompat hq)
  rw [hv] at hf
  have hfield : Y.val.field = X.val.field := hf.symm
  exact ⟨Y, hvalues, hfield, congrArg Feit.conductor hfield,
    fun t => graph_field_eq phi psi q hcompat hq X.val Y.val hvalues t⟩

end Feit.E6ZeroOrbitUpperDescentR57
