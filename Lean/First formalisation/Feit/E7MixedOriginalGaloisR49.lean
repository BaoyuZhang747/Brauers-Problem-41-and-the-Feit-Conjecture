import Feit.E7MixedUpperGaloisR49
import Feit.E7MixedOriginalReturnTraceR49
import Feit.CharacterFieldAbsoluteHelperR12

/-! Same-X specialization of the mixed upper Galois return. The original
regular character and the original normal/field extension have the selected
R/U traces. Their fields and the retained extension torsor supply the trace
returns internally. The output nu is pinned to that SAME returnLine, so the
lower phase construction can use it without an independent line choice. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedOriginalGaloisR49
open Representation ProjectiveMatrixDuality CyclicAutomorphismAmbient
  CyclicAutomorphismRepresentationR14 E7MixedQuotientCocycleR48
  E7MixedUpperProjectiveR49 E7MixedOriginalReturnTraceR49

variable {D : Type} [Group D] [Finite D] {r : ℕ} [Nonempty (Fin r)]
  (S : Subgroup D) [S.Normal] (phiS : MulAut S)
  (R : Representation cyclotomicClosure D (Fin r → cyclotomicClosure))
  (U : Representation cyclotomicClosure (Ambient phiS) (Fin r → cyclotomicClosure))
  [IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype (R.comp S.subtype))]
  (hU : ∀ n : S, U (SemidirectProduct.inl n)=R (n : D))
  (chi : Irr D) (theta : Irr (normal phiS))
  (X : CharacterExtensions (normal phiS) theta)
  (hRtrace : ∀ d, (coordinateScalarExtension cyclotomicClosure.subtype R).character d=chi d)
  (hUtrace : ∀ x, (coordinateScalarExtension cyclotomicClosure.subtype U).character x=X.val x)
  (K : IntermediateField ℚ ℂ) (hK : K≤cyclotomicClosure)
  (hchi : chi.field≤K) (htheta : theta.field≤K)
  (hA : BrauerRealisationInput (Ambient phiS))
  (sigma : (IntermediateField.restrict hK).fixingSubgroup)
  (f : ℕ) [NeZero f] (hperiod : orderOf phiS ∣ f)
  (act : Cf f →* MulAut D)

include hU hRtrace hUtrace hchi hperiod in
theorem original_selected_upper_return :
    ∃ (nu : (D ⋊[act] Cf f) →* cyclotomicClosureˣ)
      (A : (Matrix (Fin r) (Fin r) cyclotomicClosure)ˣ),
      (∀ d : D, nu (SemidirectProduct.inl d)=1) ∧
      (∀ x : D ⋊[act] Cf f,
        nu x=(returnCoefficient (normal phiS) theta X K hK htheta hA sigma
          (generatorElement phiS))^x.right.toAdd.val) ∧
      (∀ x : D ⋊[act] Cf f,
        coefficient sigma.val.toRingEquiv (upperMatrix f act (representationMatrixOver R)
          (representationMatrixOver U (generatorElement phiS)) x)=
        scalar (nu x)*MulAut.conj A (upperMatrix f act (representationMatrixOver R)
          (representationMatrixOver U (generatorElement phiS)) x)) := by
  classical
  letI : Fintype (Ambient phiS) := Fintype.ofFinite (Ambient phiS)
  letI := CharacterFieldMultiplicityR12.coordinate_irreducible_of_irr_character
    (G := Ambient phiS) (ι := Fin r) cyclotomicClosure X.val U (funext hUtrace)
  let a := returnCoefficient (normal phiS) theta X K hK htheta hA sigma
  have ha (n : S) : a (SemidirectProduct.inl n)=1 :=
    returnCoefficient_normal (normal phiS) theta X K hK htheta hA sigma (normalEquiv phiS n)
  have hfix : FixesFieldInCyclotomicClosure chi.field sigma.val := by
    intro z hz
    exact (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property z
      ((IntermediateField.mem_restrict hK z).mpr (hchi hz))
  have hRfixed (d : D) : sigma.val (R.character d)=R.character d :=
    selected_fixed_trace R chi hRtrace sigma.val hfix d
  have hUreturn (x : Ambient phiS) : sigma.val (U.character x)=(a x : cyclotomicClosure)*U.character x :=
    original_return_trace (normal phiS) theta X K hK htheta hA sigma U hUtrace x
  exact E7MixedUpperGaloisR49.exists_same_projective_return cyclotomicClosure.subtype
    S R phiS U hU sigma.val.toRingEquiv a ha hRfixed hUreturn f hperiod act

#check original_selected_upper_return
end Feit.E7MixedOriginalGaloisR49
