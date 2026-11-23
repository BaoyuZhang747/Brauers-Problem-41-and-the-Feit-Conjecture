import Feit.CoefficientNormalIntertwinersR2
import Feit.CyclicNormalEquivalenceTransportR24
import Feit.CharacterFieldAbsoluteHelperR12

/-! The original mixed manuscript's common-basis choice, over the SAME
cyclotomic coefficient field. Published Brauer realization is used only
for the two prescribed ordinary characters. Their exact common irreducible
normal trace constructs the coefficient-field equivalence; it transports
one fixed U onto R's carrier while preserving its full original character.
No realization over a character value field is inferred. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7MixedSameCoefficientSpaceR49
open Representation ProjectiveMatrixDuality CyclicAutomorphismAmbient

private theorem extended_trace_eq
    {K L G m n : Type*} [Field K] [Field L] [Monoid G]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (phi : K →+* L) (R : Representation K G (m → K))
    (U : Representation K G (n → K)) (h : R.character=U.character) :
    (coordinateScalarExtension phi R).character=
      (coordinateScalarExtension phi U).character := by
  funext g
  rw [coordinateScalarExtension_character, coordinateScalarExtension_character, h]

private theorem align_normal
    {D : Type} [Group D] [Fintype D] (S : Subgroup D) (phiS : MulAut S)
    {r t : ℕ}
    (R : Representation cyclotomicClosure D (Fin r → cyclotomicClosure))
    (U0 : Representation cyclotomicClosure (Ambient phiS) (Fin t → cyclotomicClosure))
    [IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype (R.comp S.subtype))]
    (hc : (coordinateScalarExtension cyclotomicClosure.subtype (R.comp S.subtype)).character=
      (coordinateScalarExtension cyclotomicClosure.subtype
        (U0.comp (SemidirectProduct.inl : S →* Ambient phiS))).character) :
    ∃ U : Representation cyclotomicClosure (Ambient phiS) (Fin r → cyclotomicClosure),
      (∀ n : S, U (SemidirectProduct.inl n)=R (n : D)) ∧
      (coordinateScalarExtension cyclotomicClosure.subtype U).character=
        (coordinateScalarExtension cyclotomicClosure.subtype U0).character := by
  let R0 := U0.comp (SemidirectProduct.inl : S →* Ambient phiS)
  obtain ⟨e⟩ := coefficientEquiv_of_complex_character_eq
    (K := cyclotomicClosure) (G := S) (m := Fin r) (n := Fin t)
    cyclotomicClosure.subtype (R.comp S.subtype) R0 hc
  let U := CyclicNormalEquivalenceTransportR24.extension phiS R0 (R.comp S.subtype) e U0
  have hnormalU : ∀ n : S, U (SemidirectProduct.inl n)=R (n : D) :=
    CyclicNormalEquivalenceTransportR24.extension_inl phiS R0 (R.comp S.subtype) e U0 (fun _ => rfl)
  have htrace : U0.character=U.character := Representation.char_iso
    (CyclicNormalEquivalenceTransportR24.extensionEquiv phiS R0 (R.comp S.subtype) e U0)
  exact ⟨U,hnormalU,extended_trace_eq (K := cyclotomicClosure) (L := ℂ)
    (G := Ambient phiS) (m := Fin r) (n := Fin t) cyclotomicClosure.subtype U U0 htrace.symm⟩

private theorem same_space_of_models
    {D : Type} [Group D] [Fintype D] (S : Subgroup D) (phiS : MulAut S) {r t : ℕ}
    (rho : OrdinaryIrreducibleCharacter S) (chi : OrdinaryIrreducibleCharacter D)
    (X : OrdinaryIrreducibleCharacter (Ambient phiS))
    (hchi : ∀ n : S, chi.character (n : D)=rho.character n)
    (hX : ∀ n : S, X.character (SemidirectProduct.inl n)=rho.character n)
    (R : Representation cyclotomicClosure D (Fin r → cyclotomicClosure))
    (U0 : Representation cyclotomicClosure (Ambient phiS) (Fin t → cyclotomicClosure))
    (hR : ∀ d, (coordinateScalarExtension cyclotomicClosure.subtype R).character d=chi.character d)
    (hU0 : ∀ a, (coordinateScalarExtension cyclotomicClosure.subtype U0).character a=X.character a) :
    ∃ U : Representation cyclotomicClosure (Ambient phiS) (Fin r → cyclotomicClosure),
      (∀ a, (coordinateScalarExtension cyclotomicClosure.subtype U).character a=X.character a) ∧
      (∀ n : S, U (SemidirectProduct.inl n)=R (n : D)) ∧
      IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype (R.comp S.subtype)) := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  have hnormal : (coordinateScalarExtension cyclotomicClosure.subtype (R.comp S.subtype)).character=
      rho.character := by
    funext n
    rw [coordinateScalarExtension_domain_comp]
    change (coordinateScalarExtension cyclotomicClosure.subtype R).character (n : D)=rho.character n
    exact (hR n).trans (hchi n)
  have hc : (coordinateScalarExtension cyclotomicClosure.subtype (R.comp S.subtype)).character=
      (Irr.ofOrdinary rho : S → ℂ) := by
    simpa only [Irr.coe_ofOrdinary] using hnormal
  letI := CharacterFieldMultiplicityR12.coordinate_irreducible_of_irr_character
    (G := S) (ι := Fin r) cyclotomicClosure (Irr.ofOrdinary rho) (R.comp S.subtype) hc
  let R0 := U0.comp (SemidirectProduct.inl : S →* Ambient phiS)
  have hchars : (coordinateScalarExtension cyclotomicClosure.subtype (R.comp S.subtype)).character=
      (coordinateScalarExtension cyclotomicClosure.subtype R0).character := by
    funext n
    rw [hnormal]
    rw [show R0=U0.comp (SemidirectProduct.inl : S →* Ambient phiS) from rfl,
      coordinateScalarExtension_domain_comp]
    change rho.character n=(coordinateScalarExtension cyclotomicClosure.subtype U0).character
      (SemidirectProduct.inl n)
    exact ((hU0 _).trans (hX n)).symm
  obtain ⟨U,hnormalU,htrace⟩ := align_normal S phiS R U0 hchars
  refine ⟨U,?_,hnormalU,inferInstance⟩
  intro a
  exact (congrFun htrace a).trans (hU0 a)


variable {D : Type} [Group D] [Fintype D]
  (S : Subgroup D) (phiS : MulAut S)
  (rho : OrdinaryIrreducibleCharacter S)
  (chi : OrdinaryIrreducibleCharacter D)
  (X : OrdinaryIrreducibleCharacter (Ambient phiS))
  (hchi : ∀ n : S, chi.character (n : D)=rho.character n)
  (hX : ∀ n : S, X.character (SemidirectProduct.inl n)=rho.character n)
  (hD : BrauerRealisationInput D) (hA : BrauerRealisationInput (Ambient phiS))

include hchi hX hD hA in
/-- R and U are selected once and retain the prescribed full trace functions. -/
theorem exists_same_coefficient_space :
    ∃ (R : Representation cyclotomicClosure D (Fin chi.degree → cyclotomicClosure))
      (U : Representation cyclotomicClosure (Ambient phiS) (Fin chi.degree → cyclotomicClosure)),
      (∀ d, (coordinateScalarExtension cyclotomicClosure.subtype R).character d=chi.character d) ∧
      (∀ a, (coordinateScalarExtension cyclotomicClosure.subtype U).character a=X.character a) ∧
      (∀ n : S, U (SemidirectProduct.inl n)=R (n : D)) ∧
      IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype (R.comp S.subtype)) := by
  classical
  let MR := hD.realise chi
  let MX := hA.realise X
  let R := MR.representation
  let U0 := MX.representation
  have hR (d : D) : (coordinateScalarExtension cyclotomicClosure.subtype R).character d=
      chi.character d := by
    rw [coordinateScalarExtension_character]
    exact MR.affords d
  have hU0 (a : Ambient phiS) : (coordinateScalarExtension cyclotomicClosure.subtype U0).character a=
      X.character a := by
    rw [coordinateScalarExtension_character]
    exact MX.affords a
  obtain ⟨U,hUchar,hUnormal,hRirr⟩ :=
    same_space_of_models (r := chi.degree) (t := X.degree) S phiS rho chi X hchi hX R U0 hR hU0
  exact ⟨R,U,hR,hUchar,hUnormal,hRirr⟩

#check exists_same_coefficient_space
end Feit.E7MixedSameCoefficientSpaceR49
