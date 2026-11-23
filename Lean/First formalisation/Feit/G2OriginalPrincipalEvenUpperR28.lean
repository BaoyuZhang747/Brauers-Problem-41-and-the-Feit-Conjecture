import Feit.G2OriginalPrincipalUpperR28

/-! The original even-f false-label extension is corrected once by inverse I.
Its actual automorphism-group character, and the untouched true-label one,
are fixed over the SAME zeta3. The odd-f false-label case is also fixed.
The odd true-label response is retained for the matched lower construction. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.G2OriginalPrincipalEvenUpperR28
open Feit.EndomorphismFixedPeriodR11 Feit.G2OriginalPrincipalInterfacesR28
open Feit.G2OriginalPrincipalUpperR28 Feit.G2PrincipalNormalizedMultiplicityR27
open Feit.G2PrincipalMultiplicityCyclicExtensionR28 Feit.CyclicAutomorphismAmbient
open Feit.G2FixedSixCharacterR26 Feit.G2PrincipalParityResponseR28

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f hr) (hq : 1 < (3 : ℚ) ^ f)
  (A : AutomorphismRecognition sigma f hr) (hf : Even f)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr
local notation "q" => (3 : ℚ) ^ f

def ambientEven : Representation ℂ (Ambient phi) (Space sigma f hr D hq false) :=
  G2PrincipalEvenTwistR28.evenExtension phi f A.order hf hq D.hecke
    (G2OriginalPrincipalInterfacesR28.normal sigma f hr D) (normal_hecke sigma f hr D)
    (exceptionalUnit sigma f hr D) (exceptional_hecke sigma f hr D)
    (exceptional_normal sigma f hr D) (exceptional_period sigma f hr D)

theorem ambientEven_inl (g : S) :
    ambientEven sigma f hr D hq A hf (SemidirectProduct.inl g) =
      twoNormal sigma f hr D hq false g :=
  G2PrincipalEvenTwistR28.evenExtension_inl _ _ _ _ _ _ _ _ _ _ _ _ g

variable (R : PrimitiveRecognition sigma f hr D hq)

include R in
theorem ambientEven_irreducible :
    Representation.IsIrreducible (ambientEven sigma f hr D hq A hf) :=
  G2PrincipalEvenTwistR28.evenExtension_irreducible _ _ _ _ _ _ _ _ _ _ _ _
    (two_irreducible sigma f hr D hq R false)

def automorphismEven : Representation ℂ (MulAut S) (Space sigma f hr D hq false) :=
  (ambientEven sigma f hr D hq A hf).comp A.equivalence.symm.toMonoidHom

include R in
theorem automorphismEven_irreducible :
    Representation.IsIrreducible (automorphismEven sigma f hr D hq A hf) :=
  (isIrreducible_comp_iff_of_surjective (ambientEven sigma f hr D hq A hf)
    A.equivalence.symm.toMonoidHom A.equivalence.symm.surjective).mpr
      (ambientEven_irreducible sigma f hr D hq A hf R)

def evenCharacter : Irr (MulAut S) :=
  Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofRepresentation
    (automorphismEven sigma f hr D hq A hf)
    (automorphismEven_irreducible sigma f hr D hq A hf R))

theorem evenCharacter_value (a : MulAut S) :
    evenCharacter sigma f hr D hq A hf R a =
      (automorphismEven sigma f hr D hq A hf).character a :=
  congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character
    (automorphismEven sigma f hr D hq A hf)
    (automorphismEven_irreducible sigma f hr D hq A hf R)) a

theorem evenCharacter_inner (g : S) :
    evenCharacter sigma f hr D hq A hf R (MulAut.conj g) = R.character (.inr false) g := by
  rw [evenCharacter_value]
  change LinearMap.trace ℂ _
    (ambientEven sigma f hr D hq A hf (A.equivalence.symm (MulAut.conj g))) = _
  rw [← A.normal_value g, MulEquiv.symm_apply_apply, ambientEven_inl]
  exact congrFun (R.two_character false) g

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem evenCharacter_coefficient_fixed (delta : ℂ ≃+* ℂ)
    (hdelta : delta (zeta3 : ℂ) = (zeta3 : ℂ)) (a : MulAut S) :
    delta (evenCharacter sigma f hr D hq A hf R a) = evenCharacter sigma f hr D hq A hf R a := by
  simp only [evenCharacter_value]
  have hreturn (x : Space sigma f hr D hq false) :
      coefficientMap q hq D.hecke false delta (automorphismEven sigma f hr D hq A hf a x) =
        automorphismEven sigma f hr D hq A hf a (coefficientMap q hq D.hecke false delta x) :=
    G2PrincipalEvenTwistR28.evenExtension_coefficient_fixed phi f A.order hf hq D.hecke
      (G2OriginalPrincipalInterfacesR28.normal sigma f hr D) (normal_hecke sigma f hr D)
      (exceptionalUnit sigma f hr D) (exceptional_hecke sigma f hr D)
      (exceptional_normal sigma f hr D) (exceptional_period sigma f hr D)
      delta hdelta (A.equivalence.symm a) x
  exact (SemilinearCharacterTransportR22.trace_transport delta
    (coefficientMap q hq D.hecke false delta)
    (automorphismEven sigma f hr D hq A hf a)
    (automorphismEven sigma f hr D hq A hf a) hreturn).symm

include hf in
theorem true_even_coefficient_fixed (delta : ℂ ≃+* ℂ)
    (hdelta : delta (zeta3 : ℂ) = (zeta3 : ℂ)) (a : MulAut S) :
    delta (upperCharacter sigma f hr D hq A R true a) =
      upperCharacter sigma f hr D hq A R true a := by
  rw [upperCharacter_coefficient_return]
  have hline := G2PrincipalEvenTwistR28.returnLine_true_eq_one phi f A.order hf hq delta hdelta
  simp only [quotientReturn, MonoidHom.comp_apply, hline, MonoidHom.one_apply, Units.val_one, one_mul]

theorem odd_returnLine_false_eq_one (hodd : Odd f) (delta : ℂ ≃+* ℂ)
    (hdelta : delta (zeta3 : ℂ) = (zeta3 : ℂ)) :
    returnLine q hq phi f A.order false delta = 1 := by
  have hg : returnLine q hq phi f A.order false delta (generator phi) = 1 := by
    apply Units.ext
    rw [returnLine_generator, coefficientRatioUnit_value]
    exact (odd_f_responses f hq hodd delta hdelta).2
  apply MonoidHom.ext
  intro a
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (generator_spans phi a)
  simp only [map_zpow, hg, one_zpow, MonoidHom.one_apply]

theorem false_odd_coefficient_fixed (hodd : Odd f) (delta : ℂ ≃+* ℂ)
    (hdelta : delta (zeta3 : ℂ) = (zeta3 : ℂ)) (a : MulAut S) :
    delta (upperCharacter sigma f hr D hq A R false a) =
      upperCharacter sigma f hr D hq A R false a := by
  rw [upperCharacter_coefficient_return]
  have hline := odd_returnLine_false_eq_one sigma f hr hq A hodd delta hdelta
  simp only [quotientReturn, MonoidHom.comp_apply, hline, MonoidHom.one_apply, Units.val_one, one_mul]

end Feit.G2OriginalPrincipalEvenUpperR28
