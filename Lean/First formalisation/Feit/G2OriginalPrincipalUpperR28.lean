import Feit.G2OriginalPrincipalInterfacesR28
import Feit.SemilinearCharacterTransportR22

/-! The SAME two primitive-range characters extend to the actual automorphism
group through the precise GLS dictionary. Full inertia and all-element
coefficient response are deductions. The four scalar labels and the matched
lower pair remain separate consumers; this is not the whole proposition. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.G2OriginalPrincipalUpperR28
open Feit.EndomorphismFixedPeriodR11 Feit.G2OriginalPrincipalInterfacesR28
open Feit.G2PrincipalNormalizedMultiplicityR27 Feit.CyclicAutomorphismAmbient

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f hr) (hq : 1 < (3 : ℚ) ^ f)
  (A : AutomorphismRecognition sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr
local notation "q" => (3 : ℚ) ^ f

abbrev Space (b : Bool) := ComplexMultiplicitySpace q hq D.hecke b

def ambientExtension (b : Bool) : Representation ℂ (Ambient phi) (Space sigma f hr D hq b) :=
  G2PrincipalMultiplicityCyclicExtensionR28.extension q hq D.hecke
    (G2OriginalPrincipalInterfacesR28.normal sigma f hr D) (normal_hecke sigma f hr D)
    (exceptionalUnit sigma f hr D) (exceptional_hecke sigma f hr D) phi
    (exceptional_normal sigma f hr D) f (exceptional_period sigma f hr D) A.order b

theorem ambientExtension_inl (b : Bool) (g : S) :
    ambientExtension sigma f hr D hq A b (SemidirectProduct.inl g) =
      twoNormal sigma f hr D hq b g :=
  G2PrincipalMultiplicityCyclicExtensionR28.extension_inl _ _ _ _ _ _ _ _ _ _ _ _ b g

variable (R : PrimitiveRecognition sigma f hr D hq)

include R in
theorem ambientExtension_irreducible (b : Bool) :
    Representation.IsIrreducible (ambientExtension sigma f hr D hq A b) :=
  G2PrincipalMultiplicityCyclicExtensionR28.extension_irreducible _ _ _ _ _ _ _ _ _ _ _ _ b
    (two_irreducible sigma f hr D hq R b)

def automorphismExtension (b : Bool) : Representation ℂ (MulAut S) (Space sigma f hr D hq b) :=
  (ambientExtension sigma f hr D hq A b).comp A.equivalence.symm.toMonoidHom

include R in
theorem automorphismExtension_irreducible (b : Bool) :
    Representation.IsIrreducible (automorphismExtension sigma f hr D hq A b) :=
  (isIrreducible_comp_iff_of_surjective (ambientExtension sigma f hr D hq A b)
    A.equivalence.symm.toMonoidHom A.equivalence.symm.surjective).mpr
      (ambientExtension_irreducible sigma f hr D hq A R b)

theorem automorphismExtension_inner (b : Bool) (g : S) :
    automorphismExtension sigma f hr D hq A b (MulAut.conj g) =
      twoNormal sigma f hr D hq b g := by
  change ambientExtension sigma f hr D hq A b (A.equivalence.symm (MulAut.conj g)) = _
  rw [← A.normal_value g, MulEquiv.symm_apply_apply, ambientExtension_inl]

theorem automorphismExtension_inner_character (b : Bool) (g : S) :
    (automorphismExtension sigma f hr D hq A b).character (MulAut.conj g) =
      R.character (.inr b) g := by
  change LinearMap.trace ℂ _ (automorphismExtension sigma f hr D hq A b (MulAut.conj g)) = _
  rw [automorphismExtension_inner]
  exact congrFun (R.two_character b) g

def upperCharacter (b : Bool) : Irr (MulAut S) :=
  Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofRepresentation
    (automorphismExtension sigma f hr D hq A b)
    (automorphismExtension_irreducible sigma f hr D hq A R b))

theorem upperCharacter_value (b : Bool) (a : MulAut S) :
    upperCharacter sigma f hr D hq A R b a =
      (automorphismExtension sigma f hr D hq A b).character a := by
  exact congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character
    (automorphismExtension sigma f hr D hq A b)
    (automorphismExtension_irreducible sigma f hr D hq A R b)) a

theorem upperCharacter_inner (b : Bool) (g : S) :
    upperCharacter sigma f hr D hq A R b (MulAut.conj g) = R.character (.inr b) g := by
  rw [upperCharacter_value, automorphismExtension_inner_character sigma f hr D hq A R]

include A in
theorem two_character_automorphism_fixed (b : Bool) (a : MulAut S) (g : S) :
    R.character (.inr b) (a g) = R.character (.inr b) g := by
  have hc : MulAut.conj (a g) = a * MulAut.conj g * a⁻¹ := by
    apply MulEquiv.ext
    intro x
    change a g * x * (a g)⁻¹ = a (g * a.symm x * g⁻¹)
    rw [map_mul, map_mul, map_inv, a.apply_symm_apply]
  rw [← upperCharacter_inner sigma f hr D hq A R b (a g), hc,
    Irr.apply_conj, upperCharacter_inner]

def quotientReturn (b : Bool) (delta : ℂ ≃+* ℂ) : MulAut S →* ℂˣ :=
  ((G2PrincipalMultiplicityCyclicExtensionR28.returnLine q hq phi f A.order b delta).comp
    (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi))).comp A.equivalence.symm.toMonoidHom

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem upperCharacter_coefficient_return (b : Bool) (delta : ℂ ≃+* ℂ) (a : MulAut S) :
    delta (upperCharacter sigma f hr D hq A R b a) =
      (quotientReturn sigma f hr hq A b delta a : ℂ) *
        upperCharacter sigma f hr D hq A R b a := by
  simp only [upperCharacter_value]
  let c : ℂ := quotientReturn sigma f hr hq A b delta a
  have hreturn (x : Space sigma f hr D hq b) :
      coefficientMap q hq D.hecke b delta (automorphismExtension sigma f hr D hq A b a x) =
        (c • automorphismExtension sigma f hr D hq A b a)
          (coefficientMap q hq D.hecke b delta x) :=
    G2PrincipalMultiplicityCyclicExtensionR28.extension_coefficient_return q hq D.hecke
      (G2OriginalPrincipalInterfacesR28.normal sigma f hr D) (normal_hecke sigma f hr D)
      (exceptionalUnit sigma f hr D) (exceptional_hecke sigma f hr D) phi
      (exceptional_normal sigma f hr D) f (exceptional_period sigma f hr D) A.order b delta
      (A.equivalence.symm a) x
  have ht := SemilinearCharacterTransportR22.trace_transport delta
    (coefficientMap q hq D.hecke b delta)
    (automorphismExtension sigma f hr D hq A b a)
    (c • automorphismExtension sigma f hr D hq A b a) hreturn
  simpa only [map_smul, smul_eq_mul, Representation.character] using ht.symm

end Feit.G2OriginalPrincipalUpperR28
