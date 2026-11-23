import Feit.G2OriginalPrincipalUpperR28

/-! Both equal-sign scalar characters extend to the actual full automorphism
group. The extension is obtained from the SAME rational projector and flag
operator, then transported through the existing GLS identification. Its
coefficient fixedness and original full inertia are deductions. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.G2OriginalEqualScalarUpperR28
open Feit.EndomorphismFixedPeriodR11 Feit.G2OriginalPrincipalInterfacesR28
open Feit.CyclicAutomorphismAmbient

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f hr) (hq : 1 < (3 : ℚ) ^ f)
  (A : AutomorphismRecognition sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr
local notation "q" => (3 : ℚ) ^ f

abbrev Space (a : Bool) := ℂ ⊗[ℚ] ScalarSpace sigma f hr D hq a a

def ambientExtension (a : Bool) : Representation ℂ (Ambient phi) (Space sigma f hr D hq a) :=
  G2PrincipalScalarExtensionR28.complexExtension q hq D.hecke
    (G2OriginalPrincipalInterfacesR28.normal sigma f hr D) (normal_hecke sigma f hr D)
    a a (exceptionalUnit sigma f hr D) phi
    (G2PrincipalScalarExtensionR28.gamma_equal_commutes q hq D.hecke
      (exceptionalUnit sigma f hr D) (exceptional_hecke sigma f hr D) a)
    (exceptional_normal sigma f hr D) (by rw [A.order]; exact exceptional_period sigma f hr D)

theorem ambientExtension_inl (a : Bool) (g : S) :
    ambientExtension sigma f hr D hq A a (SemidirectProduct.inl g) =
      scalarNormal sigma f hr D hq a a g :=
  G2PrincipalScalarExtensionR28.complexExtension_inl _ _ _ _ _ _ _ _ _ _ _ _ g

variable (R : PrimitiveRecognition sigma f hr D hq)

include R in
theorem ambientExtension_irreducible (a : Bool) :
    Representation.IsIrreducible (ambientExtension sigma f hr D hq A a) :=
  G2PrincipalScalarExtensionR28.complexExtension_irreducible _ _ _ _ _ _ _ _ _ _ _ _
    (scalar_irreducible sigma f hr D hq R a a)

def automorphismExtension (a : Bool) : Representation ℂ (MulAut S) (Space sigma f hr D hq a) :=
  (ambientExtension sigma f hr D hq A a).comp A.equivalence.symm.toMonoidHom

include R in
theorem automorphismExtension_irreducible (a : Bool) :
    Representation.IsIrreducible (automorphismExtension sigma f hr D hq A a) :=
  (isIrreducible_comp_iff_of_surjective (ambientExtension sigma f hr D hq A a)
    A.equivalence.symm.toMonoidHom A.equivalence.symm.surjective).mpr
      (ambientExtension_irreducible sigma f hr D hq A R a)

theorem automorphismExtension_inner (a : Bool) (g : S) :
    automorphismExtension sigma f hr D hq A a (MulAut.conj g) =
      scalarNormal sigma f hr D hq a a g := by
  change ambientExtension sigma f hr D hq A a (A.equivalence.symm (MulAut.conj g)) = _
  rw [← A.normal_value g, MulEquiv.symm_apply_apply, ambientExtension_inl]

def upperCharacter (a : Bool) : Irr (MulAut S) :=
  Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofRepresentation
    (automorphismExtension sigma f hr D hq A a)
    (automorphismExtension_irreducible sigma f hr D hq A R a))

theorem upperCharacter_value (a : Bool) (x : MulAut S) :
    upperCharacter sigma f hr D hq A R a x =
      (automorphismExtension sigma f hr D hq A a).character x := by
  exact congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character
    (automorphismExtension sigma f hr D hq A a)
    (automorphismExtension_irreducible sigma f hr D hq A R a)) x

theorem upperCharacter_inner (a : Bool) (g : S) :
    upperCharacter sigma f hr D hq A R a (MulAut.conj g) = R.character (.inl (a, a)) g := by
  rw [upperCharacter_value]
  change LinearMap.trace ℂ _ (automorphismExtension sigma f hr D hq A a (MulAut.conj g)) = _
  rw [automorphismExtension_inner]
  exact congrFun (R.scalar_character a a) g

theorem upperCharacter_rational (a : Bool) (x : MulAut S) :
    ∃ c : ℚ, upperCharacter sigma f hr D hq A R a x = (c : ℂ) := by
  rw [upperCharacter_value]
  change ∃ c : ℚ, LinearMap.trace ℂ _ ((_ : Module.End ℚ _).baseChange ℂ) = (c : ℂ)
  rw [LinearMap.trace_baseChange]
  exact ⟨_, rfl⟩

theorem upperCharacter_coefficient_fixed (a : Bool) (delta : ℂ ≃+* ℂ) (x : MulAut S) :
    delta (upperCharacter sigma f hr D hq A R a x) =
      upperCharacter sigma f hr D hq A R a x := by
  obtain ⟨c, hc⟩ := upperCharacter_rational sigma f hr D hq A R a x
  rw [hc]
  exact map_ratCast delta c

include A in
theorem equal_character_automorphism_fixed (a : Bool) (x : MulAut S) (g : S) :
    R.character (.inl (a, a)) (x g) = R.character (.inl (a, a)) g := by
  have hc : MulAut.conj (x g) = x * MulAut.conj g * x⁻¹ := by
    apply MulEquiv.ext
    intro y
    change x g * y * (x g)⁻¹ = x (g * x.symm y * g⁻¹)
    rw [map_mul, map_mul, map_inv, x.apply_symm_apply]
  rw [← upperCharacter_inner sigma f hr D hq A R a (x g), hc,
    Irr.apply_conj, upperCharacter_inner]

end Feit.G2OriginalEqualScalarUpperR28
