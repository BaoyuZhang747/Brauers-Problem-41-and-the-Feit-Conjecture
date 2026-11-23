import Feit.G2OriginalScalarInertiaR28

/-! Mixed scalar characters extend to their actual original inertia subgroup.
The SAME Gamma squared constructs the rational field-cyclic extension. The
derived inertia equality, not a supplied stabilizer hypothesis, transports it
to the original subgroup of Aut(S). The upper witness is fixed before delta. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.G2OriginalMixedScalarUpperR28
open Feit.EndomorphismFixedPeriodR11 Feit.G2OriginalPrincipalInterfacesR28
open Feit.CyclicAutomorphismAmbient

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f hr) (hq : 1 < (3 : ℚ) ^ f)
  (R : PrimitiveRecognition sigma f hr D hq)
  (A : AutomorphismRecognition sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr
local notation "q" => (3 : ℚ) ^ f

abbrev Space (a b : Bool) := ℂ ⊗[ℚ] ScalarSpace sigma f hr D hq a b

def ambientExtension (a b : Bool) : Representation ℂ (Ambient (phi ^ 2))
    (Space sigma f hr D hq a b) :=
  G2PrincipalScalarExtensionR28.complexExtension q hq D.hecke
    (G2OriginalPrincipalInterfacesR28.normal sigma f hr D) (normal_hecke sigma f hr D)
    a b (exceptionalUnit sigma f hr D ^ 2) (phi ^ 2)
    (G2PrincipalScalarExtensionR28.gamma_square_commutes q hq D.hecke
      (exceptionalUnit sigma f hr D) (exceptional_hecke sigma f hr D) a b)
    (G2PrincipalScalarExtensionR28.gamma_square_normal
      (G2OriginalPrincipalInterfacesR28.normal sigma f hr D) (exceptionalUnit sigma f hr D)
      phi (exceptional_normal sigma f hr D))
    (G2PrincipalScalarExtensionR28.field_period (exceptionalUnit sigma f hr D)
      phi f (exceptional_period sigma f hr D) A.order)

theorem ambientExtension_inl (a b : Bool) (g : S) :
    ambientExtension sigma f hr D hq A a b (SemidirectProduct.inl g) =
      scalarNormal sigma f hr D hq a b g :=
  G2PrincipalScalarExtensionR28.complexExtension_inl _ _ _ _ _ _ _ _ _ _ _ _ g

include R in
theorem ambientExtension_irreducible (a b : Bool) :
    Representation.IsIrreducible (ambientExtension sigma f hr D hq A a b) :=
  G2PrincipalScalarExtensionR28.complexExtension_irreducible _ _ _ _ _ _ _ _ _ _ _ _
    (scalar_irreducible sigma f hr D hq R a b)

def inertiaEquiv (a b : Bool) (hne : a ≠ b) :
    Ambient (phi ^ 2) ≃* characterStabilizer (R.character (.inl (a, b))) :=
  ((CyclicSquareAmbientR19.squareEquiv phi).trans
    ((CyclicSquareAmbientR19.squareSubgroup phi).equivMapOfInjective
      A.equivalence.toMonoidHom A.equivalence.injective)).trans
    (MulEquiv.subgroupCongr
      (G2OriginalScalarInertiaR28.mixed_inertia_eq_field sigma f hr D hq R A a b hne).symm)

theorem inertiaEquiv_inl_val (a b : Bool) (hne : a ≠ b) (g : S) :
    (inertiaEquiv sigma f hr D hq R A a b hne (SemidirectProduct.inl g) : MulAut S) =
      MulAut.conj g := by
  change A.equivalence (CyclicSquareAmbientR19.inclusion phi (SemidirectProduct.inl g)) = _
  rw [CyclicSquareAmbientR19.inclusion_inl, A.normal_value]

def normalEmbedding (a b : Bool) (hne : a ≠ b) :
    S →* characterStabilizer (R.character (.inl (a, b))) :=
  (inertiaEquiv sigma f hr D hq R A a b hne).toMonoidHom.comp SemidirectProduct.inl

theorem normalEmbedding_val (a b : Bool) (hne : a ≠ b) (g : S) :
    (normalEmbedding sigma f hr D hq R A a b hne g : MulAut S) = MulAut.conj g :=
  inertiaEquiv_inl_val sigma f hr D hq R A a b hne g

def inertiaExtension (a b : Bool) (hne : a ≠ b) :
    Representation ℂ (characterStabilizer (R.character (.inl (a, b))))
      (Space sigma f hr D hq a b) :=
  (ambientExtension sigma f hr D hq A a b).comp
    (inertiaEquiv sigma f hr D hq R A a b hne).symm.toMonoidHom

theorem inertiaExtension_irreducible (a b : Bool) (hne : a ≠ b) :
    Representation.IsIrreducible (inertiaExtension sigma f hr D hq R A a b hne) :=
  (isIrreducible_comp_iff_of_surjective (ambientExtension sigma f hr D hq A a b)
    (inertiaEquiv sigma f hr D hq R A a b hne).symm.toMonoidHom
    (inertiaEquiv sigma f hr D hq R A a b hne).symm.surjective).mpr
      (ambientExtension_irreducible sigma f hr D hq R A a b)

theorem inertiaExtension_normal (a b : Bool) (hne : a ≠ b) (g : S) :
    inertiaExtension sigma f hr D hq R A a b hne
      (normalEmbedding sigma f hr D hq R A a b hne g) = scalarNormal sigma f hr D hq a b g := by
  change ambientExtension sigma f hr D hq A a b
    ((inertiaEquiv sigma f hr D hq R A a b hne).symm
      (inertiaEquiv sigma f hr D hq R A a b hne (SemidirectProduct.inl g))) = _
  rw [MulEquiv.symm_apply_apply, ambientExtension_inl]

def upperCharacter (a b : Bool) (hne : a ≠ b) :
    Irr (characterStabilizer (R.character (.inl (a, b)))) :=
  Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofRepresentation
    (inertiaExtension sigma f hr D hq R A a b hne)
    (inertiaExtension_irreducible sigma f hr D hq R A a b hne))

theorem upperCharacter_value (a b : Bool) (hne : a ≠ b)
    (x : characterStabilizer (R.character (.inl (a, b)))) :
    upperCharacter sigma f hr D hq R A a b hne x =
      (inertiaExtension sigma f hr D hq R A a b hne).character x := by
  exact congrFun (OrdinaryIrreducibleCharacter.ofRepresentation_character
    (inertiaExtension sigma f hr D hq R A a b hne)
    (inertiaExtension_irreducible sigma f hr D hq R A a b hne)) x

theorem upperCharacter_normal (a b : Bool) (hne : a ≠ b) (g : S) :
    upperCharacter sigma f hr D hq R A a b hne
      (normalEmbedding sigma f hr D hq R A a b hne g) = R.character (.inl (a, b)) g := by
  rw [upperCharacter_value]
  change LinearMap.trace ℂ _ (inertiaExtension sigma f hr D hq R A a b hne
    (normalEmbedding sigma f hr D hq R A a b hne g)) = _
  rw [inertiaExtension_normal]
  exact congrFun (R.scalar_character a b) g

theorem upperCharacter_rational (a b : Bool) (hne : a ≠ b)
    (x : characterStabilizer (R.character (.inl (a, b)))) :
    ∃ c : ℚ, upperCharacter sigma f hr D hq R A a b hne x = (c : ℂ) := by
  rw [upperCharacter_value]
  change ∃ c : ℚ, LinearMap.trace ℂ _ ((_ : Module.End ℚ _).baseChange ℂ) = (c : ℂ)
  rw [LinearMap.trace_baseChange]
  exact ⟨_, rfl⟩

theorem upperCharacter_coefficient_fixed (a b : Bool) (hne : a ≠ b)
    (delta : ℂ ≃+* ℂ) (x : characterStabilizer (R.character (.inl (a, b)))) :
    delta (upperCharacter sigma f hr D hq R A a b hne x) =
      upperCharacter sigma f hr D hq R A a b hne x := by
  obtain ⟨c, hc⟩ := upperCharacter_rational sigma f hr D hq R A a b hne x
  rw [hc]
  exact map_ratCast delta c

end Feit.G2OriginalMixedScalarUpperR28
