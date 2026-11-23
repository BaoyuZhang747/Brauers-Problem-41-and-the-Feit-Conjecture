import Feit.G2OriginalFlagOperatorsR28
import Feit.G2PrincipalEvenTwistR28

/-! Precise cited interfaces on the SAME original fixed-point group and flag
module. Geck--Malle3.1.18/3.2.5 and Geck5.5 identify the actual primitive
ranges with principal characters; GLS3 Theorem2.5.12 gives the standard
automorphism complement. These structures do not assert existence for an
arbitrary point group. No extension, character inertia or return is an input.
The standard incidence action fixes the End/opposite convention explicitly. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.G2OriginalPrincipalInterfacesR28
open Feit.EndomorphismFixedPeriodR11 Feit.G2PrincipalHeckeEvaluationR26
open Feit.G2PrincipalHeckeSwapR26 Feit.G2PrincipalSimpleExhaustionR27

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]

structure FlagGeometry where
  borel : Subgroup (fixed sigma (2 * f))
  exceptional : Equiv.Perm ((fixed sigma (2 * f)) ⧸ borel)
  exceptional_mk : ∀ g : fixed sigma (2 * f), exceptional (QuotientGroup.mk g) =
    QuotientGroup.mk (automorphism sigma (2 * f) hr g)
  kernel : Fin 2 → Matrix ((fixed sigma (2 * f)) ⧸ borel) ((fixed sigma (2 * f)) ⧸ borel) ℚ
  normal_incidence : ∀ (g : fixed sigma (2 * f)) (i : Fin 2)
    (x y : (fixed sigma (2 * f)) ⧸ borel), kernel i x y = kernel i (g • x) (g • y)
  exceptional_incidence : ∀ (i : Fin 2) (x y : (fixed sigma (2 * f)) ⧸ borel),
    kernel i x y = kernel i.rev (exceptional x) (exceptional y)
  hecke : Hecke ((3 : ℚ) ^ f) →ₐ[ℚ] Module.End ℚ (((fixed sigma (2 * f)) ⧸ borel) → ℚ)
  generator_value : ∀ i : Fin 2,
    hecke (gen ((3 : ℚ) ^ f) i) = Matrix.toLinAlgEquiv' (kernel i)

variable (D : FlagGeometry sigma f hr)

abbrev Flag := (fixed sigma (2 * f)) ⧸ D.borel

def normal : Representation ℚ (fixed sigma (2 * f)) (Flag sigma f hr D → ℚ) :=
  G2OriginalFlagOperatorsR28.normalRepresentation sigma f D.borel

def exceptionalUnit : (Module.End ℚ (Flag sigma f hr D → ℚ))ˣ :=
  G2OriginalFlagOperatorsR28.exceptionalUnit sigma f D.borel D.exceptional

theorem normal_hecke (g : fixed sigma (2 * f)) (i : Fin 2) :
    Commute (normal sigma f hr D g) (D.hecke (gen ((3 : ℚ) ^ f) i)) :=
  G2OriginalFlagOperatorsR28.normal_hecke_commutation sigma f D.borel
    D.kernel D.normal_incidence D.hecke D.generator_value g i

theorem exceptional_hecke (i : Fin 2) :
    (exceptionalUnit sigma f hr D).val * D.hecke (gen ((3 : ℚ) ^ f) i) =
      D.hecke (gen ((3 : ℚ) ^ f) i.rev) * (exceptionalUnit sigma f hr D).val :=
  G2OriginalFlagOperatorsR28.exceptional_generator_swap sigma f D.borel D.exceptional
    D.kernel D.exceptional_incidence D.hecke D.generator_value i

theorem exceptional_normal (g : fixed sigma (2 * f)) :
    (exceptionalUnit sigma f hr D).val * normal sigma f hr D g *
      (exceptionalUnit sigma f hr D).inv =
    normal sigma f hr D (automorphism sigma (2 * f) hr g) :=
  G2OriginalFlagOperatorsR28.exceptional_normal_conjugation sigma f hr D.borel
    D.exceptional D.exceptional_mk g

theorem exceptional_period : exceptionalUnit sigma f hr D ^ (2 * f) = 1 :=
  G2OriginalFlagOperatorsR28.exceptional_period sigma f hr D.borel
    D.exceptional D.exceptional_mk

def complexFlag : Representation ℂ (fixed sigma (2 * f)) (ℂ ⊗[ℚ] (Flag sigma f hr D → ℚ)) :=
  (Module.End.baseChangeHom ℚ ℂ (Flag sigma f hr D → ℚ)).toMonoidHom.comp (normal sigma f hr D)

def Principal (chi : Irr (fixed sigma (2 * f))) : Prop :=
  characterInnerProduct (complexFlag sigma f hr D).character (chi : fixed sigma (2 * f) → ℂ) ≠ 0

variable (hq : 1 < (3 : ℚ) ^ f)

abbrev ScalarSpace (a b : Bool) :=
  G2PrincipalScalarExtensionR28.ScalarSpace ((3 : ℚ) ^ f) hq D.hecke a b

def scalarNormal (a b : Bool) :
    Representation ℂ (fixed sigma (2 * f)) (ℂ ⊗[ℚ] ScalarSpace sigma f hr D hq a b) :=
  (Module.End.baseChangeHom ℚ ℂ (ScalarSpace sigma f hr D hq a b)).toMonoidHom.comp
    (G2PrincipalScalarExtensionR28.normalRepresentation ((3 : ℚ) ^ f) hq D.hecke
      (normal sigma f hr D) (normal_hecke sigma f hr D) a b)

def twoNormal (b : Bool) : Representation ℂ (fixed sigma (2 * f))
    (G2PrincipalNormalizedMultiplicityR27.ComplexMultiplicitySpace ((3 : ℚ) ^ f) hq D.hecke b) :=
  G2PrincipalMultiplicityCyclicExtensionR28.complexRepresentation ((3 : ℚ) ^ f) hq D.hecke
    (normal sigma f hr D) (normal_hecke sigma f hr D) b

structure PrimitiveRecognition where
  character : Label → Irr (fixed sigma (2 * f))
  injective : Function.Injective character
  principal_iff : ∀ chi : Irr (fixed sigma (2 * f)),
    Principal sigma f hr D chi ↔ ∃ l : Label, character l = chi
  scalar_character : ∀ a b : Bool, (scalarNormal sigma f hr D hq a b).character =
    (character (.inl (a, b)) : fixed sigma (2 * f) → ℂ)
  two_character : ∀ b : Bool, (twoNormal sigma f hr D hq b).character =
    (character (.inr b) : fixed sigma (2 * f) → ℂ)

variable (R : PrimitiveRecognition sigma f hr D hq)

include R in
theorem scalar_irreducible (a b : Bool) :
    Representation.IsIrreducible (scalarNormal sigma f hr D hq a b) := by
  letI := (R.character (.inl (a, b))).realization.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq
    (R.character (.inl (a, b))).realization.representation (scalarNormal sigma f hr D hq a b)
  exact (R.character (.inl (a, b))).realization_character.trans (R.scalar_character a b).symm

include R in
theorem two_irreducible (b : Bool) :
    Representation.IsIrreducible (twoNormal sigma f hr D hq b) := by
  letI := (R.character (.inr b)).realization.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq
    (R.character (.inr b)).realization.representation (twoNormal sigma f hr D hq b)
  exact (R.character (.inr b)).realization_character.trans (R.two_character b).symm

theorem principal_unique_label (chi : Irr (fixed sigma (2 * f)))
    (hc : Principal sigma f hr D chi) : ∃! l : Label, R.character l = chi := by
  obtain ⟨l, hl⟩ := (R.principal_iff chi).mp hc
  exact ⟨l, hl, fun k hk => R.injective (hk.trans hl.symm)⟩

/-- GLS3 2.5.12(a,c,d,e), specialized to the SAME pinned G2 setup.
It is data supplied by the cited structural recognition, not by a proof that
an arbitrary fixed subgroup is G2. Character inertia is deliberately absent. -/
structure AutomorphismRecognition where
  order : orderOf (automorphism sigma (2 * f) hr) = 2 * f
  equivalence : CyclicAutomorphismAmbient.Ambient (automorphism sigma (2 * f) hr) ≃*
    MulAut (fixed sigma (2 * f))
  normal_value : ∀ g : fixed sigma (2 * f), equivalence (SemidirectProduct.inl g) = MulAut.conj g
  generator_value : equivalence
    (CyclicAutomorphismRepresentationR14.generatorElement (automorphism sigma (2 * f) hr)) =
    automorphism sigma (2 * f) hr

end Feit.G2OriginalPrincipalInterfacesR28
