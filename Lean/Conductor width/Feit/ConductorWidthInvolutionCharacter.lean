import Feit.ConductorWidthInvolutionExtension

/-! Actual ordinary irreducible extension with exact prescribed-operator
trace on the binary outer coset. -/

noncomputable section
namespace Feit.ConductorWidthInvolutionExtension
open Representation

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (φ : C2 →* MulAut G) (ρ : Representation ℂ G V)
  (T : Module.End ℂ V) (hT : T * T = 1)
  (hcov : ∀ g : G, T * ρ g = ρ (φ generator g) * T)
  (hρ : IsIrreducible ρ)

local instance : Finite (G ⋊[φ] C2) :=
  Finite.of_equiv (G × C2) SemidirectProduct.equivProd.symm

def ordinary : OrdinaryIrreducibleCharacter (G ⋊[φ] C2) := by
  letI := hρ
  exact .ofRepresentation (representation φ ρ T hT hcov)
    (representation_irreducible φ ρ T hT hcov)

theorem ordinary_character :
    (ordinary φ ρ T hT hcov hρ).character = (representation φ ρ T hT hcov).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

theorem ordinary_degree :
    (ordinary φ ρ T hT hcov hρ).degree = Module.finrank ℂ V := rfl

theorem ordinary_inl (g : G) :
    (ordinary φ ρ T hT hcov hρ).character (SemidirectProduct.inl g) = ρ.character g := by
  rw [ordinary_character]
  change LinearMap.trace ℂ V (representation φ ρ T hT hcov (SemidirectProduct.inl g)) = _
  rw [representation_inl]
  rfl

theorem ordinary_generator :
    (ordinary φ ρ T hT hcov hρ).character (SemidirectProduct.inr generator) =
      LinearMap.trace ℂ V T := by
  rw [ordinary_character]
  change LinearMap.trace ℂ V
    (representation φ ρ T hT hcov (SemidirectProduct.inr generator)) = _
  rw [representation_generator]

theorem ordinary_coset (g : G) :
    (ordinary φ ρ T hT hcov hρ).character
      (SemidirectProduct.inl g * SemidirectProduct.inr generator) =
      LinearMap.trace ℂ V (ρ g * T) := by
  rw [ordinary_character]
  change LinearMap.trace ℂ V (representation φ ρ T hT hcov
    (SemidirectProduct.inl g * SemidirectProduct.inr generator)) = _
  rw [representation_coset]

theorem ordinary_apply (x : G ⋊[φ] C2) :
    (ordinary φ ρ T hT hcov hρ).character x =
      LinearMap.trace ℂ V (ρ x.left * (if x.right.toAdd = 0 then 1 else T)) := by
  rw [ordinary_character]
  change LinearMap.trace ℂ V (representation φ ρ T hT hcov x) = _
  rw [representation_apply]

end Feit.ConductorWidthInvolutionExtension
