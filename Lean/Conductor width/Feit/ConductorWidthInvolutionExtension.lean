import Feit.WreathTensorIrreducibility
import Feit.OrdinaryCoordinates
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic

/-! Extension to the literal binary semidirect product using the prescribed
involution operator. The operator and all outer-coset traces are retained;
no new scalar normalization or unspecified extension is selected. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthInvolutionExtension
open Representation

abbrev C2 := Multiplicative (ZMod 2)
def generator : C2 := Multiplicative.ofAdd 1

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

def involutionUnit (T : Module.End K V) (hT : T * T = 1) : (Module.End K V)ˣ :=
  ⟨T, T, hT, hT⟩

def binaryUnits (T : Module.End K V) (hT : T * T = 1) : C2 →* (Module.End K V)ˣ where
  toFun z := if z.toAdd = 0 then 1 else involutionUnit T hT
  map_one' := by simp
  map_mul' z w := by
    change (if z.toAdd + w.toAdd = 0 then 1 else involutionUnit T hT) =
      (if z.toAdd = 0 then 1 else involutionUnit T hT) *
        (if w.toAdd = 0 then 1 else involutionUnit T hT)
    have hu : involutionUnit T hT * involutionUnit T hT = 1 := by
      apply Units.ext
      exact hT
    have hz : z.toAdd = 0 ∨ z.toAdd = 1 :=
      (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _
    have hw : w.toAdd = 0 ∨ w.toAdd = 1 :=
      (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _
    rcases hz with hz | hz <;> rcases hw with hw | hw <;>
      simp [hz, hw, show (1 + 1 : ZMod 2) = 0 by decide, hu]

@[simp] theorem binaryUnits_generator (T : Module.End K V) (hT : T * T = 1) :
    binaryUnits T hT generator = involutionUnit T hT := by simp [binaryUnits, generator]

variable (φ : C2 →* MulAut G) (ρ : Representation K G V)
  (T : Module.End K V) (hT : T * T = 1)
  (hcov : ∀ g : G, T * ρ g = ρ (φ generator g) * T)

include hcov in
theorem covariance (z : C2) :
    ρ.asGroupHom.comp (φ z).toMonoidHom =
      (MulAut.conj (binaryUnits T hT z)).toMonoidHom.comp ρ.asGroupHom := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  have hz : z.toAdd = 0 ∨ z.toAdd = 1 :=
    (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) _
  rcases hz with hz | hz
  · have hz' : z = 1 := Multiplicative.toAdd.injective hz
    subst z
    simp
  · have hz' : z = generator := Multiplicative.toAdd.injective hz
    subst z
    change ρ (φ generator g) = T * ρ g * T
    rw [hcov, mul_assoc, hT, mul_one]

def representation : Representation K (G ⋊[φ] C2) V :=
  (Units.coeHom (Module.End K V)).comp
    (SemidirectProduct.lift ρ.asGroupHom (binaryUnits T hT) (covariance φ ρ T hT hcov))

theorem representation_apply (x : G ⋊[φ] C2) :
    representation φ ρ T hT hcov x =
      ρ x.left * (if x.right.toAdd = 0 then 1 else T) := by
  change ρ x.left *
    (if x.right.toAdd = 0 then (1 : (Module.End K V)ˣ) else involutionUnit T hT).val = _
  split_ifs <;> rfl

@[simp] theorem representation_inl (g : G) :
    representation φ ρ T hT hcov (SemidirectProduct.inl g) = ρ g := by
  rw [representation_apply]
  simp

@[simp] theorem representation_generator :
    representation φ ρ T hT hcov (SemidirectProduct.inr generator) = T := by
  rw [representation_apply]
  simp [generator]

theorem representation_coset (g : G) :
    representation φ ρ T hT hcov
      (SemidirectProduct.inl g * SemidirectProduct.inr generator) = ρ g * T := by
  rw [map_mul, representation_inl, representation_generator]

theorem representation_restrict :
    (representation φ ρ T hT hcov).comp (SemidirectProduct.inl : G →* G ⋊[φ] C2) = ρ :=
  MonoidHom.ext (representation_inl φ ρ T hT hcov)

theorem representation_irreducible [IsIrreducible ρ] :
    IsIrreducible (representation φ ρ T hT hcov) := by
  letI : IsIrreducible ((representation φ ρ T hT hcov).comp
      (SemidirectProduct.inl : G →* G ⋊[φ] C2)) :=
    (representation_restrict φ ρ T hT hcov).symm ▸ inferInstance
  exact WreathTensor.irreducible_of_comp (representation φ ρ T hT hcov)
    (SemidirectProduct.inl : G →* G ⋊[φ] C2)

end Feit.ConductorWidthInvolutionExtension
