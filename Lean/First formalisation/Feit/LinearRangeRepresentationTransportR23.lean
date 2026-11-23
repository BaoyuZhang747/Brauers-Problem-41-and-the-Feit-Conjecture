import Mathlib.RepresentationTheory.Character
import Mathlib.Algebra.Module.Submodule.Equiv

/-! Transport a supplied representation through an injective map with its
specified image. The equivalence has exactly that ambient value, and its
conjugate has the same character. No representation is selected. -/
noncomputable section
namespace Feit.LinearRangeRepresentationTransportR23

variable {K V U L : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U] [Monoid L]
  (q : V →ₗ[K] U) (hq : Function.Injective q)
  (S : Submodule K U) (hS : LinearMap.range q = S)

def rangeEquiv : V ≃ₗ[K] S :=
  (LinearEquiv.ofInjective q hq).trans (LinearEquiv.ofEq (LinearMap.range q) S hS)

theorem rangeEquiv_value (x : V) :
    ((rangeEquiv q hq S hS) x).val = q x := rfl

def transport (R : Representation K L V) : Representation K L S :=
  (rangeEquiv q hq S hS).conjRingEquiv.toMonoidHom.comp R

theorem transport_apply (R : Representation K L V) (a : L) (x : S) :
    transport q hq S hS R a x =
      rangeEquiv q hq S hS (R a ((rangeEquiv q hq S hS).symm x)) := rfl

def representationEquiv (R : Representation K L V) :
    Representation.Equiv R (transport q hq S hS R) :=
  Representation.Equiv.mk (rangeEquiv q hq S hS) (fun a => by
    apply LinearMap.ext
    intro x
    change rangeEquiv q hq S hS (R a x) =
      rangeEquiv q hq S hS (R a
        ((rangeEquiv q hq S hS).symm ((rangeEquiv q hq S hS) x)))
    rw [LinearEquiv.symm_apply_apply])

theorem transport_character (R : Representation K L V) :
    Representation.character (transport q hq S hS R) = Representation.character R :=
  (Representation.char_iso (representationEquiv q hq S hS R)).symm

end Feit.LinearRangeRepresentationTransportR23
