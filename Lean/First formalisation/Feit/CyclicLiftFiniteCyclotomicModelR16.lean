import Feit.FiniteCyclotomicRealisation
import Feit.CyclicLiftSourceTransportR14
import Feit.WreathTensorIrreducibility

/-! One finite cyclotomic model of the SAME chosen cyclic-lift representation.
The existing Brauer input is used on that actual finite carrier, separately
from the Carter geometric inputs. One whole-source equivalence also identifies
the lower restriction and the distinguished source operator. No realization
over an arbitrarily prescribed field or the character-value field is inferred. -/

noncomputable section
namespace Feit.CyclicLiftFiniteCyclotomicModelR16
open CyclicLiftSourceTransportR14 CyclicLiftQuotientR14

variable {G : Type*} [Group G] [Fintype G]
  (phi : MulAut G) (L : Subgroup G) (n : G) {d : ℕ}
  (ρ : Representation ℂ L (Fin d → ℂ))
  (Ξ : Representation ℂ (carrier phi L n) (Fin d → ℂ))
  (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)
  (hirr : Representation.IsIrreducible ρ)

include hext hirr in
theorem original_irreducible : Representation.IsIrreducible Ξ := by
  have hres : Ξ.comp (lowerHom phi L n) = ρ := MonoidHom.ext hext
  letI : Representation.IsIrreducible (Ξ.comp (lowerHom phi L n)) := hres.symm ▸ hirr
  exact WreathTensor.irreducible_of_comp Ξ (lowerHom phi L n)

def ordinary : OrdinaryIrreducibleCharacter (carrier phi L n) where
  dimension := d
  representation := Ξ
  irreducible := original_irreducible phi L n ρ Ξ hext hirr

variable (hB : BrauerRealisationInput (carrier phi L n))

def model : FiniteCyclotomicRealisation (ordinary phi L n ρ Ξ hext hirr) :=
  hB.finiteRealise (ordinary phi L n ρ Ξ hext hirr)

local notation "R" => model phi L n ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field
  (model phi L n ρ Ξ hext hirr hB)

def comparison : Representation.Equiv Ξ
    (coordinateScalarExtension (K).subtype (R).representation) := (R).equivalence

def lower : Representation K L (Fin d → K) :=
  (R).representation.comp (lowerHom phi L n)

theorem lower_restriction (l : L) :
    (R).representation (lowerHom phi L n l) = lower phi L n ρ Ξ hext hirr hB l := rfl

def lowerComparison : Representation.Equiv ρ
    (coordinateScalarExtension (K).subtype (lower phi L n ρ Ξ hext hirr hB)) := by
  let e := comparison phi L n ρ Ξ hext hirr hB
  refine Representation.Equiv.mk e.toLinearEquiv ?_
  intro l
  apply LinearMap.ext
  intro v
  have h := LinearMap.congr_fun
    (e.toIntertwiningMap.isIntertwining' (lowerHom phi L n l)) v
  rw [hext] at h
  exact h

theorem lowerComparison_linear :
    (lowerComparison phi L n ρ Ξ hext hirr hB).toLinearEquiv =
      (comparison phi L n ρ Ξ hext hirr hB).toLinearEquiv := rfl

theorem comparison_source (v : Fin d → ℂ) :
    (comparison phi L n ρ Ξ hext hirr hB).toLinearEquiv
        ((sourceUnit phi L n Ξ).val v) =
      coordinateScalarExtension (K).subtype (R).representation (generator phi L n)
        ((comparison phi L n ρ Ξ hext hirr hB).toLinearEquiv v) := by
  exact LinearMap.congr_fun
    ((comparison phi L n ρ Ξ hext hirr hB).toIntertwiningMap.isIntertwining'
      (generator phi L n)) v

theorem lower_character (l : L) :
    ((lower phi L n ρ Ξ hext hirr hB).character l : ℂ) = ρ.character l := by
  have h := congrFun (Representation.char_iso
    (lowerComparison phi L n ρ Ξ hext hirr hB)) l
  rw [coordinateScalarExtension_character] at h
  exact h.symm

theorem lower_absolutely_irreducible : Representation.IsIrreducible
    (coordinateScalarExtension (K).subtype (lower phi L n ρ Ξ hext hirr hB)) := by
  letI := hirr
  exact isIrreducible_of_representationEquiv
    (lowerComparison phi L n ρ Ξ hext hirr hB).symm

end Feit.CyclicLiftFiniteCyclotomicModelR16
