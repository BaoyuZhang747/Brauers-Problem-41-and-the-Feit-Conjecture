import Feit.CyclicLiftSourceTransportR14
import Feit.CharacterTransport
import Feit.ScalarExtensionHom

/-! The actual normal subgroup of the cyclic lift carrier is the original
Levi group. The SAME extension restriction transports traces and absolute
irreducibility, without a replacement lower representation. -/
noncomputable section
namespace Feit.CyclicLiftRestrictionR15
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {S : Type*} [Group S] (phi : MulAut S) (L : Subgroup S) (n : S)

def lowerEquiv : L ≃* (lower phi L).subgroupOf (carrier phi L n) :=
  (CyclicLiftGeometryR14.lowerEquiv phi L).trans
    (Subgroup.subgroupOfEquivOfLe (show lower phi L ≤ carrier phi L n from le_sup_left)).symm

theorem lowerEquiv_val (l : L) :
    (lowerEquiv phi L n l).val = lowerHom phi L n l := rfl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (Ξ : Representation K (carrier phi L n) V) (ρ : Representation K L V)
  (hext : ∀ l : L, Ξ (lowerHom phi L n l) = ρ l)

include hext in
theorem restriction_eq :
    Ξ.comp ((lower phi L).subgroupOf (carrier phi L n)).subtype =
      ρ.comp (lowerEquiv phi L n).symm.toMonoidHom := by
  apply MonoidHom.ext
  intro l
  obtain ⟨l, rfl⟩ := (lowerEquiv phi L n).surjective l
  change Ξ (lowerEquiv phi L n l).val = ρ ((lowerEquiv phi L n).symm (lowerEquiv phi L n l))
  rw [lowerEquiv_val, MulEquiv.symm_apply_apply]
  exact hext l

include hext in
theorem restriction_character (l : (lower phi L).subgroupOf (carrier phi L n)) :
    Representation.character (Ξ.comp ((lower phi L).subgroupOf (carrier phi L n)).subtype) l =
      ρ.character ((lowerEquiv phi L n).symm l) := by
  rw [restriction_eq phi L n Ξ ρ hext]
  rfl

include hext in
theorem restriction_trace_fixed (γ : K ≃+* K)
    (hfix : ∀ l : L, γ (ρ.character l) = ρ.character l)
    (l : (lower phi L).subgroupOf (carrier phi L n)) :
    γ (Representation.character (Ξ.comp ((lower phi L).subgroupOf (carrier phi L n)).subtype) l) =
      Representation.character (Ξ.comp ((lower phi L).subgroupOf (carrier phi L n)).subtype) l := by
  rw [restriction_character phi L n Ξ ρ hext]
  exact hfix _

variable {I : Type*} [Fintype I] [DecidableEq I]
  (φ : K →+* ℂ)
  (Ξ₀ : Representation K (carrier phi L n) (I → K))
  (ρ₀ : Representation K L (I → K))
  (hext₀ : ∀ l : L, Ξ₀ (lowerHom phi L n l) = ρ₀ l)
  [Representation.IsIrreducible (coordinateScalarExtension φ ρ₀)]

include hext₀ in
theorem restriction_absolutely_irreducible :
    Representation.IsIrreducible (coordinateScalarExtension φ
      (Ξ₀.comp ((lower phi L).subgroupOf (carrier phi L n)).subtype)) := by
  rw [restriction_eq phi L n Ξ₀ ρ₀ hext₀]
  change Representation.IsIrreducible
    ((coordinateScalarExtension φ ρ₀).comp (lowerEquiv phi L n).symm.toMonoidHom)
  exact (isIrreducible_comp_iff_of_surjective _ _
    (lowerEquiv phi L n).symm.surjective).mpr inferInstance

end Feit.CyclicLiftRestrictionR15
