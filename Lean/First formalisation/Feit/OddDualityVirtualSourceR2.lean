import Feit.VirtualCharacterDeflationR2
import Feit.OddDualityFiberGeometryR2
import Feit.InductionConstituents

/-! The literal source virtual character on Delta supplies its genuine
quotient virtual character and the same signed multiplicity on the actual
normal subgroup. The diagonal kernel is supportwise representation-theoretic,
including constituents with negative coefficients. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddDualityVirtualSourceR2
open OddDualityFiberGeometryR2 VirtualDiagonalCentralizer

variable {A : Type} [Group A] (N H : Subgroup A) [N.Normal]
  (hC : centralizer N ≤ H) (V : VirtualCharacter (OddDualityFiberGeometryR2.Ambient N H))

/-- The full diagonal acts trivially in every supported actual irreducible. -/
def DiagonalActsTrivially : Prop :=
  ∀ η ∈ V.support, ∀ c : centralizer N,
    η.realization.representation (diagonalInclusion N H hC c) = 1

theorem kernelActsTrivially (hV : DiagonalActsTrivially N H hC V) :
    VirtualCharacter.KernelActsTrivially (quotientMap N H hC) V := by
  intro η hη g hg
  rw [quotientMap_ker] at hg
  obtain ⟨c, rfl⟩ := hg
  exact hV η hη c

def quotientVirtual (hV : DiagonalActsTrivially N H hC V) :
    VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC) :=
  VirtualCharacter.deflate (quotientMap N H hC) (quotientMap_surjective N H hC)
    V (kernelActsTrivially N H hC V hV)

@[simp] theorem quotientVirtual_character (hV : DiagonalActsTrivially N H hC V)
    (g : OddDualityFiberGeometryR2.Ambient N H) :
    VirtualCharacter.character (quotientVirtual N H hC V hV) (quotientMap N H hC g) =
      VirtualCharacter.character V g :=
  VirtualCharacter.deflate_character _ _ _ _ g

theorem quotientVirtual_rational (hV : DiagonalActsTrivially N H hC V)
    (hrat : ∀ g, ∃ t : ℚ, VirtualCharacter.character V g = t) :
    ∀ g, ∃ t : ℚ,
      VirtualCharacter.character (quotientVirtual N H hC V hV) (quotientMap N H hC g) = t := by
  simpa only [quotientVirtual_character] using hrat

variable [Finite A] (χ : Irr N) (β : Irr (N ⊓ H : Subgroup A))

/-- The source multiplicity on literal N times M equals the normal-subgroup
pairing used by the actual virtual multiplicity determinant. -/
theorem normal_pairing (hV : DiagonalActsTrivially N H hC V) (m : ℤ)
    (hm : characterInnerProduct
      (fun x : N × (N ⊓ H : Subgroup A) => VirtualCharacter.character V (normalInclusion N H x))
      (fun x => χ x.1 * star (β x.2)) = m) :
    characterInnerProduct (fun n : normal N H => theta N H χ β n)
      (fun n => VirtualCharacter.character (quotientVirtual N H hC V hV)
        (quotientMap N H hC n.val)) = m := by
  let : Fintype (normal N H) := Fintype.ofFinite _
  simp only [quotientVirtual_character]
  rw [characterInnerProduct_comm]
  rw [← VirtualFiberProduct.pairing_comp_equiv (normalEquiv N H)]
  simpa only [theta_normalEquiv, normalInclusion, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, Subgroup.subtype_apply] using hm

end Feit.OddDualityVirtualSourceR2

