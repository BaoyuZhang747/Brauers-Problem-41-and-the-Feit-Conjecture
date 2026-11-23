import Feit.FiniteAlternatingDescentR8
import Feit.FiniteBimoduleContractionR8
import Feit.OddDualityVirtualSourceR2

/-! Actual finite degreewise representations on the original fibre product
give the integral virtual character and genuine centralizer-diagonal quotient
used by the manuscript. The kernel is checked degreewise, including every
supported signed constituent. The selected normal multiplicity follows from
the exact inverse-right contraction identity, without a multiplicity oracle.
Construction of the algebraic action and its cohomological realization is
separate; none is inferred from an action on geometric points. -/
noncomputable section
namespace Feit.SkewLeviEulerVirtualR8
open VirtualDiagonalCentralizer OddDualityFiberGeometryR2
open FiniteAlternatingCharacterR8 FiniteAlternatingDescentR8 FiniteBimoduleContractionR8
variable {A : Type} [Group A] [Finite A] (N B : Subgroup A) [N.Normal]
  (hC : centralizer N ≤ B)
  (d : ℕ → ℕ) (R : ∀ i, Representation ℂ (OddDualityFiberGeometryR2.Ambient N B) (Fin (d i) → ℂ))
  (last : ℕ)
  (hdiag : ∀ i, ∀ c : centralizer N, R i (diagonalInclusion N B hC c)=1)

include hdiag in
theorem degreewise_kernel (i : ℕ) : (quotientMap N B hC).ker ≤ (R i).ker := by
  intro g hg
  rw [quotientMap_ker] at hg
  obtain ⟨c,rfl⟩ := hg
  exact hdiag i c

include hdiag in
theorem supported_diagonal :
    OddDualityVirtualSourceR2.DiagonalActsTrivially N B hC (virtualCharacter d R last) := by
  have hk := supported_kernel (quotientMap N B hC) (quotientMap_surjective N B hC)
    d R last (degreewise_kernel N B hC d R hdiag)
  intro eta heta c
  apply hk eta heta
  rw [quotientMap_ker]
  exact ⟨c,rfl⟩

def quotient : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N B hC) :=
  OddDualityVirtualSourceR2.quotientVirtual N B hC (virtualCharacter d R last)
    (supported_diagonal N B hC d R last hdiag)

theorem quotient_values (g : OddDualityFiberGeometryR2.Ambient N B) :
    VirtualCharacter.character (quotient N B hC d R last hdiag) (quotientMap N B hC g)=
      trace d R last g := by
  rw [quotient, OddDualityVirtualSourceR2.quotientVirtual_character, character_values]

theorem quotient_integer (hint : ∀ g, ∃ z : ℤ, trace d R last g=(z:ℂ)) :
    ∀ q, ∃ z : ℤ, VirtualCharacter.character (quotient N B hC d R last hdiag) q=(z:ℂ) := by
  intro q
  obtain ⟨g,rfl⟩ := quotientMap_surjective N B hC q
  rw [quotient_values]
  exact hint g

theorem normal_signed_pairing (chi : Irr N) (beta : Irr (N ⊓ B : Subgroup A)) (z : ℤ)
    (hcontract : contract (fun x => trace d R last (normalInclusion N B x)) (beta: _ → ℂ)=
      fun n => (z:ℂ)*chi n) :
    characterInnerProduct (fun n : normal N B => theta N B chi beta n)
      (fun n => VirtualCharacter.character (quotient N B hC d R last hdiag)
        (quotientMap N B hC n.val))=(z:ℂ) := by
  letI : Fintype N := Fintype.ofFinite N
  letI : Fintype (N ⊓ B : Subgroup A) := Fintype.ofFinite (N ⊓ B : Subgroup A)
  apply OddDualityVirtualSourceR2.normal_pairing N B hC (virtualCharacter d R last)
    chi beta (supported_diagonal N B hC d R last hdiag) z
  rw [characterInnerProduct_comm]
  simp only [character_values]
  rw [← pairing_conjugate, hcontract,
    ← VirtualCharacter.character_single, VirtualCharacter.coefficient_eq_pairing]
  simp
end Feit.SkewLeviEulerVirtualR8
