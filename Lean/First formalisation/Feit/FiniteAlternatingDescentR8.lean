import Feit.FiniteAlternatingCharacterR8
import Feit.VirtualCharacterDeflationR2

/-! Degreewise kernel triviality constructs a genuine quotient Euler virtual
character. Every supported irreducible of the alternating trace is trivial
on the kernel, including negative coefficients, by actual inflation. -/
noncomputable section
namespace Feit.FiniteAlternatingDescentR8
open FiniteAlternatingCharacterR8
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
  (π : G →* H) (hπ : Function.Surjective π)

omit [Finite H] in
theorem kernel_inflation (v : VirtualCharacter H) :
    VirtualCharacter.KernelActsTrivially π (VirtualCharacter.inflate π hπ v) := by
  intro chi hchi g hg
  have hn : v.mapDomain (VirtualCharacter.inflateIrr π hπ) chi≠0 :=
    Finsupp.mem_support_iff.mp hchi
  obtain ⟨eta,rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hn
  exact VirtualCharacter.inflateIrr_representation_eq_one π hπ eta g hg

variable (d : ℕ → ℕ) (R : ∀ i, Representation ℂ G (Fin (d i) → ℂ)) (last : ℕ)
  (hker : ∀ i, π.ker ≤ (R i).ker)

def quotientVirtual : VirtualCharacter H :=
  virtualCharacter d (fun i => RepresentationSurjectiveDescent.descend π hπ (R i) (hker i)) last

theorem inflate_quotientVirtual :
    VirtualCharacter.inflate π hπ (quotientVirtual π hπ d R last hker)=
      virtualCharacter d R last := by
  apply inflation
  intro i
  exact (RepresentationSurjectiveDescent.descend_comp π hπ (R i) (hker i)).symm

include hπ hker in
theorem supported_kernel :
    VirtualCharacter.KernelActsTrivially π (virtualCharacter d R last) := by
  rw [← inflate_quotientVirtual π hπ d R last hker]
  exact kernel_inflation π hπ _

theorem quotient_character (g : G) :
    VirtualCharacter.character (quotientVirtual π hπ d R last hker) (π g)=trace d R last g := by
  rw [← VirtualCharacter.character_inflate π hπ,
    inflate_quotientVirtual, character_values]

theorem quotient_integer (hint : ∀ g, ∃ z : ℤ, trace d R last g=(z:ℂ)) :
    ∀ h, ∃ z : ℤ, VirtualCharacter.character (quotientVirtual π hπ d R last hker) h=(z:ℂ) := by
  intro h
  obtain ⟨g,rfl⟩ := hπ h
  rw [quotient_character]
  exact hint g
end Feit.FiniteAlternatingDescentR8
