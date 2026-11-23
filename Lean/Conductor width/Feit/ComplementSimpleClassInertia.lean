import Feit.ComplementQuotientLines
import Feit.SimpleClassInertia

/-! Source-shaped complement and semidirect-product instances of the
simple-class inertia criterion. Exact order on the complementary group is
proved from the actual quotient or projection, rather than supplied as an
additional hypothesis. Sylow subgroups are those of the complement. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

universe u
variable {K A : Type u} [Field K] [Group A] [Finite A]
    (N B H : Subgroup A) [N.Normal] [B.Normal]

theorem quotient_line_nontrivial_on_inertia_of_fixed_sylow
    (hcomp : B.IsComplement' H) {p : ℕ} [Fact p.Prime]
    (ν : A ⧸ B →* Kˣ) (hν : orderOf ν = p)
    (P : Sylow p H) (c : Class K N)
    (hfix : ∀ g : P, automorphism (MulAut.conjNormal ((g : H) : A)) c = c) :
    (ν.comp (QuotientGroup.mk' B)).comp
      (NormalRepresentationInertia.inertia N (representation K N c)).subtype ≠ 1 := by
  apply line_nontrivial_on_inertia_of_fixed_sylow N H.subtype
    (ν.comp (QuotientGroup.mk' B)) _ P c hfix
  exact (ComplementQuotientLines.quotient_line_restriction_order B H hcomp ν).trans hν

theorem ambient_line_nontrivial_on_inertia_of_fixed_sylow
    (hcomp : B.IsComplement' H) {p : ℕ} [Fact p.Prime]
    (ν : A →* Kˣ) (hB : B ≤ ν.ker) (hν : orderOf ν = p)
    (P : Sylow p H) (c : Class K N)
    (hfix : ∀ g : P, automorphism (MulAut.conjNormal ((g : H) : A)) c = c) :
    ν.comp (NormalRepresentationInertia.inertia N (representation K N c)).subtype ≠ 1 := by
  apply line_nontrivial_on_inertia_of_fixed_sylow N H.subtype ν _ P c hfix
  exact (ComplementQuotientLines.line_restriction_order B H hcomp ν hB).trans hν

section Semidirect
variable {M E : Type u} [Group M] [Group E] [Finite M] [Finite E]
    (φ : E →* MulAut M)

local instance semidirectFinite : Finite (M ⋊[φ] E) :=
  Finite.of_equiv (M × E) SemidirectProduct.equivProd.symm

theorem semidirect_line_nontrivial_on_inertia_of_fixed_sylow
    (N : Subgroup (M ⋊[φ] E)) [N.Normal] {p : ℕ} [Fact p.Prime]
    (ν : E →* Kˣ) (hν : orderOf ν = p)
    (P : Sylow p E) (c : Class K N)
    (hfix : ∀ g : P, automorphism
      (MulAut.conjNormal (SemidirectProduct.inr (g : E) : M ⋊[φ] E)) c = c) :
    (ν.comp (SemidirectProduct.rightHom : M ⋊[φ] E →* E)).comp
      (NormalRepresentationInertia.inertia N (representation K N c)).subtype ≠ 1 := by
  apply line_nontrivial_on_inertia_of_fixed_sylow N SemidirectProduct.inr
    (ν.comp SemidirectProduct.rightHom) _ P c hfix
  exact (ComplementQuotientLines.semidirect_line_restriction_order φ ν).trans hν

end Semidirect
end Feit.SimpleRepresentationClasses
