import Feit.ModularOddCoefficientExtension
import Feit.ComplementSimpleClassInertia
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! A complement-fixed actual simple class with odd normal composition
coefficient extends across an abelian two-group quotient. Invariance on the
whole ambient group is derived from the complement decomposition and the
literal inner intertwiners. This is the extension step of
`abelian_two_detector.tex` lines 76--115, with the actual reduced ambient
module as input, and no extension or projective-obstruction premise. -/

noncomputable section
namespace Feit.NormalRepresentationInertia

variable {K A V : Type*} [Field K] [Group A]
  [AddCommGroup V] [Module K V] (N : Subgroup A) [N.Normal]
  (ρ : Representation K N V)

def innerConjugationEquiv (n : N) :
    Representation.Equiv ρ (conjugate N ρ (n : A)) where
  toLinearEquiv := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom n)
  isIntertwining' m := by
    ext v
    change ρ n (ρ m v) = ρ (n * m * n⁻¹) (ρ n v)
    change (ρ n * ρ m) v = (ρ (n * m * n⁻¹) * ρ n) v
    rw [← map_mul, ← map_mul]
    simp [mul_assoc]

theorem normal_le_inertia : N ≤ inertia N ρ := by
  intro n hn
  exact ⟨innerConjugationEquiv N ρ ⟨n, hn⟩⟩

end Feit.NormalRepresentationInertia

namespace Feit.SimpleRepresentationClasses

open scoped IsMulCommutative

universe u
variable {K A M : Type u} [Field K] [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (hcomp : N.IsComplement' H)
  (c : Class K N)

theorem invariant_of_quotient_surjective_fixed {P : Type u} [Group P]
    (ι : P →* A)
    (hsurj : Function.Surjective ((QuotientGroup.mk' N).comp ι))
    (hfix : ∀ p : P, automorphism (MulAut.conjNormal (ι p)) c = c)
    (a : A) : Nonempty (Representation.Equiv (representation K N c)
      ((representation K N c).comp (conjugationAction N a).toMonoidHom)) := by
  obtain ⟨p, hp⟩ := hsurj (QuotientGroup.mk' N a)
  have hn : a * (ι p)⁻¹ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N (a * (ι p)⁻¹) = 1
    rw [map_mul, map_inv, ← hp]
    exact mul_inv_cancel _
  have hni := NormalRepresentationInertia.normal_le_inertia N
    (representation K N c) hn
  have hpi := (conjugation_fixed_iff_mem_inertia N c (ι p)).mp (hfix p)
  have ha := (NormalRepresentationInertia.inertia N
    (representation K N c)).mul_mem hni hpi
  simpa [NormalRepresentationInertia.conjugate, conjugationAction] using ha

include hcomp in
theorem invariant_of_complement_fixed
    (hfix : ∀ h : H, automorphism (MulAut.conjNormal (h : A)) c = c)
    (a : A) : Nonempty (Representation.Equiv (representation K N c)
      ((representation K N c).comp (conjugationAction N a).toMonoidHom)) := by
  obtain ⟨⟨n, h⟩, rfl⟩ := hcomp.surjective a
  have hn := NormalRepresentationInertia.normal_le_inertia N (representation K N c) n.property
  have hh := (conjugation_fixed_iff_mem_inertia N c (h : A)).mp (hfix h)
  exact (NormalRepresentationInertia.inertia N (representation K N c)).mul_mem hn hh

variable [IsAlgClosed K] [IsMulCommutative (A ⧸ N)]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]

include hcomp in
theorem exists_extension_of_complement_fixed_odd_coefficient
    (R : Representation K A M)
    (hfix : ∀ h : H, automorphism (MulAut.conjNormal (h : A)) c = c)
    (hQ : IsPGroup 2 (A ⧸ N)) (hchar : ringChar K ≠ 2)
    (hodd : Odd (ModularCoefficientHom.coefficient N (representation K N c) R)) :
    ∃ π : Representation K A (Carrier K N c),
      π.comp N.subtype = representation K N c :=
  ModularOddCoefficientExtension.exists_extension N (representation K N c) R
    (invariant_of_complement_fixed N H hcomp c hfix) hQ hchar hodd

end Feit.SimpleRepresentationClasses
