import Feit.SimpleClassAutomorphisms
import Feit.NormalRepresentationInertia
import Feit.CyclicLineSylowRestriction

/-! Conjugation-fixed actual simple classes give membership in the actual
representation inertia subgroup. Consequently a prime-order line stays
nontrivial on that inertia when its class is fixed by the relevant Sylow group. -/

noncomputable section
namespace Feit.SimpleRepresentationClasses

open Representation

universe u
variable {K A E : Type u} [Field K] [Group A] [Finite A] [Group E]

theorem automorphism_eq_self_iff {G : Type u} [Group G] [Finite G]
    (φ : MulAut G) (c : Class K G) :
    automorphism φ c = c ↔
      Nonempty (Equiv (pull φ (representation K G c)) (representation K G c)) := by
  constructor
  · intro h
    have e := automorphismEquiv φ c
    rw [h] at e
    exact ⟨e.symm⟩
  · rintro ⟨e⟩
    exact (class_eq_iff K G _ _).mpr ⟨(automorphismEquiv φ c).trans e⟩

variable (N : Subgroup A) [N.Normal]

theorem conjugate_inverse_eq_pull (c : Class K N) (g : A) :
    NormalRepresentationInertia.conjugate N (representation K N c) g⁻¹ =
      pull (MulAut.conjNormal g) (representation K N c) := by
  simp only [NormalRepresentationInertia.conjugate, pull, map_inv]
  rfl

theorem conjugation_fixed_iff_mem_inertia (c : Class K N) (g : A) :
    automorphism (MulAut.conjNormal g) c = c ↔
      g ∈ NormalRepresentationInertia.inertia N (representation K N c) := by
  rw [automorphism_eq_self_iff]
  constructor
  · rintro ⟨e⟩
    have hi : g⁻¹ ∈ NormalRepresentationInertia.inertia N (representation K N c) := by
      rw [NormalRepresentationInertia.mem_inertia, conjugate_inverse_eq_pull]
      exact ⟨e.symm⟩
    exact (Subgroup.inv_mem_iff _).mp hi
  · intro h
    have hi := (NormalRepresentationInertia.inertia N (representation K N c)).inv_mem h
    rw [NormalRepresentationInertia.mem_inertia, conjugate_inverse_eq_pull] at hi
    exact ⟨hi.some.symm⟩

/-- The actual inertia subgroup contains the image of every subgroup fixing
the actual simple class under conjugation. -/
theorem subgroup_le_inertia_of_fixed (ι : E →* A) (H : Subgroup E) (c : Class K N)
    (hfix : ∀ g : H, automorphism (MulAut.conjNormal (ι g)) c = c) :
    H ≤ (NormalRepresentationInertia.inertia N (representation K N c)).comap ι := by
  intro g hg
  exact (conjugation_fixed_iff_mem_inertia N c (ι g)).mp (hfix ⟨g, hg⟩)

/-- This uses the Sylow subgroup of the complementary group E; it does not
incorrectly require that group to be a Sylow subgroup of the whole ambient A. -/
theorem line_nontrivial_on_inertia_of_fixed_sylow [Finite E]
    {p : ℕ} [Fact p.Prime] (ι : E →* A) (ν : A →* Kˣ)
    (hν : orderOf (ν.comp ι) = p) (P : Sylow p E) (c : Class K N)
    (hfix : ∀ g : P, automorphism (MulAut.conjNormal (ι g)) c = c) :
    ν.comp (NormalRepresentationInertia.inertia N (representation K N c)).subtype ≠ 1 := by
  intro h
  have hn := CyclicLineSylowRestriction.restriction_ne_one (ν.comp ι) hν P
    ((NormalRepresentationInertia.inertia N (representation K N c)).comap ι)
    (subgroup_le_inertia_of_fixed N ι P c hfix)
  apply hn
  apply MonoidHom.ext
  intro g
  exact DFunLike.congr_fun h ⟨ι g, g.property⟩

end Feit.SimpleRepresentationClasses
