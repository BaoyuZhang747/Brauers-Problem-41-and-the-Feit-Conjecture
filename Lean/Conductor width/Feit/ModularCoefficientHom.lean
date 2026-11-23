import Feit.SemisimpleMultiplicity
import Feit.ModularInvariantMultiplicity

/-!
# Genuine normal composition coefficients and Clifford Hom dimensions

For an invariant simple normal module and an actual simple ambient module,
the normal Jordan–Hölder coefficient equals the dimension of the actual Hom
space. Occurrence gives the derived copies; absence gives zero using actual
normal semisimplicity and a complement injection. No character or reduction
compatibility is an input.
-/

noncomputable section
namespace Feit.ModularCoefficientHom

open CompositionMultiplicity CliffordHom.Extension
open scoped IsMulCommutative

universe u
variable {K G V W : Type u} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (N : Subgroup G) [N.Normal] (ρ : Representation K N V)
  [Representation.IsIrreducible ρ]
  (hinv : ∀ g : G, Nonempty (Representation.Equiv ρ
    (ρ.comp (conjugationAction N g).toMonoidHom)))
  (σ : Representation K G W)

instance normalNoetherian : IsNoetherian (MonoidAlgebra K N)
    (Representation.asModule (σ.comp N.subtype)) :=
  isNoetherian_of_tower K inferInstance

instance normalArtinian : IsArtinian (MonoidAlgebra K N)
    (Representation.asModule (σ.comp N.subtype)) :=
  isArtinian_of_tower K inferInstance

def coefficient : ℕ := multiplicity (R := MonoidAlgebra K N) ρ.asModule
  (Representation.asModule (σ.comp N.subtype))

variable [Representation.IsIrreducible σ]

include hinv in
theorem coefficient_eq_hom_finrank :
    coefficient N ρ σ = Module.finrank K (Multiplicity (ρ := ρ) σ) := by
  classical
  by_cases hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0
  · obtain ⟨e⟩ := ModularInvariantMultiplicity.restriction_copies N ρ hinv σ hAbove
    exact (multiplicity_equiv ρ.asModule e).trans (multiplicity_copies ρ.asModule _)
  · have hz : coefficient N ρ σ = 0 := by
      by_contra hn
      let : IsSemisimpleModule (MonoidAlgebra K N)
          (Representation.asModule (σ.comp N.subtype)) :=
        ModularCliffordRestriction.restriction_semisimple N σ
      obtain ⟨f, hf⟩ := nonzeroHom_of_positive_multiplicity ρ.asModule (Nat.pos_of_ne_zero hn)
      apply hAbove
      let e := Representation.IntertwiningMap.equivLinearMapAsModule ρ (σ.comp N.subtype)
      refine ⟨e.symm f, fun h => hf ?_⟩
      simpa using congrArg e h
    rw [hz]
    have hf : ∀ f : Multiplicity (ρ := ρ) σ, f = 0 := by
      intro f
      by_contra h
      exact hAbove ⟨f, h⟩
    let : Subsingleton (Multiplicity (ρ := ρ) σ) := ⟨fun f g => (hf f).trans (hf g).symm⟩
    exact (Module.finrank_zero_of_subsingleton (R := K) (M := Multiplicity (ρ := ρ) σ)).symm

include hinv in
theorem exists_extension_of_odd_coefficient
    [Finite G] [IsMulCommutative (G ⧸ N)]
    (hQ : IsPGroup 2 (G ⧸ N)) (hchar : ringChar K ≠ 2)
    (hodd : Odd (coefficient N ρ σ)) :
    ∃ τ : Representation K G V, τ.comp N.subtype = ρ := by
  have hd : Odd (Module.finrank K (Multiplicity (ρ := ρ) σ)) :=
    coefficient_eq_hom_finrank N ρ hinv σ ▸ hodd
  have hpos : 0 < Module.finrank K (Multiplicity (ρ := ρ) σ) := hd.pos
  have : Nontrivial (Multiplicity (ρ := ρ) σ) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := exists_ne (0 : Multiplicity (ρ := ρ) σ)
  exact ModularInvariantMultiplicity.exists_extension_of_odd_multiplicity
    N ρ hinv σ ⟨f, hf⟩ hQ hchar hd

end Feit.ModularCoefficientHom
