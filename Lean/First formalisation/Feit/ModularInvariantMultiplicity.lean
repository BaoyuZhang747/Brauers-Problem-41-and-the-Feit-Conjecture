import Feit.ModularCliffordDegrees
import Feit.ModularInvariantCliffordExtension
import Feit.CliffordCoboundaryExtension

/-!
# Actual invariant modular constituents and odd multiplicity

Genuine conjugate equivalences construct the projective extension. Its
actual Hom action and twisted algebra degrees force odd multiplicity to
trivialize the factor. Dividing by the resulting cochain gives an actual
representation extending the original normal module.
-/

noncomputable section
namespace Feit.ModularInvariantMultiplicity

open CliffordHom.Extension ProjectiveObstruction
open scoped IsMulCommutative

variable {K G V W : Type*} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (N : Subgroup G) [N.Normal] (ρ : Representation K N V)
  [Representation.IsIrreducible ρ]
  (hinv : ∀ g : G, Nonempty (Representation.Equiv ρ
    (ρ.comp (conjugationAction N g).toMonoidHom)))
  (σ : Representation K G W) [Representation.IsIrreducible σ]
  (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0)

include hinv hAbove in
theorem restriction_copies :
    Nonempty ((Representation.asModule (σ.comp N.subtype)) ≃ₗ[MonoidAlgebra K N]
      (Fin (Module.finrank K (Multiplicity (ρ := ρ) σ)) → ρ.asModule)) :=
  ModularCliffordDegrees.restriction_copies_exact
    (ModularInvariantProjective.cliffordExtension N ρ hinv) σ hAbove

variable [Finite G] [IsMulCommutative (G ⧸ N)]

include hinv hAbove in
theorem multiplicity_is_two_power (hQ : IsPGroup 2 (G ⧸ N)) (hchar : ringChar K ≠ 2) :
    ∃ k : ℕ, Module.finrank K (Multiplicity (ρ := ρ) σ) = 2 ^ k :=
  ModularCliffordDegrees.multiplicity_is_two_power
    (ModularInvariantProjective.cliffordExtension N ρ hinv) σ hAbove hQ hchar

include hinv hAbove in
/-- Oddness of the genuine normal-restriction multiplicity forces an actual
extension, with no projective extension or coboundary supplied as input. -/
theorem exists_extension_of_odd_multiplicity
    (hQ : IsPGroup 2 (G ⧸ N)) (hchar : ringChar K ≠ 2)
    (hodd : Odd (Module.finrank K (Multiplicity (ρ := ρ) σ))) :
    ∃ τ : Representation K G V, τ.comp N.subtype = ρ := by
  let P := ModularInvariantProjective.cliffordExtension N ρ hinv
  exact P.exists_representation_of_coboundary
    (ModularCliffordDegrees.factor_coboundary_of_odd_multiplicity P σ hAbove hQ hchar hodd)

end Feit.ModularInvariantMultiplicity
