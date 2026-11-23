import Feit.IntegralReduction
import Feit.ModularOddCoefficientExtension

/-!
# Odd coefficients in actual integral reduction

This endpoint uses the actual tensor reduction of an integral representation.
Restriction commutes with reduction by `IntegralReduction.baseChange_comp`.
The coefficient is the actual normal-module Jordan–Hölder coefficient.

Existence of a spanning stable lattice and independence of its reduction are
separate classical statements. No such theorem, Brauer trace formula, or
identification with an ordinary-character decomposition number is assumed here.
-/

noncomputable section
namespace Feit.IntegralOddCoefficientExtension

open scoped TensorProduct IsMulCommutative

universe u
variable {O k G L V : Type u} [CommRing O] [Field k] [IsAlgClosed k]
  [Algebra O k] [Group G] [Finite G]
  [AddCommGroup L] [Module O L] [FiniteDimensional k (k ⊗[O] L)]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
  (Φ : Representation k N V) [Representation.IsIrreducible Φ]
  (Λ : Representation O G L)

/-- The coefficient in the literal restriction of the actual tensor reduction. -/
def reductionCoefficient : ℕ :=
  ModularCoefficientHom.coefficient N Φ (IntegralReduction.baseChange (k := k) Λ)

/-- Oddness of the actual reduced normal coefficient forces a genuine
extension of the prescribed simple residue-field representation. -/
theorem exists_extension
    (hinv : ∀ g : G, Nonempty (Representation.Equiv Φ
      (Φ.comp (conjugationAction N g).toMonoidHom)))
    (hQ : IsPGroup 2 (G ⧸ N)) (hchar : ringChar k ≠ 2)
    (hodd : Odd (reductionCoefficient N Φ Λ)) :
    ∃ π : Representation k G V, π.comp N.subtype = Φ :=
  ModularOddCoefficientExtension.exists_extension N Φ
    (IntegralReduction.baseChange (k := k) Λ) hinv hQ hchar hodd

end Feit.IntegralOddCoefficientExtension
