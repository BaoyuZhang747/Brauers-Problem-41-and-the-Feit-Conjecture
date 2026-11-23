import Feit.TypeA4PairOrderFivePointR20
import Mathlib.Algebra.CharP.Lemmas

/-! The actual field Frobenius acts on points of the SAME glued-lattice torus.
Its unit map raises every value to the p-th power, so on the constructed point
it is multiplication by p. No finite E8 torus attachment or fixed twist is
assumed or concluded. -/
noncomputable section
namespace Feit.TypeA4PairPointFrobeniusR20
open TypeA4PairGlueLatticeR20 TypeA4PairOrderFivePointR20

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem units_frobenius (u : Kˣ) :
    Units.map (frobenius K p).toMonoidHom u = u ^ p := by
  apply Units.ext
  rfl

/-- Postcomposition with the units map of the actual field Frobenius. -/
def frobeniusPoint (t : glued →+ Additive Kˣ) : glued →+ Additive Kˣ :=
  (Units.map (frobenius K p).toMonoidHom).toAdditive.comp t

theorem frobeniusPoint_field_value (t : glued →+ Additive Kˣ) (x : glued) :
    ((frobeniusPoint K p t x).toMul : K) =
      frobenius K p ((t x).toMul : K) := rfl

theorem frobeniusPoint_unit_value (t : glued →+ Additive Kˣ) (x : glued) :
    (frobeniusPoint K p t x).toMul = (t x).toMul ^ p :=
  units_frobenius K p (t x).toMul

theorem frobeniusPoint_apply (t : glued →+ Additive Kˣ) (x : glued) :
    frobeniusPoint K p t x = p • t x := by
  apply Additive.toMul.injective
  exact frobeniusPoint_unit_value K p t x

theorem frobeniusPoint_eq_nsmul (t : glued →+ Additive Kˣ) :
    frobeniusPoint K p t = p • t := by
  apply AddMonoidHom.ext
  intro x
  exact frobeniusPoint_apply K p t x

variable {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ 5)

theorem point_frobenius :
    frobeniusPoint K p (point hζ) = p • point hζ :=
  frobeniusPoint_eq_nsmul K p (point hζ)

end Feit.TypeA4PairPointFrobeniusR20
