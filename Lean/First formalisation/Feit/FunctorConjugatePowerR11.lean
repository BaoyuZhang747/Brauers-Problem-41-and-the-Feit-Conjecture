import Mathlib.CategoryTheory.Conj

/-! Positive-power certificates remain on the same functorial model under
further powers. No Frobenius, geometry, or Lang assertion is introduced. -/
namespace Feit.FunctorConjugatePowerR11
open CategoryTheory
universe u v u' v'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable (B : C ⥤ D) {X : C} {Y : D} (e : B.obj X ≅ Y)

theorem power_certificate (sigma : End Y) (f : End X) (m d r : ℕ)
    (h : sigma ^ m = e.inv ≫ B.map (f ^ d) ≫ e.hom) :
    (sigma ^ r) ^ m = e.inv ≫ B.map (f ^ (d * r)) ≫ e.hom := by
  let c : End X →* End Y := e.conj.toMonoidHom.comp (Functor.mapEnd X B)
  have hc : sigma ^ m = c (f ^ d) := h
  calc
    (sigma ^ r) ^ m = (sigma ^ m) ^ r := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm r m]
    _ = (c (f ^ d)) ^ r := congrArg (fun t : End Y => t ^ r) hc
    _ = c ((f ^ d) ^ r) := (map_pow c (f ^ d) r).symm
    _ = e.inv ≫ B.map (f ^ (d * r)) ≫ e.hom := by
      rw [← pow_mul]
      rfl

end Feit.FunctorConjugatePowerR11
