import Feit.TwistedAlgebraAction

/-!
# The cocycle forced by actual projective units

Associativity in a nontrivial algebra forces the factor identity. This
applies to actual linear-map units on a nonzero multiplicity space, without
choosing coordinates. Inverting a factor preserves its coboundary status.
-/

namespace Feit.ProjectiveOperatorCocycle

open ProjectiveCochains ProjectiveObstruction

variable {Q K B : Type*} [Monoid Q] [Field K] [Ring B] [Algebra K B] [Nontrivial B]

theorem isTwoCocycle_of_units (f : Q → Q → Kˣ) (T : Q → Bˣ)
    (hT : ∀ x y, (T x : B) * (T y : B) = (f x y : K) • (T (x * y) : B)) :
    IsTwoCocycle f := by
  intro x y z
  have hm :
      ((f x y : K) * (f (x * y) z : K)) • (T ((x * y) * z) : B) =
      ((f y z : K) * (f x (y * z) : K)) • (T ((x * y) * z) : B) := by
    calc
      _ = ((T x : B) * (T y : B)) * (T z : B) := by
        rw [hT, Algebra.smul_mul_assoc, hT, smul_smul]
      _ = (T x : B) * ((T y : B) * (T z : B)) := mul_assoc _ _ _
      _ = _ := by
        rw [hT, Algebra.mul_smul_comm, hT, smul_smul, mul_assoc x y z]
  apply Units.ext
  exact smul_left_injective K (Units.ne_zero (T ((x * y) * z))) hm

omit [Ring B] [Algebra K B] [Nontrivial B] in
theorem isCoboundary_inv_iff (f : Q → Q → Kˣ) :
    IsCoboundary (fun x y => (f x y)⁻¹) ↔ IsCoboundary f := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun x => (b x)⁻¹, ?_⟩
    funext x y
    have h := congrArg Inv.inv (congrFun (congrFun hb x) y)
    simpa [coboundary, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  · rintro ⟨b, rfl⟩
    refine ⟨fun x => (b x)⁻¹, ?_⟩
    funext x y
    simp [coboundary, div_eq_mul_inv, mul_comm]

end Feit.ProjectiveOperatorCocycle
