import Feit.FiniteTorusDualOrbitsR3

/-! The scalar orbit of an actual fixed-torus element is exactly its orbit
under the restricted Frobenius permutation. This identifies the fibers in
the weighted Fourier sum without assuming that character values are constant
on them. No finite-field classification or character comparison is used. -/

noncomputable section
namespace Feit.FixedTorusOrbitComparisonR3
open FiniteTorusCharacterFourierR3

variable {T : Type*} [Group T] (φ : MulAut T) (r : ℕ)

theorem torusAutomorphism_zpow_val (z : ℤ) (x : fixedTorus φ r) :
    (((torusAutomorphism φ r).toEquiv ^ z) x).val = (φ.toEquiv ^ z) x.val := by
  have hz : ∀ y : fixedTorus φ r,
      (((((torusAutomorphism φ r).toEquiv, φ.toEquiv)^z).1) y).val =
        ((((torusAutomorphism φ r).toEquiv, φ.toEquiv)^z).2) y.val := by
    apply zpow_induction_left (g := ((torusAutomorphism φ r).toEquiv, φ.toEquiv))
      (P := fun a : Equiv.Perm (fixedTorus φ r) × Equiv.Perm T =>
        ∀ y, (a.1 y).val = a.2 y.val)
    · intro y; rfl
    · intro a ha y
      exact congrArg φ (ha y)
    · intro a ha y
      exact congrArg φ.symm (ha y)
  simpa using hz x

theorem sameCycle_iff (x y : fixedTorus φ r) :
    Equiv.Perm.SameCycle (torusAutomorphism φ r).toEquiv x y ↔
      Equiv.Perm.SameCycle φ.toEquiv x.val y.val := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z, (torusAutomorphism_zpow_val φ r z x).symm.trans
      (congrArg Subtype.val hz)⟩
  · rintro ⟨z,hz⟩
    exact ⟨z, Subtype.ext ((torusAutomorphism_zpow_val φ r z x).trans hz)⟩

theorem scalarOrbit_eq_iff (n : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (x y : fixedTorus φ r) :
    scalarOrbit φ n r hr hrn x = scalarOrbit φ n r hr hrn y ↔
      Equiv.Perm.SameCycle (torusAutomorphism φ r).toEquiv x y := by
  rw [sameCycle_iff]
  constructor
  · intro h
    exact Quotient.exact (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (Quotient.sound h)

end Feit.FixedTorusOrbitComparisonR3
