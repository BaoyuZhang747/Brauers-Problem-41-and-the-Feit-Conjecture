import Feit.CayleyPolynomialDenominatorsR2

/-! Inverse transport for the literal Cayley formula. These are ordinary
ring statements: no involution or globally involutive coefficient map is
introduced. Every inverse used below belongs to a proved actual unit. -/

noncomputable section
namespace Feit.CayleyInverseTransportR2
open AllCharacteristicCayleyR2

theorem map_inverse_of_isUnit {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (y : A) (hy : IsUnit y) :
    f (Ring.inverse y) = Ring.inverse (f y) := by
  have he : f (Ring.inverse y) * f y = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel y hy, map_one]
  simpa only [one_mul] using
    (Ring.eq_mul_inverse_iff_mul_eq _ 1 (f y) (hy.map f.toMonoidHom)).mpr he

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

theorem inverse_sub_one (u : A) (hu : IsUnit u) :
    Ring.inverse u - 1 = -((u - 1) * Ring.inverse u) := by
  rw [sub_mul, Ring.mul_inverse_cancel u hu, one_mul]
  abel

theorem inverse_unipotent (u : A) (hu : IsNilpotent (u - 1)) :
    IsNilpotent (Ring.inverse u - 1) := by
  have hunit := unipotent_isUnit u hu
  have hc : Commute (u - 1) u := (Commute.refl u).sub_left (Commute.one_left u)
  rw [inverse_sub_one u hunit]
  exact ((commute_inverse hc hunit).isNilpotent_mul_right hu).neg

/-- Inverting the actual unipotent element swaps the two scalar parameters
and negates the Cayley transform. -/
theorem cayley_inverse (δ ε : K) (hsum : δ + ε = 1)
    (u : A) (hu : IsNilpotent (u - 1)) :
    cayley δ ε (Ring.inverse u) = -cayley ε δ u := by
  have hunit := unipotent_isUnit u hu
  have hd := cayley_denominator_isUnit ε δ (by rw [add_comm]; exact hsum) u hu
  have hden : (ε • u + δ • (1 : A)) * Ring.inverse u =
      δ • Ring.inverse u + ε • (1 : A) := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, Ring.mul_inverse_cancel u hunit, one_mul,
      add_comm]
  unfold cayley
  rw [← hden, Ring.inverse_mul (Or.inl hd), Ring.inverse_inverse hunit,
    inverse_sub_one u hunit, neg_mul]
  simp only [mul_assoc, Ring.inverse_mul_cancel_left u _ hunit]

end Feit.CayleyInverseTransportR2
