import Feit.CyclotomicStandardRoots

/-! Choose the original E6 Lang value inside the same cyclic subgroup.
All four Frobenius roots in the manuscript satisfy omega^6=1. The same
primitive cyclic line supplies the split value and a twisted square value. -/

noncomputable section
namespace Feit.E6PrescribedFrobeniusValueR38

theorem exists_split_and_twisted_values {A : Type*} [Group A]
    (a0 : A) (lambda : A →* ℂˣ) (l : ℕ) (hl : 0 < l) (h12 : 12 ∣ l)
    (hprimitive : IsPrimitiveRoot (lambda a0 : ℂ) l)
    (omega : ℂ) (homega : omega ^ 6 = 1) :
    ∃ cSplit cTwisted : A,
      (lambda cSplit : ℂ) = omega ∧ (lambda cTwisted : ℂ) ^ 2 = omega := by
  obtain ⟨d, hd⟩ := h12
  have hprod : l = (2 * d) * 6 :=
    hd.trans (show 12 * d = (2 * d) * 6 from (Nat.mul_right_comm 2 d 6).symm)
  have hSix : IsPrimitiveRoot ((lambda a0 : ℂ) ^ (2 * d)) 6 :=
    hprimitive.pow hl hprod
  obtain ⟨j, _, hj⟩ := hSix.eq_pow_of_pow_eq_one homega
  refine ⟨a0 ^ ((2 * d) * j), a0 ^ (d * j), ?_, ?_⟩
  · calc
      (lambda (a0 ^ ((2 * d) * j)) : ℂ) =
          (lambda a0 : ℂ) ^ ((2 * d) * j) := by
            rw [map_pow, Units.val_pow_eq_pow_val]
      _ = ((lambda a0 : ℂ) ^ (2 * d)) ^ j := pow_mul _ _ _
      _ = omega := hj
  · calc
      (lambda (a0 ^ (d * j)) : ℂ) ^ 2 =
          ((lambda a0 : ℂ) ^ (d * j)) ^ 2 := by
            rw [map_pow, Units.val_pow_eq_pow_val]
      _ = (lambda a0 : ℂ) ^ ((d * j) * 2) := (pow_mul _ _ _).symm
      _ = (lambda a0 : ℂ) ^ ((2 * d) * j) := by
        rw [Nat.mul_right_comm d j 2, Nat.mul_comm d 2]
      _ = ((lambda a0 : ℂ) ^ (2 * d)) ^ j := pow_mul _ _ _
      _ = omega := hj

end Feit.E6PrescribedFrobeniusValueR38
