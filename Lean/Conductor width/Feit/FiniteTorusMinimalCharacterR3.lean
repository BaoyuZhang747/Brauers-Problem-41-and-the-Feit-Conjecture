import Feit.FiniteTorusDualLabelsR3
import Feit.FiniteTorusDivisorOrbitsR3

/-! A genuine bounded dual orbit has an actual character at its minimal
Frobenius degree. It is constructed by the proved scalar norm descent.
Its degree is exact, and its orbit is independent of the representative
chosen at the common level. No norm-compatible representative is supplied. -/

noncomputable section
namespace Feit.FiniteTorusMinimalCharacterR3
open Function FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open FiniteTorusDualLabelsR3 FiniteTorusDivisorOrbitsR3
open ScalarTorusNormDivisorsR3 BoundedPermutationOrbitsR3

section Representative
variable {T : Type*} [CommGroup T] (φ : MulAut T) (m n : ℕ)

def representative (o : BoundedDualOrbits φ m ℂ n) : Characters φ m ℂ := o.val.out

theorem representative_orbit (o : BoundedDualOrbits φ m ℂ n) :
    Quotient.mk _ (representative φ m n o) = o.val := Quotient.out_eq o.val

theorem representative_degree (o : BoundedDualOrbits φ m ℂ n) :
    minimalPeriod (characterFrobenius φ m ℂ) (representative φ m n o) =
      FiniteTorusDualLabelsR3.degree φ m ℂ n o := by
  change orbitDegree (characterFrobenius φ m ℂ).toEquiv
      (Quotient.mk _ (representative φ m n o)) = _
  rw [representative_orbit]
  rfl

theorem representative_fixed (o : BoundedDualOrbits φ m ℂ n) :
    (representative φ m n o).comp
      (torusAutomorphism φ m ^ FiniteTorusDualLabelsR3.degree φ m ℂ n o).toMonoidHom =
      representative φ m n o := by
  apply character_fixed_of_periodic φ m (FiniteTorusDualLabelsR3.degree φ m ℂ n o) ℂ
  rw [← representative_degree]
  exact isPeriodicPt_minimalPeriod _ _

end Representative

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ)

include hφ hQ hm in
private theorem exists_minimal (o : BoundedDualOrbits φ m ℂ n) :
    ∃! ξ : Characters φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o) ℂ,
      inflateTo φ m _ (degree_dvd_level φ m ℂ n o) ξ = representative φ m n o := by
  have hd := (degree_bounds φ m ℂ n o).1
  exact existsUnique_inflateTo_of_fixed_of_power L φ Q hφ m _ hm hd
    (degree_dvd_level φ m ℂ n o) (hQ _ hd).1 (hQ _ hd).2
    (representative φ m n o) (representative_fixed φ m n o)

/-- The actual minimal-level character, chosen from a proved unique descent. -/
def minimalCharacter (o : BoundedDualOrbits φ m ℂ n) :
    Characters φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o) ℂ :=
  (exists_minimal L φ Q hφ hQ m hm n o).exists.choose

theorem minimalCharacter_inflate (o : BoundedDualOrbits φ m ℂ n) :
    inflateTo φ m _ (degree_dvd_level φ m ℂ n o)
      (minimalCharacter L φ Q hφ hQ m hm n o) = representative φ m n o :=
  (exists_minimal L φ Q hφ hQ m hm n o).exists.choose_spec

theorem minimalCharacter_degree (o : BoundedDualOrbits φ m ℂ n) :
    minimalPeriod (characterFrobenius φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o) ℂ)
      (minimalCharacter L φ Q hφ hQ m hm n o) =
      FiniteTorusDualLabelsR3.degree φ m ℂ n o := by
  have hd := (degree_bounds φ m ℂ n o).1
  rw [inflateTo_minimalPeriod φ m _ (degree_dvd_level φ m ℂ n o) ℂ
    (normTo_surjective_of_power L φ Q hφ m _ hm hd
      (degree_dvd_level φ m ℂ n o) (hQ _ hd).2), minimalCharacter_inflate]
  exact representative_degree φ m n o

/-- Any other actual representative and its descent give the same minimal
dual orbit. This is the representative-independence needed by Fourier terms. -/
theorem minimalCharacter_sameCycle (o : BoundedDualOrbits φ m ℂ n)
    (ξ : Characters φ m ℂ) (hξ : Quotient.mk _ ξ = o.val)
    (η : Characters φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o) ℂ)
    (hη : inflateTo φ m _ (degree_dvd_level φ m ℂ n o) η = ξ) :
    Equiv.Perm.SameCycle
      (characterFrobenius φ (FiniteTorusDualLabelsR3.degree φ m ℂ n o) ℂ).toEquiv
      (minimalCharacter L φ Q hφ hQ m hm n o) η := by
  have hd := (degree_bounds φ m ℂ n o).1
  apply (inflateTo_sameCycle_iff φ m _ (degree_dvd_level φ m ℂ n o) ℂ
    (normTo_surjective_of_power L φ Q hφ m _ hm hd
      (degree_dvd_level φ m ℂ n o) (hQ _ hd).2) _ _).mp
  rw [minimalCharacter_inflate, hη]
  exact Quotient.exact ((representative_orbit φ m n o).trans hξ.symm)

end Feit.FiniteTorusMinimalCharacterR3
