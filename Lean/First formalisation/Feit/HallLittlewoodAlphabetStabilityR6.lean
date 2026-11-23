import Feit.SpecializedHallLittlewoodBasisR3
import Feit.PartitionShapeEquivalenceR3

/-! Literal zero-variable specialization of the uniquely normalized integral
Hall--Littlewood polynomials. The one explicit published proposition below is
Macdonald, second edition, III.2 (2.5), printed208: adjoining one zero variable
does not change P_lambda when the partition fits in the smaller alphabet.
Normalization includes zero parts, as in III.1 (1.5) and III.2 (2.1).

No inhabitant is asserted. Iteration, coefficient specialization and later
coordinate consequences are deductions. No character, eta-functional,
staircase, or multiplicity conclusion belongs to this published input. -/

noncomputable section
open scoped BigOperators
namespace Feit.HallLittlewoodAlphabetStabilityR6
open MvPolynomial FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3

variable (R : Type*) [CommRing R]

/-- Keep the first m variables and send every surplus variable to zero. -/
def zeroTruncate (m n : ℕ) : MvPolynomial (Fin n) R →+* MvPolynomial (Fin m) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => if hi : i.val < m then MvPolynomial.X ⟨i.val, hi⟩ else 0)

@[simp] theorem zeroTruncate_C (m n : ℕ) (r : R) :
    zeroTruncate R m n (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [zeroTruncate]

@[simp] theorem zeroTruncate_X (m n : ℕ) (i : Fin n) :
    zeroTruncate R m n (MvPolynomial.X i) =
      if hi : i.val < m then MvPolynomial.X ⟨i.val, hi⟩ else 0 := by
  simp [zeroTruncate]

@[simp] theorem zeroTruncate_self (n : ℕ) (p : MvPolynomial (Fin n) R) :
    zeroTruncate R n n p = p := by
  have he : zeroTruncate R n n = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [i.isLt]
  exact RingHom.congr_fun he p

theorem zeroTruncate_comp (m n k : ℕ) (hmn : m ≤ n)
    (p : MvPolynomial (Fin k) R) :
    zeroTruncate R m n (zeroTruncate R n k p) = zeroTruncate R m k p := by
  have he : (zeroTruncate R m n).comp (zeroTruncate R n k) = zeroTruncate R m k := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      by_cases hi : i.val < n
      · simp only [RingHom.comp_apply, zeroTruncate_X, dif_pos hi]
      · have hm : ¬ i.val < m := fun h => hi (lt_of_lt_of_le h hmn)
        simp [hi, hm]
  exact RingHom.congr_fun he p

variable {S : Type*} [CommRing S]

theorem map_zeroTruncate (f : R →+* S) (m n : ℕ) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map f (zeroTruncate R m n p) =
      zeroTruncate S m n (MvPolynomial.map f p) := by
  have he : (MvPolynomial.map f).comp (zeroTruncate R m n) =
      (zeroTruncate S m n).comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      by_cases hi : i.val < m <;> simp [hi]
  exact RingHom.congr_fun he p

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)

/-- Exactly one zero-adjoining stability assertion for the already uniquely
defined integral P polynomial and literal same Young diagram. Macdonald
III.2(2.5), printed208. This type asserts no inhabitant. -/
def ZeroAdjoiningInput : Prop :=
  ∀ (n d : ℕ) (mu : BoundedPartitions n d),
    zeroTruncate HallLittlewoodFractionR3.Coeff n (n + 1)
      (HallLittlewoodIntegralBasisInputR3.polynomial h
        (ofBounded ⟨mu.val, mu.property.trans (Nat.le_succ n)⟩)) =
      HallLittlewoodIntegralBasisInputR3.polynomial h (ofBounded mu)

variable (hs : ZeroAdjoiningInput h)

include hs in
/-- Repeatedly deleting zero variables, with a literal common partition. -/
theorem polynomial_stable (m n d : ℕ) (hmn : m ≤ n)
    (mu : PartitionJordanStringsR3.PartitionOf d) (hm : mu.val.colLen 0 ≤ m) :
    zeroTruncate HallLittlewoodFractionR3.Coeff m n
      (HallLittlewoodIntegralBasisInputR3.polynomial h
        (ofBounded ⟨mu, hm.trans hmn⟩)) =
      HallLittlewoodIntegralBasisInputR3.polynomial h (ofBounded ⟨mu, hm⟩) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      rw [← zeroTruncate_comp HallLittlewoodFractionR3.Coeff m n (n + 1) hmn]
      rw [hs n d ⟨mu, hm.trans hmn⟩]
      exact ih

include hs in
/-- The same stability survives any coefficient specialization, including
the negative unitary parameter, by a polynomial map rather than a field map. -/
theorem specialized_polynomial_stable (f : HallLittlewoodFractionR3.Coeff →+* R)
    (m n d : ℕ) (hmn : m ≤ n)
    (mu : PartitionJordanStringsR3.PartitionOf d) (hm : mu.val.colLen 0 ≤ m) :
    zeroTruncate R m n
      (SpecializedHallLittlewoodBasisR3.polynomial h f
        (ofBounded ⟨mu, hm.trans hmn⟩)) =
      SpecializedHallLittlewoodBasisR3.polynomial h f (ofBounded ⟨mu, hm⟩) := by
  rw [SpecializedHallLittlewoodBasisR3.polynomial,
    ← map_zeroTruncate, polynomial_stable h hs m n d hmn mu hm]
  rfl

end Feit.HallLittlewoodAlphabetStabilityR6
