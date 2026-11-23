import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The canonical subfield of a field fixed by an iterated Frobenius.
Its inclusion is the literal subtype map. For a positive iteration it is
finite; its cardinality is p^f when the original field is algebraically closed.
No embedding of a separately chosen finite field is an input. -/
noncomputable section
open scoped Classical Polynomial
namespace Feit.FrobeniusFixedSubfieldR22
open Polynomial

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

def fixedSubfield (f : ℕ) : Subfield L :=
  (iterateFrobeniusEquiv L p f).toRingHom.eqLocusField (RingHom.id L)

theorem mem_fixedSubfield (f : ℕ) (x : L) :
    x ∈ fixedSubfield L p f ↔ x ^ (p ^ f) = x := Iff.rfl

theorem fixedSubfield_eq_rootSet (f : ℕ) (hf : f ≠ 0) :
    (fixedSubfield L p f : Set L) = (X ^ p ^ f - X : L[X]).rootSet L := by
  have hpoly : (X ^ p ^ f - X : L[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero L hf (Fact.out : p.Prime).one_lt
  ext x
  change x ∈ fixedSubfield L p f ↔ x ∈ (X ^ p ^ f - X : L[X]).rootSet L
  rw [mem_fixedSubfield, Polynomial.mem_rootSet_of_ne hpoly]
  simp only [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]

theorem finite_fixedSubfield (f : ℕ) (hf : f ≠ 0) :
    Finite (fixedSubfield L p f) := by
  let e := Equiv.setCongr (fixedSubfield_eq_rootSet L p f hf)
  exact Finite.of_injective e e.injective

theorem card_fixedSubfield [IsAlgClosed L] (f : ℕ) (hf : f ≠ 0) :
    Nat.card (fixedSubfield L p f) = p ^ f := by
  have hsep : (X ^ p ^ f - X : L[X]).Separable :=
    galois_poly_separable p (p ^ f) (dvd_pow (dvd_refl p) hf)
  have hsplit : ((X ^ p ^ f - X : L[X]).map (algebraMap L L)).Splits :=
    IsAlgClosed.splits_domain _
  calc
    Nat.card (fixedSubfield L p f) =
        Nat.card ((X ^ p ^ f - X : L[X]).rootSet L) :=
      Nat.card_congr (Equiv.setCongr (fixedSubfield_eq_rootSet L p f hf))
    _ = p ^ f := by
      rw [Nat.card_eq_fintype_card]
      exact (Polynomial.card_rootSet_eq_natDegree hsep hsplit).trans
        (FiniteField.X_pow_card_pow_sub_X_natDegree_eq L hf (Fact.out : p.Prime).one_lt)

end Feit.FrobeniusFixedSubfieldR22
