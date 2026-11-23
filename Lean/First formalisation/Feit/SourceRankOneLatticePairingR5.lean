import Feit.SourceScalarTorusPairingR4

/-! The rank-one specialization of Geck--Malle 2.4.5, with the literal
source psi. If m = Q^d - 1 and h divides m, the lattice relation is
h * lambda_w = (F-1) * lambda, so lambda_w has exponent (m/h)*b.
The signed denominator m is retained, including odd unitary degrees.
This proves the finite rank-one comparison, not ambient type-A duality. -/

noncomputable section
namespace Feit.SourceRankOneLatticePairingR5
open FiniteTorusCharacterFourierR3 SourceScalarTorusConventionR4

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : PrimeToRootConventionR4.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q) (hQ : (Q : L) = 0)

def latticeCharacter (d : ℕ) (hd : 0 < d) (h : ℕ) (b : ℤ) :
    fixedTorus φ d →* ℂˣ where
  toFun x := character L p ψ φ Q hφ hQ d hd (x ^ (((Q ^ d - 1) / h) * b))
  map_one' := by simp
  map_mul' x y := by simp only [mul_zpow, map_mul]

theorem lattice_relation (d h : ℕ) (b : ℤ) (hdiv : (h : ℤ) ∣ Q ^ d - 1) :
    (h : ℤ) * (((Q ^ d - 1) / h) * b) = (Q ^ d - 1) * b := by
  rw [← mul_assoc, Int.mul_ediv_cancel' hdiv]

include hQ in
theorem lattice_denominator_coprime (d : ℕ) (hd : 0 < d) (h : ℕ)
    (hdiv : (h : ℤ) ∣ Q ^ d - 1) : h.Coprime p := by
  apply (order_coprime L p Q hQ d hd).of_dvd_left
  simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr hdiv)

theorem latticeCharacter_generator (d : ℕ) (hd : 0 < d) (h : ℕ) (hh : 0 < h)
    (hdiv : (h : ℤ) ∣ Q ^ d - 1) (b : ℤ) :
    latticeCharacter L p ψ φ Q hφ hQ d hd h b (generator L p ψ φ Q hφ hQ d hd) =
      SignedComplexRootsR4.root (h : ℤ) ^ b := by
  change character L p ψ φ Q hφ hQ d hd (_ ^ _) = _
  rw [map_zpow, character_generator, zpow_mul,
    SignedComplexRootsR4.root_zpow_quotient _ _
      (denominator_ne_zero L Q hQ d hd) (by exact_mod_cast hh.ne') hdiv]

theorem source_parameter_eq_generator_power (d : ℕ) (hd : 0 < d)
    (h : ℕ) (hh : 0 < h) (hdiv : (h : ℤ) ∣ Q ^ d - 1) (b : ℤ)
    (s : fixedTorus φ d)
    (hs : character L p ψ φ Q hφ hQ d hd s = SignedComplexRootsR4.root (h : ℤ) ^ b) :
    s = generator L p ψ φ Q hφ hQ d hd ^ (((Q ^ d - 1) / h) * b) := by
  apply character_injective L p ψ φ Q hφ hQ d hd
  rw [hs]
  exact (latticeCharacter_generator L p ψ φ Q hφ hQ d hd h hh hdiv b).symm

theorem pairing_eq_latticeCharacter (d : ℕ) (hd : 0 < d)
    (h : ℕ) (hh : 0 < h) (hdiv : (h : ℤ) ∣ Q ^ d - 1) (b : ℤ)
    (s : fixedTorus φ d)
    (hs : character L p ψ φ Q hφ hQ d hd s = SignedComplexRootsR4.root (h : ℤ) ^ b) :
    SourceScalarTorusPairingR4.pairing L p ψ φ Q hφ hQ d hd s =
      latticeCharacter L p ψ φ Q hφ hQ d hd h b := by
  apply (MonoidHom.eq_iff_eq_on_generator
    (generator_generates L p ψ φ Q hφ hQ d hd) _ _).mpr
  rw [SourceScalarTorusPairingR4.pairing_generator, hs,
    latticeCharacter_generator L p ψ φ Q hφ hQ d hd h hh hdiv b]

theorem pairing_eq_source_power (d : ℕ) (hd : 0 < d)
    (h : ℕ) (hh : 0 < h) (hdiv : (h : ℤ) ∣ Q ^ d - 1) (b : ℤ)
    (s : fixedTorus φ d)
    (hs : character L p ψ φ Q hφ hQ d hd s = SignedComplexRootsR4.root (h : ℤ) ^ b)
    (x : fixedTorus φ d) :
    SourceScalarTorusPairingR4.pairing L p ψ φ Q hφ hQ d hd s x =
      character L p ψ φ Q hφ hQ d hd (x ^ (((Q ^ d - 1) / h) * b)) := by
  rw [pairing_eq_latticeCharacter L p ψ φ Q hφ hQ d hd h hh hdiv b s hs]
  rfl

theorem pairing_eq_source_power_of_exponential (d : ℕ) (hd : 0 < d)
    (h : ℕ) (hh : 0 < h) (hdiv : (h : ℤ) ∣ Q ^ d - 1) (b : ℤ)
    (s : fixedTorus φ d)
    (hs : (character L p ψ φ Q hφ hQ d hd s : ℂ) =
      Complex.exp ((b : ℂ) * (2 * Real.pi * Complex.I / h)))
    (x : fixedTorus φ d) :
    SourceScalarTorusPairingR4.pairing L p ψ φ Q hφ hQ d hd s x =
      character L p ψ φ Q hφ hQ d hd (x ^ (((Q ^ d - 1) / h) * b)) := by
  apply pairing_eq_source_power L p ψ φ Q hφ hQ d hd h hh hdiv b s
  apply Units.ext
  simpa only [SignedComplexRootsR4.root, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    Int.cast_natCast, ← Complex.exp_int_mul] using hs

end Feit.SourceRankOneLatticePairingR5
