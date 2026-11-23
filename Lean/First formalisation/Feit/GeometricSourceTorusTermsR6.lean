import Feit.FiniteDualSchurPolynomialsR3

/-! Concrete finite normal-form data for the torus terms in the labelled
Deligne--Lusztig average. A multipartition specifies positive cycle lengths,
the actual product of fixed-torus groups, and the product of the existing
minimal-character norm inflations. Its Fourier expression is a product of
the existing required-level powers, with proved total weight and symmetry.

This is finite algebra only. In particular this module does not assert that
a finite subgroup embedding is an algebraic maximal torus, construct
cohomology, or identify this expression with a Deligne--Lusztig character.
That semantic association requires the separately reviewed published
normal-form comparison, including the same scalar/dual pairing and the
transport to the actual matrix group. The torus type is TV (2007), Section
2.3; its Fourier expression is TV (4.4) and Theorem 4.2. No new input is
introduced or consumed here. -/

noncomputable section
open scoped BigOperators
namespace Feit.GeometricSourceTorusTermsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusMinimalCharacterR3 FiniteTorusNormR3
open FiniteDualOrbitPowersR3 PartitionJordanStringsR3
open MvPolynomial

section Cycles
variable {T : Type*} [CommGroup T] (φ : MulAut T) (m n : ℕ)
  [Finite (fixedTorus φ m)]

/-- A cycle at a genuine dual orbit is one positive row of its cycle-type
partition. These are torus cycle types, not irreducible-character labels. -/
abbrev Cycle (mu : Labels φ m ℂ n) :=
  (o : BoundedDualOrbits φ m ℂ n) × Row (mu.val o)

def cycleLength (mu : Labels φ m ℂ n) (c : Cycle φ m n mu) : ℕ :=
  lengths (mu.val c.1) c.2

def cycleDegree (mu : Labels φ m ℂ n) (c : Cycle φ m n mu) : ℕ :=
  FiniteTorusDualLabelsR3.degree φ m ℂ n c.1 * cycleLength φ m n mu c

theorem cycleLength_pos (mu : Labels φ m ℂ n) (c : Cycle φ m n mu) :
    0 < cycleLength φ m n mu c := lengths_positive _ _

theorem cycleDegree_pos (mu : Labels φ m ℂ n) (c : Cycle φ m n mu) :
    0 < cycleDegree φ m n mu c :=
  Nat.mul_pos (degree_bounds φ m ℂ n c.1).1 (cycleLength_pos φ m n mu c)

theorem sum_cycleDegree (mu : Labels φ m ℂ n) :
    (∑ c : Cycle φ m n mu, cycleDegree φ m n mu c) = n := by
  classical
  simp only [Cycle, Fintype.sum_sigma, cycleDegree, cycleLength,
    ← Finset.mul_sum, sum_lengths]
  exact mu.property

theorem cycleDegree_le (mu : Labels φ m ℂ n) (c : Cycle φ m n mu) :
    cycleDegree φ m n mu c ≤ n := by
  classical
  exact (Finset.single_le_sum (fun a _ => Nat.zero_le (cycleDegree φ m n mu a))
    (Finset.mem_univ c)).trans_eq (sum_cycleDegree φ m n mu)

/-- Rational points of the fixed finite normal form: one actual fixed-torus
factor in degree `degree(o) * cycleLength` for every cycle. -/
abbrev Torus (mu : Labels φ m ℂ n) :=
  (c : Cycle φ m n mu) → fixedTorus φ (cycleDegree φ m n mu c)

/-- The cycle-type profiles permitted by a given irreducible label have
the same local multiplicities, not just the same total rank. -/
abbrev Profile (lam : Labels φ m ℂ n) :=
  (o : BoundedDualOrbits φ m ℂ n) → PartitionOf (lam.val o).card

def profileLabel (lam : Labels φ m ℂ n) (gamma : Profile φ m n lam) :
    Labels φ m ℂ n :=
  ⟨fun o => (gamma o).val, by simpa only [(gamma _).property] using lam.property⟩

@[simp] theorem profileLabel_apply (lam : Labels φ m ℂ n)
    (gamma : Profile φ m n lam) (o : BoundedDualOrbits φ m ℂ n) :
    (profileLabel φ m n lam gamma).val o = (gamma o).val := rfl

theorem profileLabel_card (lam : Labels φ m ℂ n)
    (gamma : Profile φ m n lam) (o : BoundedDualOrbits φ m ℂ n) :
    ((profileLabel φ m n lam gamma).val o).card = (lam.val o).card :=
  (gamma o).property

end Cycles

section Characters
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ) [Finite (fixedTorus φ m)]

/-- The actual character on one actual cycle factor, inflated by the
constructed finite norm from the genuine minimal dual-orbit degree. -/
def factorCharacter (mu : Labels φ m ℂ n) (c : Cycle φ m n mu) :
    fixedTorus φ (cycleDegree φ m n mu c) →* ℂˣ :=
  inflate φ (FiniteTorusDualLabelsR3.degree φ m ℂ n c.1)
    (cycleLength φ m n mu c) (minimalCharacter L φ Q hφ hQ m hm n c.1)

def torusCharacter (mu : Labels φ m ℂ n) : Torus φ m n mu →* ℂˣ where
  toFun x := ∏ c, factorCharacter L φ Q hφ hQ m hm n mu c (x c)
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

theorem torusCharacter_apply (mu : Labels φ m ℂ n) (x : Torus φ m n mu) :
    torusCharacter L φ Q hφ hQ m hm n mu x =
      ∏ c, minimalCharacter L φ Q hφ hQ m hm n c.1
        (norm φ (FiniteTorusDualLabelsR3.degree φ m ℂ n c.1)
          (cycleLength φ m n mu c) (x c)) := rfl

end Characters

section Fourier
variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m)
  (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
  (n : ℕ) [Finite (fixedTorus φ m)]

def fourierExpression (mu : Labels φ m ℂ n) :
    MvPolynomial (BoundedPermutationOrbitsR3.BoundedOrbits φ.toEquiv n × Fin n) ℂ :=
  ∏ c : Cycle φ m n mu,
    power L φ Q hφ hQ m hm hfinite n c.1 (cycleLength φ m n mu c)

theorem factor_eq_fourier (mu : Labels φ m ℂ n) (c : Cycle φ m n mu) :
    letI : Finite (fixedTorus φ (cycleDegree φ m n mu c)) :=
      hfinite _ (cycleDegree_pos φ m n mu c)
    letI : Fintype (fixedTorus φ (cycleDegree φ m n mu c)) := Fintype.ofFinite _
    power L φ Q hφ hQ m hm hfinite n c.1 (cycleLength φ m n mu c) =
      fourierPower φ n (cycleDegree φ m n mu c)
        (cycleDegree_pos φ m n mu c) (cycleDegree_le φ m n mu c)
        (factorCharacter L φ Q hφ hQ m hm n mu c) := by
  exact power_of_bound L φ Q hφ hQ m hm hfinite n c.1 _
    (cycleLength_pos φ m n mu c) (cycleDegree_le φ m n mu c)

theorem fourierExpression_weighted (mu : Labels φ m ℂ n) :
    (fourierExpression L φ Q hφ hQ m hm hfinite n mu).IsWeightedHomogeneous
      (TorusFourierWeightedR3.weight φ n) n := by
  have hp := IsWeightedHomogeneous.prod Finset.univ
    (fun c : Cycle φ m n mu =>
      power L φ Q hφ hQ m hm hfinite n c.1 (cycleLength φ m n mu c))
    (fun c => cycleDegree φ m n mu c)
    (fun c _ => power_weighted L φ Q hφ hQ m hm hfinite n c.1 _)
  simpa only [fourierExpression, sum_cycleDegree] using hp

theorem rename_fourierExpression (mu : Labels φ m ℂ n)
    (s : ∀ _ : BoundedPermutationOrbitsR3.BoundedOrbits φ.toEquiv n,
      Equiv.Perm (Fin n)) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation n s)
      (fourierExpression L φ Q hφ hQ m hm hfinite n mu) =
        fourierExpression L φ Q hφ hQ m hm hfinite n mu := by
  unfold fourierExpression
  rw [map_prod]
  exact Finset.prod_congr rfl (fun c _ => power_rename L φ Q hφ hQ m hm hfinite n _ _ s)

end Fourier
end Feit.GeometricSourceTorusTermsR6
