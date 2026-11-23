import Feit.FiniteSchurAdamsOneBoxR6
import Feit.TorusFourierSupportProjectionR6
import Feit.FiniteGreenNumeratorBoundsR3

/-! A genuine one-letter specialization of the actual two fixed-scalar
alphabets.  Its signed degree-d Newton expression and first coefficient are
calculated literally. Equality with a theta/eta functional is not assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteDualAdamsOneBoxR6
open FiniteNewtonDeterminantR3 FiniteSchurAdamsOneBoxR6
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3
open TorusFourierSupportProjectionR6 FiniteDualScalarExpressionsR6
open FiniteTorusDualLabelsR3 FiniteDualOrbitPowersR3
open StaircaseYoungDiagramsR2 StaircaseOneBoxBranchingR6

section Variables
variable {O : Type*} [DecidableEq O] (R : Type*) [CommRing R] (n : ℕ)

def oneAlphabet (z : O) (v : Fin n) :
    MvPolynomial (O × Fin n) R →ₐ[R] Polynomial (MvPolynomial (O × Fin n) R) :=
  MvPolynomial.aeval (fun i => if i.1=z then
    (if i.2=v then Polynomial.X else 0) else Polynomial.C (MvPolynomial.X i))

theorem oneAlphabet_self (z : O) (v : Fin n) (r : ℕ) (hr : 0<r) :
    oneAlphabet R n z v (∑ j : Fin n, MvPolynomial.X (z,j)^r) = Polynomial.X^r := by
  simp only [oneAlphabet, map_sum, map_pow, MvPolynomial.aeval_X]
  rw [Finset.sum_eq_single v]
  · simp
  · intro j _ hj
    simp [hj, zero_pow (Nat.ne_of_gt hr)]
  · simp

theorem oneAlphabet_other (z y : O) (hy : y≠z) (v : Fin n) (r : ℕ) :
    oneAlphabet R n z v (∑ j : Fin n, MvPolynomial.X (y,j)^r) =
      Polynomial.C (∑ j : Fin n, MvPolynomial.X (y,j)^r) := by
  simp only [oneAlphabet, map_sum, map_pow, MvPolynomial.aeval_X, if_neg hy]

end Variables

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0<m) (n : ℕ) [Fintype (BoundedOrbits φ.toEquiv n)]
  (hn : 1≤n)

def remainingPower (o : BoundedDualOrbits φ m ℂ n) (j : ℕ) :
    MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ :=
  (-1:ℂ)^(FiniteTorusDualLabelsR3.degree φ m ℂ n o*j-1) •
    orbitPower φ n (fixedAlphabet φ n hn 1)
      (FiniteTorusDualLabelsR3.degree φ m ℂ n o*j)

theorem oneAlphabet_twoAlphabetPower (c : fixedTorus φ 1) (hc : c≠1)
    (v : Fin n) (o : BoundedDualOrbits φ m ℂ n) (j : ℕ)
    (hj : 0<j) (hbound : FiniteTorusDualLabelsR3.degree φ m ℂ n o*j≤n) :
    oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
      (twoAlphabetPower L φ Q hφ hQ m hm n hn c o j) =
    signedAdamsLetter (remainingPower L φ m n hn o)
      (FiniteTorusDualLabelsR3.degree φ m ℂ n o)
      (MvPolynomial.C (orbitWeight L φ Q hφ hQ m hm n c o)) j := by
  have hz : fixedAlphabet φ n hn 1 ≠ fixedAlphabet φ n hn c := by
    intro he
    have h := (scalarOrbit_eq_fixedAlphabet φ n hn 1 zero_lt_one hn 1 c).mp he
    exact hc (Subtype.ext (congrArg (fun t : fixedTorus φ 1 => t.val) h).symm)
  have hd := (FiniteTorusDualLabelsR3.degree_bounds φ m ℂ n o).1
  rw [twoAlphabetPower, if_pos ⟨hj,hbound⟩, map_smul, map_add, map_smul]
  change (-1:ℂ)^_ • (_ • oneAlphabet ℂ n _ v (∑ j : Fin n, _^_) +
    oneAlphabet ℂ n _ v (∑ j : Fin n, _^_)) = _
  rw [oneAlphabet_self ℂ n _ v _ (Nat.mul_pos hd hj), oneAlphabet_other ℂ n _ _ hz v]
  simp only [signedAdamsLetter, adamsLetter, remainingPower,
    Algebra.smul_def, map_mul, map_pow, map_neg, map_one,
    Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, orbitPower]
  ring

theorem oneAlphabet_twoAlphabet_schur (c : fixedTorus φ 1) (hc : c≠1)
    (v : Fin n) (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram)
    (hbound : FiniteTorusDualLabelsR3.degree φ m ℂ n o*μ.card≤n) :
    oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
      (diagramExpression (twoAlphabetPower L φ Q hφ hQ m hm n hn c o) μ) =
    diagramExpression (signedAdamsLetter (remainingPower L φ m n hn o)
      (FiniteTorusDualLabelsR3.degree φ m ℂ n o)
      (MvPolynomial.C (orbitWeight L φ Q hφ hQ m hm n c o))) μ := by
  rw [show oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
      (diagramExpression (twoAlphabetPower L φ Q hφ hQ m hm n hn c o) μ) =
      ((oneAlphabet ℂ n (fixedAlphabet φ n hn c) v).restrictScalars ℚ)
      (diagramExpression (twoAlphabetPower L φ Q hφ hQ m hm n hn c o) μ) from rfl,
    map_diagramExpression]
  apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
  intro j hj hcard
  exact oneAlphabet_twoAlphabetPower L φ Q hφ hQ m hm n hn c hc v o j hj
    ((Nat.mul_le_mul_left _ hcard).trans hbound)

theorem oneAlphabet_staircase_coeff (c : fixedTorus φ 1) (hc : c≠1)
    (v : Fin n) (o : BoundedDualOrbits φ m ℂ n) (a : ℕ)
    (hbound : FiniteTorusDualLabelsR3.degree φ m ℂ n o*(staircase a).card≤n) :
    (oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
      (diagramExpression (twoAlphabetPower L φ Q hφ hQ m hm n hn c o)
        (staircase a))).coeff (FiniteTorusDualLabelsR3.degree φ m ℂ n o) =
    ((-1: MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ)^
      (FiniteTorusDualLabelsR3.degree φ m ℂ n o-1) *
        MvPolynomial.C (orbitWeight L φ Q hφ hQ m hm n c o)) *
      ∑ t : Fin a, diagramExpression (remainingPower L φ m n hn o) (cornerDeleted a t) := by
  rw [oneAlphabet_twoAlphabet_schur L φ Q hφ hQ m hm n hn c hc v o _ hbound]
  exact signedAdamsLetter_staircase _ _
    (FiniteTorusDualLabelsR3.degree_bounds φ m ℂ n o).1 _ a

theorem oneAlphabet_label_staircase_coeff [Finite (fixedTorus φ m)]
    (c : fixedTorus φ 1) (hc : c≠1) (v : Fin n)
    (lam : Labels φ m ℂ n) (o : BoundedDualOrbits φ m ℂ n)
    (a : ℕ) (hshape : lam.val o = staircase a) :
    (oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
      (diagramExpression (twoAlphabetPower L φ Q hφ hQ m hm n hn c o)
        (staircase a))).coeff (FiniteTorusDualLabelsR3.degree φ m ℂ n o) =
    ((-1: MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ)^
      (FiniteTorusDualLabelsR3.degree φ m ℂ n o-1) *
        MvPolynomial.C (orbitWeight L φ Q hφ hQ m hm n c o)) *
      ∑ t : Fin a, diagramExpression (remainingPower L φ m n hn o) (cornerDeleted a t) := by
  apply oneAlphabet_staircase_coeff L φ Q hφ hQ m hm n hn c hc v o a
  have hb := Finset.single_le_sum
    (f := fun q => FiniteTorusDualLabelsR3.degree φ m ℂ n q * (lam.val q).card)
    (fun q _ => Nat.zero_le _) (Finset.mem_univ o)
  rw [lam.property, hshape] at hb
  exact hb

theorem oneAlphabet_keep_schur
    (hfinite : ∀ r : ℕ, 0<r → Finite (fixedTorus φ r))
    (c : fixedTorus φ 1) (hc : c≠1) (v : Fin n)
    (o : BoundedDualOrbits φ m ℂ n) (μ : YoungDiagram)
    (hbound : FiniteTorusDualLabelsR3.degree φ m ℂ n o*μ.card≤n) :
    oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
      (MultialphabetSupportProjectionR6.keepVariables ℂ n (fixedPair φ n hn c)
        (diagramExpression (power L φ Q hφ hQ m hm hfinite n o) μ)) =
    diagramExpression (signedAdamsLetter (remainingPower L φ m n hn o)
      (FiniteTorusDualLabelsR3.degree φ m ℂ n o)
      (MvPolynomial.C (orbitWeight L φ Q hφ hQ m hm n c o))) μ := by
  have he := map_diagramExpression
    ((MultialphabetSupportProjectionR6.keepVariables ℂ n (fixedPair φ n hn c)).restrictScalars ℚ)
    (power L φ Q hφ hQ m hm hfinite n o) μ
  have hf : (fun j => ((MultialphabetSupportProjectionR6.keepVariables ℂ n
      (fixedPair φ n hn c)).restrictScalars ℚ)
        (power L φ Q hφ hQ m hm hfinite n o j)) =
      twoAlphabetPower L φ Q hφ hQ m hm n hn c o := by
    funext j
    exact keep_power_fixedPair L φ Q hφ hQ m hm hfinite n hn c hc o j
  rw [hf] at he
  change oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
    (((MultialphabetSupportProjectionR6.keepVariables ℂ n
      (fixedPair φ n hn c)).restrictScalars ℚ) _) = _
  rw [he]
  exact oneAlphabet_twoAlphabet_schur L φ Q hφ hQ m hm n hn c hc v o μ hbound

end Feit.FiniteDualAdamsOneBoxR6
