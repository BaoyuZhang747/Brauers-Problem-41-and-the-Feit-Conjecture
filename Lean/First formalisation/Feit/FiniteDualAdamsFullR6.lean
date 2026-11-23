import Feit.StaircaseNegativeLetterR6
import Feit.FiniteDualAdamsOneBoxR6

/-! Full finite corner-subset expansion of the actual two-alphabet torus
Fourier polynomial after one-letter specialization of the chosen scalar
alphabet. Orbit degree, original orbit weight, and every Adams sign remain
literal. The capacity bound is derived from an actual finite dual label.
No equality with a group theta/eta functional is assumed or asserted. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteDualAdamsFullR6
open FiniteNewtonDeterminantR3 FiniteDualAdamsOneBoxR6 StaircaseNegativeLetterR6
open StaircaseSubsetDiagramsR6 StaircaseYoungDiagramsR2
open FiniteTorusCharacterFourierR3 BoundedPermutationOrbitsR3 TorusFourierSupportProjectionR6
open FiniteDualScalarExpressionsR6 FiniteTorusDualLabelsR3 FiniteDualOrbitPowersR3

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0<m) (n : ℕ) [Fintype (BoundedOrbits φ.toEquiv n)]
  (hn : 1≤n)

def fullExpansion (c : fixedTorus φ 1) (o : BoundedDualOrbits φ m ℂ n) (a : ℕ) :
    Polynomial (MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ) :=
  ∑ s : Finset (Fin a), Polynomial.C
    (diagramExpression (remainingPower L φ m n hn o) (stripDiagram a s) *
      (((-1 : MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ)^
        (FiniteTorusDualLabelsR3.degree φ m ℂ n o-1) *
          MvPolynomial.C (orbitWeight L φ Q hφ hQ m hm n c o))^s.card)) *
    Polynomial.X^(FiniteTorusDualLabelsR3.degree φ m ℂ n o*s.card)

theorem oneAlphabet_twoAlphabet_full (c : fixedTorus φ 1) (hc : c≠1)
    (v : Fin n) (o : BoundedDualOrbits φ m ℂ n) (a : ℕ)
    (hbound : FiniteTorusDualLabelsR3.degree φ m ℂ n o*(staircase a).card≤n) :
    oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
      (diagramExpression (twoAlphabetPower L φ Q hφ hQ m hm n hn c o) (staircase a)) =
      fullExpansion L φ Q hφ hQ m hm n hn c o a := by
  rw [oneAlphabet_twoAlphabet_schur L φ Q hφ hQ m hm n hn c hc v o _ hbound]
  exact staircase_signedAdams_full _ _ (FiniteTorusDualLabelsR3.degree_bounds φ m ℂ n o).1 _ a

theorem oneAlphabet_label_full [Finite (fixedTorus φ m)]
    (c : fixedTorus φ 1) (hc : c≠1) (v : Fin n) (lam : Labels φ m ℂ n)
    (o : BoundedDualOrbits φ m ℂ n) (a : ℕ) (hshape : lam.val o=staircase a) :
    oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
      (diagramExpression (twoAlphabetPower L φ Q hφ hQ m hm n hn c o) (staircase a)) =
      fullExpansion L φ Q hφ hQ m hm n hn c o a := by
  apply oneAlphabet_twoAlphabet_full L φ Q hφ hQ m hm n hn c hc v o a
  have hb := Finset.single_le_sum
    (f := fun q => FiniteTorusDualLabelsR3.degree φ m ℂ n q*(lam.val q).card)
    (fun q _ => Nat.zero_le _) (Finset.mem_univ o)
  rw [lam.property, hshape] at hb
  exact hb

theorem oneAlphabet_keep_full
    (hfinite : ∀ r : ℕ, 0<r → Finite (fixedTorus φ r))
    (c : fixedTorus φ 1) (hc : c≠1) (v : Fin n)
    (o : BoundedDualOrbits φ m ℂ n) (a : ℕ)
    (hbound : FiniteTorusDualLabelsR3.degree φ m ℂ n o*(staircase a).card≤n) :
    oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
      (MultialphabetSupportProjectionR6.keepVariables ℂ n (fixedPair φ n hn c)
        (diagramExpression (power L φ Q hφ hQ m hm hfinite n o) (staircase a))) =
      fullExpansion L φ Q hφ hQ m hm n hn c o a := by
  rw [oneAlphabet_keep_schur L φ Q hφ hQ m hm n hn hfinite c hc v o _ hbound]
  exact staircase_signedAdams_full _ _ (FiniteTorusDualLabelsR3.degree_bounds φ m ℂ n o).1 _ a

end Feit.FiniteDualAdamsFullR6
