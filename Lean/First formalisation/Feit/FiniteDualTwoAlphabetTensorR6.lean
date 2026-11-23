import Feit.TwoAlphabetNewtonTensorR6
import Feit.FiniteDualSupportAdamsR6

/-! The genuine two-alphabet Fourier numerator is evaluated from the bounded
two-alphabet formal Newton polynomial.  This is an unspecialized polynomial
identity on the original dual support, with its actual orbit weights and
both signed power alphabets. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteDualTwoAlphabetTensorR6
open MvPolynomial FiniteNewtonDeterminantR3 TwoAlphabetNewtonTensorR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open BoundedPermutationOrbitsR3 FiniteTorusCommonLevelSchurR4
open FiniteDualAdamsOneBoxR6 FiniteDualScalarExpressionsR6
open TorusFourierSupportProjectionR6 MultialphabetSupportProjectionR6
open FiniteDualSupportAdamsR6

variable (L : Type*) [Field L] [IsAlgClosed L] (φ : MulAut Lˣ)
  (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (m : ℕ) (hm : 0 < m) (n : ℕ)
  [Fintype (BoundedOrbits φ.toEquiv n)] (hn : 1 ≤ n)

def alphabets (c : fixedTorus φ 1) : Bool → BoundedOrbits φ.toEquiv n :=
  fun b => if b then fixedAlphabet φ n hn c else fixedAlphabet φ n hn 1

def signedSubstitution (c : fixedTorus φ 1) :
    MvPolynomial (Bool × Fin n) ℂ →ₐ[ℂ]
      MvPolynomial (BoundedOrbits φ.toEquiv n × Fin n) ℂ :=
  substitution ℂ n n (alphabets L φ n hn c) (fun _ i => (-1 : ℂ)^i.val)

theorem signedSubstitution_atom (c : fixedTorus φ 1)
    (o : BoundedDualOrbits φ m ℂ n) (r : ℕ) :
    signedSubstitution L φ n hn c
      (formalAtom ℂ n (degree φ m ℂ n o*r)
        (orbitWeight L φ Q hφ hQ m hm n c o ^ r)) =
      twoAlphabetPower L φ Q hφ hQ m hm n hn c o r := by
  have hw : 0 < degree φ m ℂ n o := (degree_bounds φ m ℂ n o).1
  by_cases hr : 0 < r ∧ degree φ m ℂ n o*r ≤ n
  · have hp : 0 < degree φ m ℂ n o*r := Nat.mul_pos hw hr.1
    rw [signedSubstitution, substitution_formalAtom ℂ n n _ _ _ hp hr.2,
      twoAlphabetPower, if_pos hr]
    simp only [alphabets, Bool.false_eq_true, if_false, if_true,
      map_smul, psum, map_sum, map_pow, rename_X, orbitPower,
      smul_add, smul_smul]
    congr 1
    ring
  · have he : ¬ (0 < degree φ m ℂ n o*r ∧ degree φ m ℂ n o*r ≤ n) := by
      intro he
      exact hr ⟨Nat.pos_of_mul_pos_left he.1, he.2⟩
    simp only [formalAtom, dif_neg he, map_zero, twoAlphabetPower, if_neg hr]

variable (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
  [Finite (fixedTorus φ m)]

theorem projected_product (c : fixedTorus φ 1) (hc : c ≠ 1)
    (lam : Labels φ m ℂ n) (a : ℕ)
    (hshape : ∀ o, lam.val o ≠ ⊥ → lam.val o = StaircaseYoungDiagramsR2.staircase a) :
    keepVariables ℂ n (fixedPair φ n hn c)
      (FiniteTorusCommonLevelSchurR4.product L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose lam) =
    signedSubstitution L φ n hn c
      (formalProduct ℂ n (supportDegree φ m n lam)
        (fun o => orbitWeight L φ Q hφ hQ m hm n c o.val)
        (fun _ => StaircaseYoungDiagramsR2.staircase a)) := by
  rw [product_support L φ m n Q hφ hQ hm hfinite lam a hshape,
    map_prod, formalProduct, map_prod]
  apply Finset.prod_congr rfl
  intro o _
  change (keepVariables ℂ n (fixedPair φ n hn c)).restrictScalars ℚ
    (diagramExpression (FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n o.val)
      (StaircaseYoungDiagramsR2.staircase a)) =
    (signedSubstitution L φ n hn c).restrictScalars ℚ
      (diagramExpression (fun r => formalAtom ℂ n (supportDegree φ m n lam o*r)
        (orbitWeight L φ Q hφ hQ m hm n c o.val ^ r))
        (StaircaseYoungDiagramsR2.staircase a))
  rw [map_diagramExpression, map_diagramExpression]
  apply congrArg (fun P => diagramExpression P (StaircaseYoungDiagramsR2.staircase a))
  funext r
  change keepVariables ℂ n (fixedPair φ n hn c)
    (FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n o.val r) =
    signedSubstitution L φ n hn c
      (formalAtom ℂ n (degree φ m ℂ n o.val*r)
        (orbitWeight L φ Q hφ hQ m hm n c o.val ^ r))
  rw [signedSubstitution_atom, keep_power_fixedPair L φ Q hφ hQ m hm hfinite n hn c hc]

end Feit.FiniteDualTwoAlphabetTensorR6
