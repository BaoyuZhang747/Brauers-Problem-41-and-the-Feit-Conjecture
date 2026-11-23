import Feit.FiniteDualAdamsFullR6
import Feit.StaircaseAdamsProductR6
import Feit.DualSchurCoefficientFieldR4

/-! Full allocation expansion of the actual common-level Fourier product.
The index set is exactly the nonempty support of its genuine dual label.
Empty diagrams contribute one, and the label's weighted rank supplies every
capacity bound. No character functional or dominance vanishing is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteDualSupportAdamsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open BoundedPermutationOrbitsR3 FiniteTorusCommonLevelSchurR4
open FiniteNewtonDeterminantR3 StaircaseYoungDiagramsR2
open FiniteDualAdamsOneBoxR6 FiniteDualScalarExpressionsR6
open TorusFourierSupportProjectionR6 StaircaseAdamsProductR6

variable {L : Type*} [Field L] (φ : MulAut Lˣ) (m n : ℕ)
  [Finite (fixedTorus φ m)]

abbrev Support (lam : Labels φ m ℂ n) :=
  {o : BoundedDualOrbits φ m ℂ n // lam.val o ≠ ⊥}

def supportDegree (lam : Labels φ m ℂ n) (o : Support φ m n lam) : ℕ :=
  FiniteTorusDualLabelsR3.degree φ m ℂ n o.val

theorem supportDegree_pos (lam : Labels φ m ℂ n) (o : Support φ m n lam) :
    0 < supportDegree φ m n lam o :=
  (FiniteTorusDualLabelsR3.degree_bounds φ m ℂ n o.val).1

theorem supportDegree_rank (lam : Labels φ m ℂ n) (a : ℕ)
    (hshape : ∀ o, lam.val o ≠ ⊥ → lam.val o = staircase a) :
    (∑ o : Support φ m n lam, supportDegree φ m n lam o) * (staircase a).card = n := by
  rw [Finset.sum_mul]
  calc
    _ = ∑ o : BoundedDualOrbits φ m ℂ n,
        FiniteTorusDualLabelsR3.degree φ m ℂ n o * (lam.val o).card := by
      apply Fintype.sum_of_injective (fun o : Support φ m n lam => o.val)
        Subtype.val_injective
      · intro o ho
        have hz : lam.val o = ⊥ := by
          by_contra hn
          exact ho ⟨⟨o,hn⟩,rfl⟩
        simp [hz]
      · intro o
        rw [hshape o.val o.property]
        rfl
    _ = n := lam.property

theorem supportDegree_sum (lam : Labels φ m ℂ n) (a k : ℕ)
    (hshape : ∀ o, lam.val o ≠ ⊥ → lam.val o = staircase a)
    (hcard : 0 < (staircase a).card) (hrank : n = k * (staircase a).card) :
    (∑ o : Support φ m n lam, supportDegree φ m n lam o) = k := by
  apply Nat.eq_of_mul_eq_mul_right hcard
  rw [supportDegree_rank φ m n lam a hshape, hrank]

variable (L) [IsAlgClosed L]
  (Q : ℤ) (hφ : ∀ x, φ x = x ^ Q)
  (hQ : ∀ d : ℕ, 0 < d → Q ^ d ≠ 1 ∧ Q ^ d ≠ -1)
  (hm : 0 < m) (hfinite : ∀ r : ℕ, 0 < r → Finite (fixedTorus φ r))
  [Fintype (BoundedOrbits φ.toEquiv n)] (hn : 1 ≤ n)

omit [Fintype (BoundedOrbits φ.toEquiv n)] in
theorem product_support (lam : Labels φ m ℂ n) (a : ℕ)
    (hshape : ∀ o, lam.val o ≠ ⊥ → lam.val o = staircase a) :
    product L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose lam =
      ∏ o : Support φ m n lam,
        diagramExpression (FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite n o.val)
          (staircase a) := by
  symm
  apply Fintype.prod_of_injective (fun o : Support φ m n lam => o.val)
    Subtype.val_injective
  · intro o ho
    have hz : lam.val o = ⊥ := by
      by_contra hn
      exact ho ⟨⟨o,hn⟩,rfl⟩
    change diagramExpression _ (lam.val o).transpose = 1
    rw [hz]
    have hb : (⊥ : YoungDiagram).transpose = ⊥ := by ext x; simp
    rw [hb]
    exact DualSchurCoefficientFieldR4.diagramExpression_of_card_zero _ _ rfl
  · intro o
    change diagramExpression _ (staircase a) = diagramExpression _ (lam.val o.val).transpose
    rw [hshape o.val o.property, staircase_transpose]

theorem oneAlphabet_keep_product (c : fixedTorus φ 1) (hc : c ≠ 1) (v : Fin n)
    (lam : Labels φ m ℂ n) (a : ℕ)
    (hshape : ∀ o, lam.val o ≠ ⊥ → lam.val o = staircase a) :
    oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
      (MultialphabetSupportProjectionR6.keepVariables ℂ n (fixedPair φ n hn c)
        (product L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose lam)) =
      ∑ s : Support φ m n lam → Finset (Fin a),
        Polynomial.C (allocationWeight (supportDegree φ m n lam)
          (fun o => remainingPower L φ m n hn o.val)
          (fun o => MvPolynomial.C (orbitWeight L φ Q hφ hQ m hm n c o.val)) s) *
        Polynomial.X ^ allocationDegree (supportDegree φ m n lam) s := by
  rw [product_support L φ m n Q hφ hQ hm hfinite lam a hshape, map_prod, map_prod]
  have he (o : Support φ m n lam) :=
    oneAlphabet_keep_schur L φ Q hφ hQ m hm n hn hfinite c hc v o.val (staircase a)
      (by
        have hb := Finset.single_le_sum
          (f := fun q => FiniteTorusDualLabelsR3.degree φ m ℂ n q * (lam.val q).card)
          (fun q _ => Nat.zero_le _) (Finset.mem_univ o.val)
        rw [lam.property, hshape o.val o.property] at hb
        exact hb)
  simp_rw [he]
  convert full_product (supportDegree φ m n lam) (supportDegree_pos φ m n lam)
    (fun o => remainingPower L φ m n hn o.val)
    (fun o => MvPolynomial.C (orbitWeight L φ Q hφ hQ m hm n c o.val)) a using 1
  · rfl
  · apply Finset.sum_congr
    · ext s
      simp only [Finset.mem_univ]
    · intro s _
      rfl

theorem oneAlphabet_keep_product_coeff (c : fixedTorus φ 1) (hc : c ≠ 1) (v : Fin n)
    (lam : Labels φ m ℂ n) (a e : ℕ)
    (hshape : ∀ o, lam.val o ≠ ⊥ → lam.val o = staircase a) :
    (oneAlphabet ℂ n (fixedAlphabet φ n hn c) v
      (MultialphabetSupportProjectionR6.keepVariables ℂ n (fixedPair φ n hn c)
        (product L φ Q hφ hQ hfinite m hm n YoungDiagram.transpose lam))).coeff e =
      ∑ s ∈ (Finset.univ.filter fun s : Support φ m n lam → Finset (Fin a) =>
        allocationDegree (supportDegree φ m n lam) s = e),
        allocationWeight (supportDegree φ m n lam)
          (fun o => remainingPower L φ m n hn o.val)
          (fun o => MvPolynomial.C (orbitWeight L φ Q hφ hQ m hm n c o.val)) s := by
  rw [oneAlphabet_keep_product L φ m n Q hφ hQ hm hfinite hn c hc v lam a hshape,
    Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases he : allocationDegree (supportDegree φ m n lam) s = e
  · simp [he]
  · simp [he, Ne.symm he]
    rfl

end Feit.FiniteDualSupportAdamsR6
