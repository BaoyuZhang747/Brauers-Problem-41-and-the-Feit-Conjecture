import Feit.CommonBoundedTorusPowersR6
import Feit.FinitePointPartitionLabelsR6
import Feit.DualSchurCoefficientFieldR4
import Feit.FiniteGreenNumeratorBoundsR3

/-! Extend the actual lower-rank Fourier numerator to the full original
finite torus character-orbit quotient. Empty omitted diagrams contribute
one; on every nonempty component the actual weighted rank proves that the
original and ambient cutoffs agree for every Newton index that is used. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CommonBoundedTorusProductExtensionR6
open MvPolynomial FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusDualOrbitsR3 FiniteTorusMinimalCharacterR3
open BoundedPermutationOrbitsR3 FiniteNewtonDeterminantR3

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x=x^Q)
  (hQ : ∀ d : ℕ, 0<d → Q^d≠1 ∧ Q^d≠-1)
  (hfinite : ∀ d : ℕ, 0<d → Finite (fixedTorus φ d))
  (m : ℕ) (hm : 0<m) [Finite (fixedTorus φ m)]
  (N r : ℕ) (hr : r≤N)

def fullPower (o : DualOrbits φ m ℂ) (j : ℕ) :
    MvPolynomial (BoundedOrbits φ.toEquiv N × Fin N) ℂ :=
  if ho : 0<dualDegree φ m ℂ o ∧ dualDegree φ m ℂ o≤N then
    FiniteDualOrbitPowersR3.power L φ Q hφ hQ m hm hfinite N ⟨o,ho⟩ j
  else 0

theorem fullPower_at (o : BoundedDualOrbits φ m ℂ r) (j : ℕ)
    (hj : 0<j) (hjr : FiniteTorusDualLabelsR3.degree φ m ℂ r o*j≤r) :
    fullPower L φ Q hφ hQ hfinite m hm N o.val j =
      CommonBoundedTorusPowersR6.power L φ Q hφ hQ hfinite N r hr m hm o j := by
  let oN : BoundedDualOrbits φ m ℂ N := ⟨o.val,o.property.1,o.property.2.trans hr⟩
  have ho : 0<dualDegree φ m ℂ o.val ∧ dualDegree φ m ℂ o.val≤N := oN.property
  rw [fullPower, dif_pos ho]
  letI : Finite (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ r o*j)) :=
    hfinite _ (Nat.mul_pos o.property.1 hj)
  letI : Fintype (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ r o*j)) := Fintype.ofFinite _
  have he := FiniteDualOrbitPowersR3.power_eq_of_representative
    L φ Q hφ hQ m hm hfinite N oN (representative φ m r o)
    (representative_orbit φ m r o) (minimalCharacter L φ Q hφ hQ m hm r o)
    (minimalCharacter_inflate L φ Q hφ hQ m hm r o) j hj (hjr.trans hr)
  exact he.trans (CommonBoundedTorusPowersR6.power_eq_atDegree
    L φ Q hφ hQ hfinite N r hr m hm o _ rfl j hj hjr).symm

local instance fullOrbitFintype : Fintype (DualOrbits φ m ℂ) := Fintype.ofFinite _

def fullProduct (lam : Labels φ m ℂ r) :
    MvPolynomial (BoundedOrbits φ.toEquiv N × Fin N) ℂ :=
  ∏ o : DualOrbits φ m ℂ,
    diagramExpression (fullPower L φ Q hφ hQ hfinite m hm N o)
      (FinitePointPartitionLabelsR6.extend (characterFrobenius φ m ℂ).toEquiv lam o).transpose

theorem product_full (lam : Labels φ m ℂ r) :
    CommonBoundedTorusPowersR6.product L φ Q hφ hQ hfinite N r hr m hm
        YoungDiagram.transpose lam =
      fullProduct L φ Q hφ hQ hfinite m hm N r lam := by
  unfold CommonBoundedTorusPowersR6.product fullProduct
  apply Fintype.prod_of_injective
    (fun o : BoundedDualOrbits φ m ℂ r => o.val) Subtype.val_injective
  · intro o ho
    have he : FinitePointPartitionLabelsR6.extend (characterFrobenius φ m ℂ).toEquiv lam o = ⊥ := by
      unfold FinitePointPartitionLabelsR6.extend
      split_ifs with h
      · exact False.elim (ho ⟨⟨o,h⟩,rfl⟩)
      · rfl
    rw [he]
    exact DualSchurCoefficientFieldR4.diagramExpression_of_card_zero _ _
      (by rw [PartitionShapeEquivalenceR3.card_transpose]; rfl)
  · intro o
    rw [FinitePointPartitionLabelsR6.extend_apply]
    apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
    intro j hj hjcard
    rw [PartitionShapeEquivalenceR3.card_transpose] at hjcard
    have hb := Finset.single_le_sum
      (f := fun i : BoundedDualOrbits φ m ℂ r =>
        FiniteTorusDualLabelsR3.degree φ m ℂ r i*(lam.val i).card)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ o)
    rw [lam.property] at hb
    exact (fullPower_at L φ Q hφ hQ hfinite m hm N r hr o j (by omega)
      ((Nat.mul_le_mul_left _ hjcard).trans hb)).symm

end Feit.CommonBoundedTorusProductExtensionR6
