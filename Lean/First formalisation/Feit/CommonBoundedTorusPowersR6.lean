import Feit.FiniteTorusCommonLevelPowersR4
import Feit.FiniteTorusCommonLevelSchurR4

/-! Common-period norm transport with an independent larger scalar alphabet.
The cutoff is the original character rank r; the output uses N variables and
scalar orbits through N. Every minimal character and Fourier sum is actual.
This proves the finite comparison, without a compatible-family premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CommonBoundedTorusPowersR6
open MvPolynomial FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteTorusMinimalCharacterR3 FiniteTorusCommonLevelOrbitsR3
open FiniteTorusCommonLevelLabelsR3 FiniteTorusCommonLevelPowersR4
open BoundedPermutationOrbitsR3 FiniteNewtonDeterminantR3

variable (L : Type*) [Field L] [IsAlgClosed L]
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x=x^Q)
  (hQ : ∀ d : ℕ, 0<d → Q^d≠1 ∧ Q^d≠-1)
  (hfinite : ∀ d : ℕ, 0<d → Finite (fixedTorus φ d))
  (N r : ℕ) (hr : r≤N)

def power (m : ℕ) (hm : 0<m) (o : BoundedDualOrbits φ m ℂ r) (j : ℕ) :
    MvPolynomial (BoundedOrbits φ.toEquiv N × Fin N) ℂ :=
  if hj : 0<j ∧ FiniteTorusDualLabelsR3.degree φ m ℂ r o*j≤r then
    letI : Finite (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ r o*j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ m ℂ r o).1 hj.1)
    letI : Fintype (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ m ℂ r o*j)) :=
      Fintype.ofFinite _
    fourierPower φ N _ (Nat.mul_pos (degree_bounds φ m ℂ r o).1 hj.1)
      (hj.2.trans hr) (FiniteTorusNormR3.inflate φ _ j
        (minimalCharacter L φ Q hφ hQ m hm r o))
  else 0

theorem power_eq_atDegree (m : ℕ) (hm : 0<m)
    (o : BoundedDualOrbits φ m ℂ r) (d : ℕ)
    (hd : FiniteTorusDualLabelsR3.degree φ m ℂ r o=d)
    (j : ℕ) (hj : 0<j) (hjr : d*j≤r) :
    letI : Finite (fixedTorus φ (d*j)) :=
      hfinite _ (Nat.mul_pos (hd ▸ (degree_bounds φ m ℂ r o).1) hj)
    letI : Fintype (fixedTorus φ (d*j)) := Fintype.ofFinite _
    power L φ Q hφ hQ hfinite N r hr m hm o j =
      fourierPower φ N (d*j) (Nat.mul_pos (hd ▸ (degree_bounds φ m ℂ r o).1) hj)
        (hjr.trans hr) (FiniteTorusNormR3.inflate φ d j
          (minimalCharacterAt L φ Q hφ hQ m hm r o d hd)) := by
  cases hd
  simp only [power, dif_pos (And.intro hj hjr)]
  rfl

variable (m M : ℕ) (hm : 0<m) (hM : 0<M) (hdiv : m∣M)
  (hcover : ∀ d : ℕ, 0<d → d≤r → d∣m)

theorem power_boundedEquiv (o : BoundedDualOrbits φ m ℂ r) (j : ℕ) :
    power L φ Q hφ hQ hfinite N r hr M hM
      (boundedEquiv L φ Q hφ hQ m M r hm hM hdiv hcover o) j =
      power L φ Q hφ hQ hfinite N r hr m hm o j := by
  let e := boundedEquiv L φ Q hφ hQ m M r hm hM hdiv hcover
  have heq : FiniteTorusDualLabelsR3.degree φ m ℂ r o =
      FiniteTorusDualLabelsR3.degree φ M ℂ r (e o) :=
    (boundedEquiv_degree L φ Q hφ hQ m M r hm hM hdiv hcover o).symm
  by_cases hj : 0<j ∧ FiniteTorusDualLabelsR3.degree φ M ℂ r (e o)*j≤r
  · letI : Finite (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ M ℂ r (e o)*j)) :=
      hfinite _ (Nat.mul_pos (degree_bounds φ M ℂ r (e o)).1 hj.1)
    letI : Fintype (fixedTorus φ (FiniteTorusDualLabelsR3.degree φ M ℂ r (e o)*j)) :=
      Fintype.ofFinite _
    rw [power_eq_atDegree L φ Q hφ hQ hfinite N r hr M hM (e o) _ rfl j hj.1 hj.2,
      power_eq_atDegree L φ Q hφ hQ hfinite N r hr m hm o _ heq j hj.1 hj.2]
    exact FiniteTorusNormOrbitsR3.inflated_fourier_sameCycle φ _ j ℂ N _ (hj.2.trans hr)
      (minimalCharacter_boundedEquiv L φ Q hφ hQ m M r hm hM hdiv hcover o)
  · have hlow : ¬(0<j ∧ FiniteTorusDualLabelsR3.degree φ m ℂ r o*j≤r) := by
      simpa only [heq] using hj
    simp only [power, dif_neg hlow]
    exact dif_neg hj

def schur (m : ℕ) (hm : 0<m) (o : BoundedDualOrbits φ m ℂ r) (μ : YoungDiagram) :
    MvPolynomial (BoundedOrbits φ.toEquiv N × Fin N) ℂ :=
  diagramExpression (power L φ Q hφ hQ hfinite N r hr m hm o) μ

theorem schur_boundedEquiv (o : BoundedDualOrbits φ m ℂ r) (μ : YoungDiagram) :
    schur L φ Q hφ hQ hfinite N r hr M hM
      (boundedEquiv L φ Q hφ hQ m M r hm hM hdiv hcover o) μ =
      schur L φ Q hφ hQ hfinite N r hr m hm o μ := by
  unfold schur
  congr 1
  funext j
  exact power_boundedEquiv L φ Q hφ hQ hfinite N r hr m M hm hM hdiv hcover o j

def product (m : ℕ) (hm : 0<m) [Finite (fixedTorus φ m)]
    (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ r) :
    MvPolynomial (BoundedOrbits φ.toEquiv N × Fin N) ℂ :=
  ∏ o, schur L φ Q hφ hQ hfinite N r hr m hm o (τ (lam.val o))

variable [Finite (fixedTorus φ m)] [Finite (fixedTorus φ M)]

theorem product_labelsEquiv (τ : YoungDiagram → YoungDiagram) (lam : Labels φ m ℂ r) :
    product L φ Q hφ hQ hfinite N r hr M hM τ
      (labelsEquiv L φ Q hφ hQ m M r hm hM hdiv hcover lam) =
      product L φ Q hφ hQ hfinite N r hr m hm τ lam := by
  unfold product
  rw [← Equiv.prod_comp (boundedEquiv L φ Q hφ hQ m M r hm hM hdiv hcover)]
  apply Finset.prod_congr rfl
  intro o _
  rw [labelsEquiv_apply, schur_boundedEquiv]

end Feit.CommonBoundedTorusPowersR6
