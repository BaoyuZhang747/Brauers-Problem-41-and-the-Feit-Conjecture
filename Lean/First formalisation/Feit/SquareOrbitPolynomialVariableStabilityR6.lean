import Feit.MultialphabetSchurVariableStabilityR6
import Feit.SquareOrbitPolynomialR6

/-! Literal finite-variable stability of the arbitrary squared-orbit fold.
Positive relative Adams degrees preserve zero-variable truncation. Genuine
Schur-coordinate equality follows in the stable doubled-rank range, with
no polynomial-comparison premise supplied by the caller. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SquareOrbitPolynomialVariableStabilityR6
open MvPolynomial HallLittlewoodAlphabetStabilityR6
open MultialphabetHLVariableStabilityR6 BoundedPermutationOrbitsR3
open SquareOrbitPolynomialR6 MarkedSquareOrbitPolynomialR6

variable (R : Type*) [Field R]

theorem zeroTruncate_expand (m n k : ℕ) (hk : 0<k) (P : MvPolynomial (Fin n) R) :
    zeroTruncate R m n (expand k P)=expand k (zeroTruncate R m n P) := by
  have he : (zeroTruncate R m n).comp (expand k).toRingHom =
      (expand k).toRingHom.comp (zeroTruncate R m n) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [expand_C]
    · intro i
      by_cases hi : i.val<m <;> simp [hi,hk.ne']
  exact RingHom.congr_fun he P

variable {X : Type*} [Finite X] (f : Equiv.Perm X)
local instance orbitFintype : Fintype (Orbits f) := Fintype.ofFinite _
local instance squareOrbitFintype : Fintype (Orbits (f^2)) := Fintype.ofFinite _

theorem relativeDegree_pos (q : Orbits (f^2)) : 0<relativeDegree f q := by
  rcases Nat.even_or_odd (orbitDegree f (PermutationSquareOrbitsR6.fold f q)) with he|ho
  · rw [relativeDegree_even f q he]
    decide
  · rw [relativeDegree_odd f q ho]
    decide

variable (A : Orbits (f^2) → YoungDiagram) [Algebra ℚ R]

theorem truncate_polynomial (m n : ℕ) (hmn : m≤n) :
    truncate R m n (polynomial f A R n)=polynomial f A R m := by
  rw [polynomial,polynomial,map_prod]
  apply Finset.prod_congr rfl
  intro q _
  rw [truncate_rename,zeroTruncate_expand R m n _ (relativeDegree_pos f q),
    FiniteSchurAlphabetStabilityR6.zeroTruncate_schur R m n hmn]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

theorem coefficients_truncate (m n : ℕ) (hNm : 2*lowerRank f A≤m) (hmn : m≤n)
    (i : MultialphabetSchurBasisR6.Index (orbitDegree f) n (2*lowerRank f A)) :
    (MultialphabetSchurBasisR6.basis h hb ht R (orbitDegree f) n (2*lowerRank f A)
      (FinitePointPartitionLabelsR6.orbitDegree_pos f)).repr (vector f A R n) i =
    (MultialphabetSchurBasisR6.basis h hb ht R (orbitDegree f) m (2*lowerRank f A)
      (FinitePointPartitionLabelsR6.orbitDegree_pos f)).repr (vector f A R m)
      (indexEquiv (orbitDegree f) m n (2*lowerRank f A) hNm hmn i) := by
  apply MultialphabetSchurVariableStabilityR6.coefficients_truncate h hb ht
    (orbitDegree f) m n (2*lowerRank f A) hNm hmn (FinitePointPartitionLabelsR6.orbitDegree_pos f)
  rw [vector_val,vector_val,truncate_polynomial R f A m n hmn]

end Feit.SquareOrbitPolynomialVariableStabilityR6
