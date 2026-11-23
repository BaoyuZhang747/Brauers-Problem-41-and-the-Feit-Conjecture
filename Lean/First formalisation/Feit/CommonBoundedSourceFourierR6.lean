import Feit.CommonBoundedTorusProductExtensionR6
import Feit.SourceScalarDualOrbitsR5

/-! The full Fourier family on the original finite scalar point-orbit
quotient, using exactly the original psi. The actual bounded dual numerator
is reindexed onto that full quotient, with empty labels outside its rank.
This provides the literal power family for polynomial substitution. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CommonBoundedSourceFourierR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open BoundedPermutationOrbitsR3 SourceScalarDualOrbitsR5
open FiniteNewtonDeterminantR3

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hcast : (Q:L)=0)
  (hQ : ∀d:ℕ,0<d → Q^d≠1 ∧ Q^d≠-1)
  (hfinite : ∀d:ℕ,0<d → Finite (fixedTorus φ d))
  (m : ℕ) (hm : 0<m) [Finite (fixedTorus φ m)]
  (N r : ℕ) (hr : r≤N)

local instance scalarOrbitFintype : Fintype (Orbits (torusAutomorphism φ m).toEquiv) :=
  Fintype.ofFinite _

def power (o : Orbits (torusAutomorphism φ m).toEquiv) (j : ℕ) :
    MvPolynomial (BoundedOrbits φ.toEquiv N × Fin N) ℂ :=
  CommonBoundedTorusProductExtensionR6.fullPower L φ Q hφ hQ hfinite m hm N
    (scalarOrbitEquiv F L p psi φ Q hφ hcast m hm o) j

theorem extend_labelsEquiv (lam : ScalarLabels L φ m r)
    (o : Orbits (torusAutomorphism φ m).toEquiv) :
    FinitePointPartitionLabelsR6.extend (characterFrobenius φ m ℂ).toEquiv
      (labelsEquiv F L p psi φ Q hφ hcast m hm r lam)
      (scalarOrbitEquiv F L p psi φ Q hφ hcast m hm o) =
    FinitePointPartitionLabelsR6.extend (torusAutomorphism φ m).toEquiv lam o := by
  have hd := scalarOrbitEquiv_degree F L p psi φ Q hφ hcast m hm o
  unfold FinitePointPartitionLabelsR6.extend
  change (if hd' : 0<dualDegree φ m ℂ (scalarOrbitEquiv F L p psi φ Q hφ hcast m hm o) ∧
      dualDegree φ m ℂ (scalarOrbitEquiv F L p psi φ Q hφ hcast m hm o)≤r then _ else _) = _
  simp only [hd]
  split_ifs with ho
  · exact labelsEquiv_apply F L p psi φ Q hφ hcast m hm r lam ⟨o,ho⟩
  · rfl

def product (lam : ScalarLabels L φ m r) :
    MvPolynomial (BoundedOrbits φ.toEquiv N × Fin N) ℂ :=
  ∏ o : Orbits (torusAutomorphism φ m).toEquiv,
    diagramExpression (power F L p psi φ Q hφ hcast hQ hfinite m hm N o)
      (FinitePointPartitionLabelsR6.extend (torusAutomorphism φ m).toEquiv lam o).transpose

theorem product_labelsEquiv (lam : ScalarLabels L φ m r) :
    CommonBoundedTorusPowersR6.product L φ Q hφ hQ hfinite N r hr m hm
      YoungDiagram.transpose (labelsEquiv F L p psi φ Q hφ hcast m hm r lam) =
      product F L p psi φ Q hφ hcast hQ hfinite m hm N r lam := by
  rw [CommonBoundedTorusProductExtensionR6.product_full]
  unfold CommonBoundedTorusProductExtensionR6.fullProduct product
  rw [← Equiv.prod_comp (scalarOrbitEquiv F L p psi φ Q hφ hcast m hm)]
  apply Finset.prod_congr rfl
  intro o _
  rw [extend_labelsEquiv F L p psi φ Q hφ hcast m hm r lam o]
  rfl

end Feit.CommonBoundedSourceFourierR6
