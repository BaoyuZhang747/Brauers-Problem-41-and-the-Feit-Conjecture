import Feit.MarkedSquaredScalarLabelsR6
import Feit.FiniteScalarFrobeniusOrbitsR3
import Feit.QuadraticFiniteFieldTraceOneR2

/-! The same fixed embedding of the quadratic field supplies its algebra
structure on the scalar closure. Its genuine Frobenius is the square of
inverse Frobenius over the original field. Label transport below is by this
proved equality and preserves the full scalar point function. -/

noncomputable section
namespace Feit.QuadraticScalarFrobeniusR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteScalarFrobeniusOrbitsR3 FiniteFieldFixedMatricesR3
open QuadraticFiniteFieldTraceOneR2 FiniteTorusCharacterFourierR3
open SourceScalarDualOrbitsR5

variable (F K L : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

abbrev embeddingAlgebra : Algebra K L := e.toRingHom.toAlgebra
def frobenius : MulAut Lˣ := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  exact scalarFrobenius K L

theorem algebraMap_eq (x : K) :
    letI : Algebra K L := embeddingAlgebra F K L e
    algebraMap K L x=e x := rfl

theorem square_eq : (inverseFrobenius F L)^2=frobenius F K L hquad e := by
  letI : Algebra K L := embeddingAlgebra F K L e
  letI : IsScalarTower F K L := IsScalarTower.of_algHom e
  letI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K:=F) K
  letI : Finite K := finite_extension F K hquad
  change (inverseFrobenius F L)^2=scalarFrobenius K L
  apply MulEquiv.ext
  intro x
  rw [pow_two,MulAut.mul_apply,unitary_square]
  apply Units.ext
  change (x:L)^(Nat.card F*Nat.card F)=qFrobeniusEquiv K L (x:L)
  rw [qFrobeniusEquiv_apply,card_eq F K hquad,pow_two]

theorem embedded_sigma (x : K) :
    e (sigma F K hquad x)=qFrobeniusEquiv F L (e x) := by
  rw [sigma_apply,map_pow,qFrobeniusEquiv_apply]

section Transport
variable {L} (φ θ : MulAut Lˣ) (h : φ=θ) (d n : ℕ)
  [Finite (fixedTorus φ d)] [Finite (fixedTorus θ d)]

def transportLabels (lam : ScalarLabels L φ d n) : ScalarLabels L θ d n := by
  subst θ
  exact lam

theorem transportLabels_point
    (lam : ScalarLabels L φ d n) :
    ScalarLabelPointExtensionR6.pointLabel L θ d n (transportLabels φ θ h d n lam)=
      ScalarLabelPointExtensionR6.pointLabel L φ d n lam := by
  subst θ
  rfl
end Transport

variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
  [Finite (fixedTorus ((inverseFrobenius F L)^2) d)]
  [Finite (fixedTorus (frobenius F K L hquad e) d)]
  (Λ : YoungDiagram) (lam : ScalarLabels L (inverseFrobenius F L) d n)

def outsideLabels : ScalarLabels L (frobenius F K L hquad e) d
    (MarkedScalarLabelsR6.outsideRank L (inverseFrobenius F L) d n Λ lam) :=
  transportLabels _ _ (square_eq F K L hquad e) d _
    (MarkedSquaredScalarLabelsR6.outsideLabels L (inverseFrobenius F L) d n Λ lam)

theorem outside_full_points :
    ScalarLabelPointExtensionR6.pointLabel L (frobenius F K L hquad e) d _
      (outsideLabels F K L hquad e d n Λ lam)=
    ScalarLabelPointExtensionR6.pointLabel L (inverseFrobenius F L) d _
      (MarkedScalarLabelsR6.outsideLabels L (inverseFrobenius F L) d n Λ lam) := by
  unfold outsideLabels
  rw [transportLabels_point]
  exact MarkedSquaredScalarLabelsR6.outside_full_points_eq L (inverseFrobenius F L) d n Λ lam

end Feit.QuadraticScalarFrobeniusR6
