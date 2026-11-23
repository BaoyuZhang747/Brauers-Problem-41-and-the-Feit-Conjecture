import Feit.SourceScalarDomainPointsR6
import Feit.SourceScalarClosurePointsR6
import Feit.ScalarLabelWeightedSupportR6

/-! A genuine domain-versus-scalar label return preserves the full original
partition function under its corrected scalar action. The inverse-pullback
convention determines the correction a(c), and cardinality then gives the
actual weighted action used by the proper-Levi construction. -/

noncomputable section
namespace Feit.SourceScalarDomainWeightReturnR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open SourceScalarDomainLabelsR6 ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6

variable (L : Type*) [Field L] (phi a : MulAut Lˣ) (hc : Commute phi a)
  (d n : ℕ) [Finite (fixedTorus phi d)]

theorem pointLabel_domain_apply (lam : ScalarLabels L phi d n) (x : Lˣ) :
    pointLabel L phi d n (scalarLabelDomain phi a hc d n lam) x=
      pointLabel L phi d n lam (a x) := by
  simpa only [MulEquiv.symm_apply_apply] using
    SourceScalarDomainPointsR6.pointLabel_domain L phi a hc d n lam (a x)

variable (F : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (Q : ℤ) (hphi : ∀x,phi x=x^Q) (hQ : (Q:L)=0) (hd : 0<d)

theorem corrected_points (lam : ScalarLabels L phi d n) (c : fixedTorus phi 1)
    (hr : scalarLabelDomain phi a hc d n lam=
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam)
    (x : Lˣ) :
    pointLabel L phi d n lam (a c.val*a x)=pointLabel L phi d n lam x := by
  rw [← map_mul,← pointLabel_domain_apply L phi a hc d n,hr]
  exact SourceScalarClosurePointsR6.pointLabel_scalar F L p psi phi Q hphi hQ d hd n c lam x

theorem corrected_weight (lam : ScalarLabels L phi d n) (c : fixedTorus phi 1)
    (hr : scalarLabelDomain phi a hc d n lam=
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam)
    (x : Lˣ) : weight L phi d n lam (a c.val*a x)=weight L phi d n lam x :=
  congrArg YoungDiagram.card (corrected_points L phi a hc d n F p psi Q hphi hQ hd lam c hr x)

end Feit.SourceScalarDomainWeightReturnR6
