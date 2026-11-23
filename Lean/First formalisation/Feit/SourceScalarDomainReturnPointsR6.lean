import Feit.SourceScalarClosurePointsR6
import Feit.SourceScalarDomainPointsR6

/-! The same scalar domain automorphism transports equal full point functions
across the original and squared-Frobenius tori. Actual determinant-return
equations therefore agree without any new character-return premise. -/

noncomputable section
namespace Feit.SourceScalarDomainReturnPointsR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 SourceScalarDomainLabelsR6 SourceScalarDomainPointsR6

variable (L : Type*) [Field L] (phi theta a : MulAut Lˣ)
  (hphiA : Commute phi a) (hthetaA : Commute theta a)
  (d n m t : ℕ) [Finite (fixedTorus phi d)] [Finite (fixedTorus theta m)]

theorem domain_points_eq (lam : ScalarLabels L phi d n) (nu : ScalarLabels L theta m t)
    (he : pointLabel L phi d n lam=pointLabel L theta m t nu) :
    pointLabel L phi d n (scalarLabelDomain phi a hphiA d n lam) =
      pointLabel L theta m t (scalarLabelDomain theta a hthetaA m t nu) := by
  funext x
  obtain ⟨y,rfl⟩ := a.symm.surjective x
  rw [pointLabel_domain,pointLabel_domain,he]

variable (F B : Type*) [Field F] [Finite F] [Algebra F L] [Algebra.IsAlgebraic F L]
  [Field B] [Finite B] [Algebra B L] [Algebra.IsAlgebraic B L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (Q T : ℤ) (hphi : ∀x,phi x=x^Q) (htheta : ∀x,theta x=x^T)
  (hQ : (Q:L)=0) (hT : (T:L)=0) (hd : 0<d) (hm : 0<m)

theorem return_iff_of_points (lam : ScalarLabels L phi d n) (nu : ScalarLabels L theta m t)
    (he : pointLabel L phi d n lam=pointLabel L theta m t nu)
    (c : fixedTorus phi 1) (b : fixedTorus theta 1) (hcb : c.val=b.val) :
    scalarLabelDomain phi a hphiA d n lam =
      SourceScalarLabelActionR5.scalarLabelAction F L p psi phi Q hphi hQ d hd n c lam ↔
    scalarLabelDomain theta a hthetaA m t nu =
      SourceScalarLabelActionR5.scalarLabelAction B L p psi theta T htheta hT m hm t b nu := by
  rw [← (pointLabel_injective L phi d n).eq_iff,
    ← (pointLabel_injective L theta m t).eq_iff]
  rw [domain_points_eq L phi theta a hphiA hthetaA d n m t lam nu he,
    SourceScalarClosurePointsR6.scalar_points_eq F L p psi phi Q hphi hQ d hd n B theta T htheta hT m hm t lam nu he c b hcb]

end Feit.SourceScalarDomainReturnPointsR6
