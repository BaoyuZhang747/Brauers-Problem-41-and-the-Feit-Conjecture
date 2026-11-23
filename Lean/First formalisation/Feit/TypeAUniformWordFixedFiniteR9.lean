import Feit.TypeAFiniteBasePolynomialFixedR9
import Feit.TypeAFiniteFramedWordPeriodR9
import Feit.TypeACorrectedWordPointsR9

/-! Finite fixed groups for the actual uniform bare and finite-framed product
point automorphisms. The positive periods and point squares are constructed
from the SAME matrix family; no period, square or finite-group premise is added. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAUniformWordFixedFiniteR9
open Matrix LangFixedTransporterR3
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (J I : Type) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (hk : 0<k)
  (s : Equiv.Perm J) (b : J → Bool) (e : J → Equiv.Perm I)

include F hk in
theorem bare_primal_finite : Finite (fixedSubgroup
    (TypeACorrectedWordPointsR9.primalAut J I L p s (fun _=>k) b e (fun _=>1))) := by
  obtain ⟨m,t,hm,ht,hpoly⟩ :=
    BareCyclicGLPolynomialPeriodR9.exists_positive_power J I L p k hk s b e
  apply TypeAFiniteBasePolynomialFixedR9.primal_finite F L p J I _
    (BareCyclicGLPolynomialPeriodR9.bare J I L p k s b e L) _ m t ht (hpoly L)
  intro g
  change TypeACorrectedWordPointsR9.primalAut J I L p s (fun _=>k) b e (fun _=>1) g =
    (fun j=>TypeATorusForwardConjugationR8.matrixWord L I p k (b j) (e j) L (g (s j)))
  simpa only [one_mul,mul_one,inv_one] using
    TypeACorrectedWordPointsR9.primal_square J I L p s (fun _=>k) b e (fun _=>1) g

include F hk in
theorem bare_dual_finite : Finite (fixedSubgroup
    (TypeACorrectedWordPointsR9.dualAut J I L p s (fun _=>k) b e (fun _=>1))) := by
  obtain ⟨m,t,hm,ht,hpoly⟩ :=
    BareCyclicGLPolynomialPeriodR9.exists_positive_power J I L p k hk s b e
  apply TypeAFiniteBasePolynomialFixedR9.dual_finite F L p J I _
    (BareCyclicGLPolynomialPeriodR9.bare J I L p k s b e L) _ m t ht (hpoly L)
  intro g
  simpa only [one_mul,mul_one,inv_one,BareCyclicGLPolynomialPeriodR9.bare] using
    TypeACorrectedWordPointsR9.dual_square J I L p s (fun _=>k) b e (fun _=>1) g

/-- The literal self-base-change used by the all-A polynomial family. -/
def framedInner (H : J → GeneralLinearGroup I L) (j : J) : GeneralLinearGroup I L :=
  GeneralLinearGroup.map (algebraMap L L)
    (TypeAFramePolynomialConjugationR9.inner J I L p (fun _=>k) b e s H j)

include F hk in
theorem framed_primal_finite (H : J → GeneralLinearGroup I L) : Finite (fixedSubgroup
    (TypeACorrectedWordPointsR9.primalAut J I L p s (fun _=>k) b e
      (framedInner L J I p k s b e H))) := by
  obtain ⟨m,t,hm,ht,hpoly⟩ :=
    TypeAFiniteFramedWordPeriodR9.exists_positive_power F L J I p k hk s b e H
  apply TypeAFiniteBasePolynomialFixedR9.primal_finite F L p J I _
    (TypeAFramePolynomialConjugationR9.polynomial J I L p (fun _=>k) b e s H L)
    _ m t ht (hpoly L)
  intro g
  exact TypeACorrectedWordPointsR9.primal_square J I L p s (fun _=>k) b e
    (framedInner L J I p k s b e H) g

include F hk in
theorem framed_dual_finite (H : J → GeneralLinearGroup I L) : Finite (fixedSubgroup
    (TypeACorrectedWordPointsR9.dualAut J I L p s (fun _=>k) b e
      (framedInner L J I p k s b e H))) := by
  obtain ⟨m,t,hm,ht,hpoly⟩ :=
    TypeAFiniteFramedWordPeriodR9.exists_positive_power F L J I p k hk s b e H
  apply TypeAFiniteBasePolynomialFixedR9.dual_finite F L p J I _
    (TypeAFramePolynomialConjugationR9.polynomial J I L p (fun _=>k) b e s H L)
    _ m t ht (hpoly L)
  intro g
  exact TypeACorrectedWordPointsR9.dual_square J I L p s (fun _=>k) b e
    (framedInner L J I p k s b e H) g

end Feit.TypeAUniformWordFixedFiniteR9
