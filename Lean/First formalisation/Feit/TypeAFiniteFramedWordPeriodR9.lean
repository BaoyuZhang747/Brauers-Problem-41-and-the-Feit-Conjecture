import Feit.BareCyclicGLPolynomialPeriodR9
import Feit.TypeAFramePolynomialPeriodR9
import Feit.TypeAFramePolynomialConjugationR9

/-! A concrete finite-frame family has a uniform positive polynomial Frobenius
power on actual GL matrices over every coefficient algebra. All ingredients
are constructed; no positive-power, frame-period or square premise is added. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAFiniteFramedWordPeriodR9
open Matrix
variable (F L J I : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) (hk : 0<k)
  (s : Equiv.Perm J) (b : J → Bool) (e : J → Equiv.Perm I)
  (H : J → GeneralLinearGroup I L)

include F hk in
/-- The positive guard is proved for the literal normalized matrix family. -/
theorem exists_positive_power :
    ∃m t : ℕ, 0<m ∧ 0<t ∧ ∀(A : Type) [CommRing A] [Algebra L A]
      (g : J → GeneralLinearGroup I A),
      (TypeAFramePolynomialConjugationR9.polynomial J I L p (fun _=>k) b e s H A)^[m] g=
        fun j => GeneralLinearGroup.map
          (SpecialLinearPolynomialActionsR8.scalarPower L p t A) (g j) := by
  obtain ⟨m,t,hm,ht,hbare⟩ :=
    BareCyclicGLPolynomialPeriodR9.exists_positive_power J I L p k hk s b e
  apply TypeAFramePolynomialPeriodR9.exists_positive_power J I L p F H
    (fun A _ _ => BareCyclicGLPolynomialPeriodR9.bare J I L p k s b e A)
    (fun A _ _ => TypeAFramePolynomialConjugationR9.polynomial J I L p (fun _=>k) b e s H A)
    m t hm ht hbare
  intro A _ _ g
  exact TypeAFramePolynomialConjugationR9.conjugation_square J I L p (fun _=>k) b e s H A g

end Feit.TypeAFiniteFramedWordPeriodR9
