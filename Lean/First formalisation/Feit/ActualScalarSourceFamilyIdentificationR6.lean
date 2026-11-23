import Feit.ActualScalarStaircaseClassificationR6
import Feit.OrdinaryUniformActualLabelsR6

/-! Identify the classified original scalar labels with the exact previously
constructed uniform/unequal source labels, at the same common torus and psi.
This is equality of actual labels, not a geometric character assertion. -/

noncomputable section
open scoped Classical
namespace Feit.ActualScalarSourceFamilyIdentificationR6
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelPointExtensionR6 StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (phi : MulAut Lˣ) (k : ℕ) [NeZero k] (c : Lˣ)

theorem uniform_labels (hkp : k.Coprime p) (a : ℕ) (ha : 0<a)
    (hstable : Stable phi k c)
    [Finite (fixedTorus phi (OrdinaryUniformTorusLabelR6.rank k a).factorial)]
    (lam : ScalarLabels L phi (OrdinaryUniformTorusLabelR6.rank k a).factorial
      (OrdinaryUniformTorusLabelR6.rank k a))
    (hlabel : pointLabel L phi _ _ lam=fun x => if x ∈ coset k c then staircase a else ⊥) :
    lam=OrdinaryUniformTorusLabelR6.labels phi k c hstable a F p psi hkp ha := by
  apply Subtype.ext
  funext o
  rw [← pointLabel_orbit L phi _ _ lam o,congrFun hlabel o.val.out.val]
  exact (OrdinaryUniformTorusLabelR6.labels_apply phi k c hstable a F p psi hkp ha
    o o.val.out (Quotient.out_eq o.val)).symm

theorem unequal_labels (h2kp : (2*k).Coprime p) (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hstable : Stable phi k c)
    [Finite (fixedTorus phi (FiniteSourceTwoColourTorusR6.rank k a b).factorial)]
    (lam : ScalarLabels L phi (FiniteSourceTwoColourTorusR6.rank k a b).factorial
      (FiniteSourceTwoColourTorusR6.rank k a b))
    (hlabel : pointLabel L phi _ _ lam=FiniteSourceTwoColourTorusR6.scalarColour k c a b) :
    lam=FiniteSourceTwoColourTorusR6.labels phi k c hstable F p psi h2kp a b ha hb := by
  apply Subtype.ext
  funext o
  rw [← pointLabel_orbit L phi _ _ lam o,congrFun hlabel o.val.out.val]
  exact (FiniteSourceTwoColourTorusR6.labels_apply phi k c hstable F p psi h2kp a b ha hb
    o o.val.out (Quotient.out_eq o.val)).symm

end Feit.ActualScalarSourceFamilyIdentificationR6
