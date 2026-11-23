import Feit.ProjectiveRawWordMultiplicityR8
import Feit.SourceLinearFlexibleDualR7

/-! Literal rational projective conjugacy of the SAME reflected source
matrix implies the whole-word affine multiplicity identity. No Green rho,
source U/E2, series input, weight invariance or lower containment is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearProjectiveWordWeightsR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open ProjectiveDiagonalCentralizerR6 ProjectiveDiagonalMultiplicityR8
open WeightCentralizerFrobeniusPowerR6 FiniteFieldFixedMatricesR3
open ProjectiveMatrixFrobeniusR7 ProjectiveRawWordMultiplicityR8
open SourceLinearFlexibleDualR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
local notation "a" => SourceLinearFixedReindexR6.indexEquiv F L d n lam
local notation "e" => SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam

theorem dual_multiplicity (r : Equiv.Perm (Fin n)) (y : Lˣ) :
    multiplicity L (Fin n) (eigenvalue L (scalarFrobenius F L) d n lam ∘ (a).symm ∘ r.symm) y=
      weight L (scalarFrobenius F L) d n lam y := by
  change multiplicity L (Fin n) ((eigenvalue L (scalarFrobenius F L) d n lam ∘ (a).symm) ∘ r.symm) y=_
  rw [multiplicity_reindex,multiplicity_reindex,ScalarLabelProjectiveCentralizerR6.multiplicity_eq]

theorem inverse_conjugacy_weights (hn : 0<n) (r : Equiv.Perm (Fin n))
    (hr : r*(SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)*r⁻¹=
      (SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam)⁻¹)
    (b : Bool) (sigma : L≃+*L) (x : ProjGenLinGroup (Fin n) L)
    (hx : action (Fin n) L (e).symm false (qFrobeniusEquiv F L) x=x)
    (he : x*parameter F L d n lam r*x⁻¹=
      (raw (Fin n) L b sigma).symm (parameter F L d n lam r)) :
    ∃c : fixedTorus (scalarFrobenius F L) 1,
      ∀y,weight L (scalarFrobenius F L) d n lam (c.val*ScalarLabelOptionalFieldR7.unitAction L b sigma y)=
        weight L (scalarFrobenius F L) d n lam y := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hs := dual_fixed F L d n lam r hr
  rw [dual_diagonal] at hs
  have he' : x*ProjGenLinGroup.mk (diagonalUnit L (Fin n)
      (eigenvalue L (scalarFrobenius F L) d n lam ∘ (a).symm ∘ r.symm))*x⁻¹=
      (raw (Fin n) L b sigma).symm (ProjGenLinGroup.mk (diagonalUnit L (Fin n)
        (eigenvalue L (scalarFrobenius F L) d n lam ∘ (a).symm ∘ r.symm))) := by
    simpa only [parameter,dual_diagonal] using he
  obtain ⟨c,hc,hm⟩ := multiplicity_of_inverse_conjugacy (Fin n) L F (e).symm false
    (eigenvalue L (scalarFrobenius F L) d n lam ∘ (a).symm ∘ r.symm) b sigma hs x hx he'
  refine ⟨⟨c,?_⟩,?_⟩
  · change (scalarFrobenius F L)^[1] c=c
    simpa only [Function.iterate_one, WeightCentralizerFixedDeterminantR7.scalarAction, StandardMatrixFixedDeterminantR6.scalarCoefficients, Bool.false_eq_true, ite_false, scalarFrobenius] using hc
  · intro y
    simpa only [dual_multiplicity] using hm y

end Feit.SourceLinearProjectiveWordWeightsR8
