import Feit.SourceLinearProjectiveWordWeightsR8
import Feit.SourceLinearOrbitSimultaneousDualR7
import Feit.SourceLinearSimultaneousDualR7

/-! The actual ONE chosen simultaneous original parameter satisfies whole
word multiplicity invariance whenever its rational inverse-dual raw-word
conjugacy holds. ALL-ORBIT and ALL-PAIR choices remain exactly distinct. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearSimultaneousWordWeightsR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 FiniteFieldFixedMatricesR3
open ProjectiveMatrixFrobeniusR7 ProjectiveRawWordMultiplicityR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
local notation "e" => SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam

theorem orbit_weights (b : Bool) (sigma : L≃+*L)
    (x : ProjGenLinGroup (Fin n) L)
    (hx : action (Fin n) L (e).symm false (qFrobeniusEquiv F L) x=x)
    (he : x*(show ProjGenLinGroup (Fin n) L from (SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p d n lam hn).val)*x⁻¹=(raw (Fin n) L b sigma).symm (show ProjGenLinGroup (Fin n) L from (SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p d n lam hn).val)) :
    ∃c : fixedTorus (scalarFrobenius F L) 1,
      ∀y,weight L (scalarFrobenius F L) d n lam (c.val*ScalarLabelOptionalFieldR7.unitAction L b sigma y)=
        weight L (scalarFrobenius F L) d n lam y := by
  exact SourceLinearProjectiveWordWeightsR8.inverse_conjugacy_weights F L d n lam hn
    (SourceLinearOrbitSimultaneousDualR7.reversal F L p d n lam) (SourceLinearOrbitSimultaneousDualR7.reversal_conjugates F L p d n lam) b sigma x hx he

theorem mixed_weights (z : fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x) (b : Bool) (sigma : L≃+*L)
    (x : ProjGenLinGroup (Fin n) L)
    (hx : action (Fin n) L (e).symm false (qFrobeniusEquiv F L) x=x)
    (he : x*(show ProjGenLinGroup (Fin n) L from (SourceLinearSimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn).val)*x⁻¹=(raw (Fin n) L b sigma).symm (show ProjGenLinGroup (Fin n) L from (SourceLinearSimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn).val)) :
    ∃c : fixedTorus (scalarFrobenius F L) 1,
      ∀y,weight L (scalarFrobenius F L) d n lam (c.val*ScalarLabelOptionalFieldR7.unitAction L b sigma y)=
        weight L (scalarFrobenius F L) d n lam y := by
  exact SourceLinearProjectiveWordWeightsR8.inverse_conjugacy_weights F L d n lam hn
    (SourceLinearSimultaneousDualR7.reversal F L p d n lam z hgraph) (SourceLinearSimultaneousDualR7.reversal_conjugates F L p d n lam z hgraph) b sigma x hx he

end Feit.SourceLinearSimultaneousWordWeightsR8
