import Feit.SourceUnitaryProjectiveWordWeightsR8
import Feit.SourceUnitaryOrbitSimultaneousDualR7
import Feit.SourceUnitarySimultaneousDualR7

/-! The actual ONE chosen simultaneous original parameter satisfies whole
word multiplicity invariance whenever its rational inverse-dual raw-word
conjugacy holds. ALL-ORBIT and ALL-PAIR choices remain exactly distinct. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitarySimultaneousWordWeightsR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 FiniteFieldFixedMatricesR3
open ProjectiveMatrixFrobeniusR7 ProjectiveRawWordMultiplicityR8
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
local notation "e" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam

theorem orbit_weights (b : Bool) (sigma : L≃+*L)
    (x : ProjGenLinGroup (Fin n) L)
    (hx : action (Fin n) L (e).symm true (qFrobeniusEquiv F L) x=x)
    (he : x*(show ProjGenLinGroup (Fin n) L from (SourceUnitaryOrbitSimultaneousDualR7.lowerParameter F L p d n lam hn).val)*x⁻¹=(raw (Fin n) L b sigma).symm (show ProjGenLinGroup (Fin n) L from (SourceUnitaryOrbitSimultaneousDualR7.lowerParameter F L p d n lam hn).val)) :
    ∃c : fixedTorus (inverseFrobenius F L) 1,
      ∀y,weight L (inverseFrobenius F L) d n lam (c.val*ScalarLabelOptionalFieldR7.unitAction L b sigma y)=
        weight L (inverseFrobenius F L) d n lam y := by
  exact SourceUnitaryProjectiveWordWeightsR8.inverse_conjugacy_weights F L d n lam hn
    (SourceUnitaryOrbitSimultaneousDualR7.reversal F L p d n lam) (SourceUnitaryOrbitSimultaneousDualR7.reversal_conjugates F L p d n lam) b sigma x hx he

theorem mixed_weights (z : fixedTorus (inverseFrobenius F L) 1)
    (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x) (b : Bool) (sigma : L≃+*L)
    (x : ProjGenLinGroup (Fin n) L)
    (hx : action (Fin n) L (e).symm true (qFrobeniusEquiv F L) x=x)
    (he : x*(show ProjGenLinGroup (Fin n) L from (SourceUnitarySimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn).val)*x⁻¹=(raw (Fin n) L b sigma).symm (show ProjGenLinGroup (Fin n) L from (SourceUnitarySimultaneousDualR7.lowerParameter F L p d n lam z hgraph hn).val)) :
    ∃c : fixedTorus (inverseFrobenius F L) 1,
      ∀y,weight L (inverseFrobenius F L) d n lam (c.val*ScalarLabelOptionalFieldR7.unitAction L b sigma y)=
        weight L (inverseFrobenius F L) d n lam y := by
  exact SourceUnitaryProjectiveWordWeightsR8.inverse_conjugacy_weights F L d n lam hn
    (SourceUnitarySimultaneousDualR7.reversal F L p d n lam z hgraph) (SourceUnitarySimultaneousDualR7.reversal_conjugates F L p d n lam z hgraph) b sigma x hx he

end Feit.SourceUnitarySimultaneousWordWeightsR8
