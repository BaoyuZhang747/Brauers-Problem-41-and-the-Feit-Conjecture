import Feit.SourceUnitaryLowerFGraphR7
import Feit.QuadraticUnitaryOriginalEquivalenceR7

/-! The all-F-algebra corrected graph is the ORIGINAL finite GU/SU graph
action under the actual standard-point equivalences. The same original
embedding, inner matrix and Lang choice are retained. No descent premise
is needed for these ambient action squares. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryLowerFGraphOriginalR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelWeightedSupportR6
open SourceUnitaryLowerFGraphR7 QuadraticUnitaryOriginalPointsR7
open QuadraticUnitaryOriginalEquivalenceR7
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=weight L (inverseFrobenius F L) d n lam x)
  (A : Type) [CommRing A] [Algebra F A]

theorem original_graph (g : standardGU F K hquad n) :
    ambientGraph F L d n lam hn hLang K hquad e z hgraph A (baseChangeGU F K hquad n A g)=
      baseChangeGU F K hquad n A
        (SourceUnitaryRationalGraphSubgroupR6.graphAction F L d n lam hn hLang K hquad e z hgraph g) := by
  rw [SourceUnitaryPreferredActionsR7.graph_recognition]
  change baseChangeGU F K hquad n A _*
    QuadraticUnitaryGraphCoordinatesR7.action (Fin n) F K hquad A (baseChangeGU F K hquad n A g)*
      (baseChangeGU F K hquad n A _)⁻¹=
    baseChangeGU F K hquad n A
      (SourceUnitaryPreferredActionsR7.graphInner F L d n lam hn hLang K hquad e z hgraph*
        StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n g*
          (SourceUnitaryPreferredActionsR7.graphInner F L d n lam hn hLang K hquad e z hgraph)⁻¹)
  rw [map_mul,map_mul,map_inv,QuadraticUnitaryGraphCoordinatesR7.original_graph_square]

theorem original_special_graph (g : standardSU F K hquad n) :
    ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph A (baseChangeSU F K hquad n A g)=
      baseChangeSU F K hquad n A
        (SourceUnitaryRationalSpecialActionsR6.graphSpecial F L d n lam hn hLang K hquad e z hgraph g) := by
  apply Subtype.ext
  rw [ambientSpecialGraph_val]
  have hh := original_graph F L d n lam hn hLang K hquad e z hgraph A (toGU F K hquad n g)
  rw [←SourceUnitaryRationalSpecialActionsR6.graphSpecial_toGU] at hh
  exact hh

theorem original_F_point (g : standardGU F K hquad n) :
    ambientGraph F L d n lam hn hLang K hquad e z hgraph F (equivGU F K hquad n g)=
      equivGU F K hquad n
        (SourceUnitaryRationalGraphSubgroupR6.graphAction F L d n lam hn hLang K hquad e z hgraph g) := by
  simp only [equivGU_apply]
  exact original_graph F L d n lam hn hLang K hquad e z hgraph F g

theorem original_special_F_point (g : standardSU F K hquad n) :
    ambientSpecialGraph F L d n lam hn hLang K hquad e z hgraph F (equivSU F K hquad n g)=
      equivSU F K hquad n
        (SourceUnitaryRationalSpecialActionsR6.graphSpecial F L d n lam hn hLang K hquad e z hgraph g) := by
  simp only [equivSU_apply]
  exact original_special_graph F L d n lam hn hLang K hquad e z hgraph F g

end Feit.SourceUnitaryLowerFGraphOriginalR7
