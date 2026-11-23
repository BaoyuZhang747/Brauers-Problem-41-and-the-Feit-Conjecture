import Feit.TypeAOldTorusChartsR9
import Feit.ClassicalDiagonalTorusCoordinatesR7

/-! Every point in the actual old-domain dual torus has coordinates in its
SAME chosen projective diagonal chart. Rational fixedness descends through
the injective chart; no recognition of arbitrary stable tori is assumed. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOldTorusChartExhaustionR9
open Matrix ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6
open TypeADiagonalTorusRepresentationR8 TypeAProjectiveDiagonalEmbeddingR8
open TypeAOldTorusChartsR9 LangFixedTransporterR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)

theorem exists_coordinates (s : dualTorusPoints F L D lower T) :
    ∃t : ProjectiveDiagonal (Fin D.n) Lˣ,
      chart F L D lower T t=s.val.val ∧ diagonalAction F L D lower T t=t := by
  have hs : s.val.val∈(torusConjugate L D.n T.dualConjugator).map ProjGenLinGroup.mk :=
    s.property
  obtain ⟨g,hg,hgs⟩ := hs
  obtain ⟨v,hv,hvg⟩ := hg
  obtain ⟨u,hu⟩ := ClassicalDiagonalTorusCoordinatesR7.exists_diagonal L D.n v hv
  let t : ProjectiveDiagonal (Fin D.n) Lˣ :=
    QuotientGroup.mk' (commonScalar (Fin D.n) Lˣ).range u
  have hc : chart F L D lower T t=s.val.val := by
    change chart F L D lower T (QuotientGroup.mk' _ u)=s.val.val
    rw [chart_mk,←hu]
    change T.dualConjugator*v*T.dualConjugator⁻¹=g at hvg
    rw [hvg]
    exact hgs
  have hf : D.projective s.val.val=s.val.val := by
    have hp := s.val.property
    cases lower
    · exact hp
    · exact hp.1
  refine ⟨t,hc,chart_injective F L D lower T ?_⟩
  rw [←chart_frobenius,hc,hf]

theorem fixedPoint_surjective : Function.Surjective (fixedPoint F L D lower T) := by
  intro s
  obtain ⟨t,hc,ht⟩ := exists_coordinates F L D lower T s
  refine ⟨⟨t,ht⟩,Subtype.ext (Subtype.ext ?_)⟩
  exact hc

def fixedPointEquiv : fixedSubgroup (diagonalAction F L D lower T) ≃*
    dualTorusPoints F L D lower T :=
  MulEquiv.ofBijective (fixedPoint F L D lower T)
    ⟨fixedPoint_injective F L D lower T,fixedPoint_surjective F L D lower T⟩

end Feit.TypeAOldTorusChartExhaustionR9
