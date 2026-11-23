import Feit.TypeAProjectiveDiagonalEmbeddingR8
import Feit.ClassicalBlockRationalDLInterfaceR7

/-! The actual old-domain paired torus chart on projective diagonal
points. Fixed diagonal points map into the SAME dual torus of the SAME
BlockDatum, retaining its chosen dual conjugator and lower-Levi condition.
No published source, dual-character evaluation or exhaustive claim is used. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOldTorusChartsR9
open Matrix ClassicalBlockRationalDLInterfaceR7 ProjectiveDiagonalCentralizerR6
open TypeADiagonalTorusRepresentationR8 TypeAProjectiveDiagonalEmbeddingR8
open GeneralLinearWeightCentralizerR6 LangFixedTransporterR3 FiniteFieldFixedMatricesR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
variable (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)

def chart : ProjectiveDiagonal (Fin D.n) Lˣ→*PGL L D.n :=
  (MulAut.conj (ProjGenLinGroup.mk T.dualConjugator)).toMonoidHom.comp
    (embedding (Fin D.n) L)

theorem chart_injective : Function.Injective (chart F L D lower T) :=
  (MulAut.conj (ProjGenLinGroup.mk T.dualConjugator)).injective.comp
    (embedding_injective (Fin D.n) L)

@[simp] theorem chart_mk (u : Fin D.n→Lˣ) :
    chart F L D lower T (QuotientGroup.mk' (commonScalar (Fin D.n) Lˣ).range u)=
      ProjGenLinGroup.mk (T.dualConjugator*diagonalUnit L (Fin D.n) u*T.dualConjugator⁻¹) := by
  change ProjGenLinGroup.mk T.dualConjugator*
    embedding (Fin D.n) L (QuotientGroup.mk' _ u)*(ProjGenLinGroup.mk T.dualConjugator)⁻¹=_
  rw [embedding_mk,map_mul,map_mul,map_inv]

def diagonalAction : MulAut (ProjectiveDiagonal (Fin D.n) Lˣ) :=
  quotientAction (Fin D.n) L T.permutation.symm
    (ScalarLabelOptionalFieldR7.unitAction L D.graph (qFrobeniusEquiv F L))

theorem chart_frobenius (t : ProjectiveDiagonal (Fin D.n) Lˣ) :
    D.projective (chart F L D lower T t)=
      chart F L D lower T (diagonalAction F L D lower T t) := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar (Fin D.n) Lˣ).range t
  rw [chart_mk,D.projective_square,T.dual_equation]
  change _=chart F L D lower T
    (quotientAction (Fin D.n) L T.permutation.symm
      (ScalarLabelOptionalFieldR7.unitAction L D.graph (qFrobeniusEquiv F L))
        (QuotientGroup.mk' (commonScalar (Fin D.n) Lˣ).range u))
  rw [quotientAction_mk,chart_mk]
  have he : diagonalFrobenius F L D.n T.permutation.symm D.graph u=
      tupleAction (Fin D.n) L T.permutation.symm
        (ScalarLabelOptionalFieldR7.unitAction L D.graph (qFrobeniusEquiv F L)) u := by
    funext i
    cases D.graph <;> rfl
  rw [he]

theorem diagonal_mem_centralizer (w : Fin D.n→ℤ) (u : Fin D.n→Lˣ) :
    diagonalUnit L (Fin D.n) u∈centralizer (Fin D.n) w L := by
  apply (mem_centralizer (Fin D.n) w L _).mpr
  intro i j h
  have hij : i≠j := by intro he; exact h (congrArg w he)
  simp [diagonalUnit,Matrix.diagonal_apply,hij]

theorem chart_torus_mem (t : ProjectiveDiagonal (Fin D.n) Lˣ) :
    chart F L D lower T t∈(torusConjugate L D.n T.dualConjugator).map ProjGenLinGroup.mk := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar (Fin D.n) Lˣ).range t
  rw [chart_mk]
  refine ⟨_,?_,rfl⟩
  exact ⟨diagonalUnit L (Fin D.n) u,
    diagonal_mem_centralizer F L D (fun i=>(i.val:ℤ)) u,rfl⟩

theorem chart_lower_mem (hlower : lower=true) (t : ProjectiveDiagonal (Fin D.n) Lˣ) :
    chart F L D lower T t∈(centralizer (Fin D.n) D.weight L).map ProjGenLinGroup.mk := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar (Fin D.n) Lˣ).range t
  rw [chart_mk]
  refine ⟨_,?_,rfl⟩
  exact (centralizer (Fin D.n) D.weight L).mul_mem
    ((centralizer (Fin D.n) D.weight L).mul_mem (T.lower_dual hlower)
      (diagonal_mem_centralizer F L D D.weight u))
    ((centralizer (Fin D.n) D.weight L).inv_mem (T.lower_dual hlower))

theorem chart_rational_mem (t : ProjectiveDiagonal (Fin D.n) Lˣ)
    (ht : diagonalAction F L D lower T t=t) :
    chart F L D lower T t∈rationalDual F L D lower := by
  have hf : D.projective (chart F L D lower T t)=chart F L D lower T t := by
    rw [chart_frobenius,ht]
  cases lower
  · exact hf
  · exact ⟨hf,chart_lower_mem F L D true T rfl t⟩

def fixedPoint : fixedSubgroup (diagonalAction F L D lower T)→*
    dualTorusPoints F L D lower T where
  toFun t := ⟨⟨chart F L D lower T t.val,chart_rational_mem F L D lower T t.val t.property⟩,
    chart_torus_mem F L D lower T t.val⟩
  map_one' := Subtype.ext (Subtype.ext (map_one (chart F L D lower T)))
  map_mul' t u := Subtype.ext (Subtype.ext (map_mul (chart F L D lower T) t.val u.val))

@[simp] theorem fixedPoint_value (t : fixedSubgroup (diagonalAction F L D lower T)) :
    (fixedPoint F L D lower T t).val.val=chart F L D lower T t.val := rfl

theorem fixedPoint_injective : Function.Injective (fixedPoint F L D lower T) := by
  intro t u h
  apply Subtype.ext
  apply chart_injective F L D lower T
  exact congrArg (fun s : dualTorusPoints F L D lower T=>s.val.val) h

end Feit.TypeAOldTorusChartsR9
