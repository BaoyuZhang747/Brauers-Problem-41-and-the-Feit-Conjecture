import Feit.StandardLinearFixedPointsR6
import Feit.StandardUnitaryFixedPointsR6
import Feit.SemidirectFrobeniusRootR7

/-! Recognition of the SAME determinant-one rational matrix in the original
finite SL or SU, preserving its full semidirect conjugacy equation. The
quadratic embedding is retained literally; no choice of another closure. -/
noncomputable section
namespace Feit.FiniteSpecialConjugatorRecognitionR7
open Matrix FiniteFieldFixedMatricesR3 FiniteClassicalLangStatementR6
open SemidirectFrobeniusRootR7 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

theorem linear_recognize (u : SpecialLinearGroup (Fin n) L)
    (hu : linearFrobenius F L n (SpecialLinearGroup.toGL u)=SpecialLinearGroup.toGL u) :
    ∃ v : SpecialLinearGroup (Fin n) F,
      unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)=SpecialLinearGroup.toGL u := by
  let t : StandardLinearFixedPointsR6.fixedSL F L n :=
    ⟨SpecialLinearGroup.toGL u,(StandardLinearFixedPointsR6.mem_fixedSL F L n _).mpr
      ⟨hu,u.property⟩⟩
  obtain ⟨v,hv⟩ := (StandardLinearFixedPointsR6.specialEquiv F L n).surjective t
  exact ⟨v,congrArg Subtype.val hv⟩

theorem linear_conjugacy (f₀ : MulAut (GeneralLinearGroup (Fin n) L))
    (x : GeneralLinearGroup (Fin n) L) (u : SpecialLinearGroup (Fin n) L)
    (hu : linearFrobenius F L n (SpecialLinearGroup.toGL u)=SpecialLinearGroup.toGL u)
    (hc : element _ (SpecialLinearGroup.toGL u) 1*element _ 1 f₀*
      (element _ (SpecialLinearGroup.toGL u) 1)⁻¹=element _ x f₀) :
    ∃ v : SpecialLinearGroup (Fin n) F,
      unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)=SpecialLinearGroup.toGL u ∧
      element _ (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)) 1*element _ 1 f₀*
        (element _ (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)) 1)⁻¹=
          element _ x f₀ := by
  obtain ⟨v,hv⟩ := linear_recognize F L n u hu
  exact ⟨v,hv,by rw [hv];exact hc⟩

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)

theorem unitary_recognize (u : SpecialLinearGroup (Fin n) L)
    (hu : unitaryFrobenius F L n (SpecialLinearGroup.toGL u)=SpecialLinearGroup.toGL u) :
    ∃ v : standardSU F K hquad n,
      unitEmbedding e.toRingHom v.val=SpecialLinearGroup.toGL u := by
  have hu' : StandardUnitaryFixedPointsR6.standardF F L n (SpecialLinearGroup.toGL u)=
      SpecialLinearGroup.toGL u := by
    rw [StandardUnitaryFixedPointsR6.standardF_apply]
    exact hu
  let t : StandardUnitaryFixedPointsR6.fixedSU F L n :=
    ⟨SpecialLinearGroup.toGL u,(StandardUnitaryFixedPointsR6.mem_fixedSU F L n _).mpr
      ⟨hu',u.property⟩⟩
  obtain ⟨v,hv⟩ := (StandardUnitaryFixedPointsR6.specialEquiv F L n K hquad e).surjective t
  exact ⟨v,congrArg Subtype.val hv⟩

theorem unitary_conjugacy (f₀ : MulAut (GeneralLinearGroup (Fin n) L))
    (x : GeneralLinearGroup (Fin n) L) (u : SpecialLinearGroup (Fin n) L)
    (hu : unitaryFrobenius F L n (SpecialLinearGroup.toGL u)=SpecialLinearGroup.toGL u)
    (hc : element _ (SpecialLinearGroup.toGL u) 1*element _ 1 f₀*
      (element _ (SpecialLinearGroup.toGL u) 1)⁻¹=element _ x f₀) :
    ∃ v : standardSU F K hquad n,
      unitEmbedding e.toRingHom v.val=SpecialLinearGroup.toGL u ∧
      element _ (unitEmbedding e.toRingHom v.val) 1*element _ 1 f₀*
        (element _ (unitEmbedding e.toRingHom v.val) 1)⁻¹=element _ x f₀ := by
  obtain ⟨v,hv⟩ := unitary_recognize F L n K hquad e u hu
  exact ⟨v,hv,by rw [hv];exact hc⟩

end Feit.FiniteSpecialConjugatorRecognitionR7
