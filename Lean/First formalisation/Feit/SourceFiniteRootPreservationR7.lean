import Feit.SourceConjugatedRootPreservationR7
import Feit.SourceConjugateCentralizerFixedPointsR7
import Feit.StandardLinearFixedActionsR6
import Feit.StandardSpecialUnitaryAutomorphismsR3

/-! The same finite SL/SU v transports the actual original rational M to
one preserved by the preferred finite word. Matrix embedding and rational
membership squares are proved; no rationality of the LEFT correction is used. -/
noncomputable section
open scoped Classical
namespace Feit.SourceFiniteRootPreservationR7
open Matrix StandardUnitaryMatrixActionsR7 SemidirectFrobeniusRootR7
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 FiniteFieldFixedMatricesR3
open FiniteClassicalLangStatementR6 CenteredStandardSpecialUnitaryR3

namespace Linear
open SourceConjugateCentralizerLangR7.Linear
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n) (hLang : LinearStatement F L)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam
local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang

theorem preserves (sigma : L≃+*L) (tau : F≃+*F)
    (hsigma : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) (b : Bool)
    (y : SpecialLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b)
      (coordinate F L d n lam H (matrix L (scalarFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam H (matrix L (scalarFrobenius F L) d n lam))
    (l : image F L d n lam W H) (v : SpecialLinearGroup (Fin n) F)
    (hv : element _ (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)) 1*
      element _ 1 (matrixAction L (I:=Fin n) sigma b)*
      (element _ (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL v)) 1)⁻¹=
        element _ (l.val*SpecialLinearGroup.toGL y) (matrixAction L (I:=Fin n) sigma b))
    (g : SpecialLinearGroup (Fin n) F) :
    (if b then StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau
      else LinearCoefficientAutomorphismsR3.specialLinear tau) g∈
      (SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang W).comap (MulAut.conj v).toMonoidHom ↔
    g∈(SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang W).comap (MulAut.conj v).toMonoidHom := by
  let j : SpecialLinearGroup (Fin n) F →* GeneralLinearGroup (Fin n) L :=
    (unitEmbedding (algebraMap F L)).comp SpecialLinearGroup.toGL
  let a : MulAut (SpecialLinearGroup (Fin n) F) := if b then
    StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau
    else LinearCoefficientAutomorphismsR3.specialLinear tau
  have hword : ∀g,j (a g)=matrixAction L (I:=Fin n) sigma b (j g) := by
    intro g
    cases b
    · exact StandardLinearFixedActionsR6.specialEquiv_coefficients F L n tau sigma hsigma g
    · exact StandardLinearFixedActionsR6.specialEquiv_graph_coefficients F L n tau sigma hsigma g
  have hM : (image F L d n lam W H).comap j=
      SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang W := by
    ext g
    exact SourceConjugateCentralizerFixedPointsR7.Linear.original_special_mem F L d n lam W hn hLang g
  have hp := ConjugatedSubgroupRootR7.original_root_preserves (image F L d n lam W H) j
    (matrixAction L (I:=Fin n) sigma b) a hword v
    (SourceConjugatedRootPreservationR7.Linear.preserves F L d n lam H sigma b y z hs l (j v) hv) g
  rw [hM] at hp
  exact hp
end Linear

namespace Unitary
open SourceConjugateCentralizerLangR7.Unitary
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n) (hLang : UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)
local notation "W" => ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang

theorem preserves (sigma : L≃+*L) (tau : K≃+*K)
    (hsigma : ∀x,sigma (e x)=e (tau x)) (b : Bool)
    (y : SpecialLinearGroup (Fin n) L) (z : Lˣ)
    (hs : (MulAut.conj (SpecialLinearGroup.toGL y)*matrixAction L (I:=Fin n) sigma b)
      (coordinate F L d n lam H (matrix L (inverseFrobenius F L) d n lam))=
        GeneralLinearGroup.scalar _ z*coordinate F L d n lam H (matrix L (inverseFrobenius F L) d n lam))
    (l : image F L d n lam W H) (v : standardSU F K hquad n)
    (hv : element _ (unitEmbedding e.toRingHom v.val) 1*
      element _ 1 (matrixAction L (I:=Fin n) sigma b)*(element _ (unitEmbedding e.toRingHom v.val) 1)⁻¹=
        element _ (l.val*SpecialLinearGroup.toGL y) (matrixAction L (I:=Fin n) sigma b))
    (g : standardSU F K hquad n) :
    (if b then StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
      StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau
      else StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau) g∈
      (SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e W).comap (MulAut.conj v).toMonoidHom ↔
    g∈(SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e W).comap (MulAut.conj v).toMonoidHom := by
  let j : standardSU F K hquad n →* GeneralLinearGroup (Fin n) L :=
    (unitEmbedding e.toRingHom).comp (standardSU F K hquad n).subtype
  let a : MulAut (standardSU F K hquad n) := if b then
    StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n*
      StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau
    else StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau
  have hword : ∀g,j (a g)=matrixAction L (I:=Fin n) sigma b (j g) := by
    intro g
    cases b
    · apply Units.ext
      ext i t
      change e (tau (g.val.val i t))=sigma (e (g.val.val i t))
      exact (hsigma _).symm
    · change unitEmbedding e.toRingHom
        (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n
          (StandardSpecialUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n tau g)).val=_
      rw [StandardSpecialUnitaryAutomorphismsR3.graph_val]
      apply Units.ext
      ext i t
      change e (tau (g.val.inv t i))=sigma (e (g.val.inv t i))
      exact (hsigma _).symm
  have hM : (image F L d n lam W H).comap j=
      SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e W := by
    ext g
    exact SourceConjugateCentralizerFixedPointsR7.Unitary.original_special_mem F L d n lam W hn hLang K hquad e g
  have hp := ConjugatedSubgroupRootR7.original_root_preserves (image F L d n lam W H) j
    (matrixAction L (I:=Fin n) sigma b) a hword v
    (SourceConjugatedRootPreservationR7.Unitary.preserves F L d n lam H sigma b y z hs l (j v) hv) g
  rw [hM] at hp
  exact hp
end Unitary
end Feit.SourceFiniteRootPreservationR7
