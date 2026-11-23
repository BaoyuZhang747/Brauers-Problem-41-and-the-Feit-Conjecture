import Feit.ConjugateWeightAdjointR7
import Feit.SourceUnitaryRationalAlgebraR7
import Feit.QuadraticScalarFrobeniusR6

/-! The SAME original inverse-q Lang matrix makes the literal rational
K-subalgebra stable under the ORIGINAL quadratic sigma transpose. The
one-step weight-fiber permutation and same embedding e discharge every
comparison; no matrix-descent or extra Hermitian stability input is used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRationalAdjointR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFixedReindexR6 SourceUnitaryLangDescentR6
open SourceUnitaryRationalAlgebraR7 ConjugateWeightMatrixAlgebraR7
open FiniteFieldFixedMatricesR3 QuadraticFiniteFieldTraceOneR2

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (hn : 0<n) (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)

local notation "J" => Index L (inverseFrobenius F L) d n lam

theorem conjugate_adjoint (w : J→ℤ)
    (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
    (X : Matrix (Fin n) (Fin n) L)
    (hX : X∈conjugateAlgebra L (Fin n) (standardWeights F L d n lam w)
      (solution F L d n lam hn hLang)) :
    (X.map (qFrobeniusEquiv F L)).transpose∈
      conjugateAlgebra L (Fin n) (standardWeights F L d n lam w)
        (solution F L d n lam hn hLang) := by
  apply ConjugateWeightAdjointR7.adjoint_mem L (Fin n)
    (standardWeights F L d n lam w) (solution F L d n lam hn hLang)
    (qFrobeniusEquiv F L) (SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam)
    (SourceStandardFrobeniusIndexR7.Unitary.standardWeights_fibers F L d n lam w hw)
    _ X hX
  exact (StandardUnitaryFixedPointsR6.standardF_apply F L n _).symm.trans
    (SourceStandardFrobeniusIndexR7.Unitary.solution_standardF F L d n lam hn hLang)

theorem algebra_adjoint (w : J→ℤ)
    (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
    (X : Matrix (Fin n) (Fin n) K) (hX : X∈algebra F L d n lam hn hLang K e w) :
    (X.map (sigma F K hquad)).transpose∈algebra F L d n lam hn hLang K e w := by
  rw [mem_algebra] at hX ⊢
  have he : ((X.map (sigma F K hquad)).transpose).map e=
      ((X.map e).map (qFrobeniusEquiv F L)).transpose := by
    ext i j
    exact QuadraticScalarFrobeniusR6.embedded_sigma F K L hquad e (X j i)
  rw [he]
  exact conjugate_adjoint F L d n lam hn hLang w hw (X.map e) hX

theorem algebra_adjoint_iff (w : J→ℤ)
    (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
      w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i=w j)
    (X : Matrix (Fin n) (Fin n) K) :
    (X.map (sigma F K hquad)).transpose∈algebra F L d n lam hn hLang K e w ↔
      X∈algebra F L d n lam hn hLang K e w := by
  constructor
  · intro hX
    have hh := algebra_adjoint F L d n lam hn hLang K hquad e w hw
      ((X.map (sigma F K hquad)).transpose) hX
    have he : (((X.map (sigma F K hquad)).transpose).map (sigma F K hquad)).transpose=X := by
      ext i j
      exact sigma_involutive F K hquad (X i j)
    rw [he] at hh
    exact hh
  · exact algebra_adjoint F L d n lam hn hLang K hquad e w hw X

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=
    ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) d n lam x)

theorem source_algebra_adjoint (X : Matrix (Fin n) (Fin n) K)
    (hX : X∈algebra F L d n lam hn hLang K e
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph)) :
    (X.map (sigma F K hquad)).transpose∈algebra F L d n lam hn hLang K e
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) :=
  algebra_adjoint F L d n lam hn hLang K hquad e _
    (SourceUnitaryFrobeniusCentralizerR6.weight_fibers F L d n lam z.val hgraph) X hX

theorem source_algebra_adjoint_iff (X : Matrix (Fin n) (Fin n) K) :
    (X.map (sigma F K hquad)).transpose∈algebra F L d n lam hn hLang K e
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) ↔
    X∈algebra F L d n lam hn hLang K e
      (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) d n lam z.val hgraph) :=
  algebra_adjoint_iff F L d n lam hn hLang K hquad e _
    (SourceUnitaryFrobeniusCentralizerR6.weight_fibers F L d n lam z.val hgraph) X

end Feit.SourceUnitaryRationalAdjointR7
