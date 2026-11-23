import Feit.SourceUnitaryRationalProjectiveR6
import Feit.StandardUnitaryAbsoluteCommutantR6
import Feit.ScalarCommutantTransportR6
import Feit.BlockProjectorCommutantR6

/-! Rational properness follows from the absolute commutant of the actual
finite SU representation, transported through the SAME h and reindexing.
The all-pair source specialization retains the literal moved-orbit condition.
No algebraic-to-finite density implication, commutant premise, determinant
surjectivity or rational Levi recognition is assumed. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryRationalProperR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFixedReindexR6 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open ScalarLabelAllGraphWeightsR6 ScalarLabelWeightedSupportR6
open SourceUnitaryRationalSubgroupR6 SourceUnitaryRationalGraphSubgroupR6
open SourceUnitaryRationalProjectiveR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (K : Type*) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

theorem pullback_commutant (hn3 : 3≤n)
    (A : Matrix (Index L (inverseFrobenius F L) d n lam) (Index L (inverseFrobenius F L) d n lam) L)
    (hA : ∀g:standardSU F K hquad n,
      A*(matrixPullback F L d n lam hn hLang K e g.val).val=
        (matrixPullback F L d n lam hn hLang K e g.val).val*A) :
    ∃c:L,A=Matrix.scalar _ c := by
  apply ScalarCommutantTransportR6.scalar_commutant_pullback L (indexEquiv F L d n lam)
    (SourceUnitaryLangDescentR6.solution F L d n lam hn hLang)
    ((FiniteFieldFixedMatricesR3.unitEmbedding e.toRingHom).comp (standardSU F K hquad n).subtype)
    (fun B hB => StandardUnitaryAbsoluteCommutantR6.exists_scalar F K hquad n L e B hB hn3) A
  exact hA

variable (w : Index L (inverseFrobenius F L) d n lam → ℤ)

theorem rationalM_eq_matrix_preimage :
    rationalM F L d n lam hn hLang K hquad e w =
      (GeneralLinearWeightCentralizerR6.centralizer _ w L).comap
        ((matrixPullback F L d n lam hn hLang K e).comp (standardSU F K hquad n).subtype) := by
  apply Subgroup.ext
  intro g
  rw [mem_rationalM,mem_rationalL]
  rfl

theorem rationalM_proper (hn3 : 3≤n)
    (i j : Index L (inverseFrobenius F L) d n lam) (hij : w i≠w j) :
    rationalM F L d n lam hn hLang K hquad e w < ⊤ := by
  rw [rationalM_eq_matrix_preimage]
  exact BlockProjectorCommutantR6.centralizer_preimage_proper _ L w
    ((matrixPullback F L d n lam hn hLang K e).comp (standardSU F K hquad n).subtype)
    (pullback_commutant F L d n lam hn hLang K hquad e hn3) i j hij

theorem rationalL_proper (hn3 : 3≤n)
    (i j : Index L (inverseFrobenius F L) d n lam) (hij : w i≠w j) :
    rationalL F L d n lam hn hLang K hquad e w < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hm := (rationalM_proper F L d n lam hn hLang K hquad e w hn3 i j hij).ne
  apply hm
  rw [rationalM_eq_comap,htop,Subgroup.comap_top]

variable (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀x,weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹)=
    weight L (inverseFrobenius F L) d n lam x)

theorem subgroupM_proper (hn3 : 3≤n) (a : Lˣ)
    (ha : weight L (inverseFrobenius F L) d n lam a≠0)
    (hne : a⁻¹*(z.val*a⁻¹)∉WeightedScalarStabilizerR6.stabilizer
      (weight L (inverseFrobenius F L) d n lam)) :
    subgroupM F L d n lam hn hLang K hquad e z hgraph < ⊤ := by
  obtain ⟨i,j,hij⟩ := ScalarLabelAllGraphCocharacterR6.sourceWeights_ne_pair
    L (inverseFrobenius F L) d n lam z.val hgraph a ha hne
  exact rationalM_proper F L d n lam hn hLang K hquad e _ hn3 i j hij

theorem subgroupL_proper (hn3 : 3≤n) (a : Lˣ)
    (ha : weight L (inverseFrobenius F L) d n lam a≠0)
    (hne : a⁻¹*(z.val*a⁻¹)∉WeightedScalarStabilizerR6.stabilizer
      (weight L (inverseFrobenius F L) d n lam)) :
    subgroupL F L d n lam hn hLang K hquad e z hgraph < ⊤ := by
  obtain ⟨i,j,hij⟩ := ScalarLabelAllGraphCocharacterR6.sourceWeights_ne_pair
    L (inverseFrobenius F L) d n lam z.val hgraph a ha hne
  exact rationalL_proper F L d n lam hn hLang K hquad e _ hn3 i j hij

end Feit.SourceUnitaryRationalProperR6
