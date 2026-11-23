import Feit.ScalarLabelOptionalFieldR7
import Feit.ScalarLabelGraphCorrectionIndependenceR6
import Feit.SourceStandardFrobeniusIndexR7

/-! The actual zero-field optional word is the canonical scalar graph
permutation. It reverses the SAME all-pair weights, including after the
original index transport, and preserves the positive weighted subgroup. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.ScalarLabelZeroFieldGraphR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open ScalarLabelOptionalFieldR7 ScalarLabelAllGraphWeightsR6
variable (L : Type*) [Field L] [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p]

theorem unit_zero (x : Lˣ) : unitAction L true (iterateFrobeniusEquiv L p 0) x=x⁻¹ := by
  change (Units.mapEquiv (iterateFrobeniusEquiv L p 0).toMulEquiv x)⁻¹=x⁻¹
  apply congrArg (fun y : Lˣ => y⁻¹)
  apply Units.ext
  change x.val^(p^0)=x.val
  rw [pow_zero,pow_one]

variable (phi : MulAut Lˣ) (d n : ℕ) [Finite (fixedTorus phi d)]
local instance torusFintype : Fintype (fixedTorus phi d) := Fintype.ofFinite _
variable (lam : ScalarLabels L phi d n) (c : Lˣ)
  (hc : ∀x,weight L phi d n lam (c*unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L phi d n lam x)

include hc in
theorem graphInvariant (x : Lˣ) : weight L phi d n lam (c*x⁻¹)=weight L phi d n lam x := by
  simpa only [unit_zero L p] using hc x

theorem index_eq : index L phi d n lam true (iterateFrobeniusEquiv L p 0) c hc=
    ScalarLabelGraphPermutationR6.permutation L phi d n lam c (graphInvariant L p phi d n lam c hc) := by
  apply Equiv.ext
  intro i
  have he : (index L phi d n lam true (iterateFrobeniusEquiv L p 0) c hc i).1=
      (ScalarLabelGraphPermutationR6.permutation L phi d n lam c (graphInvariant L p phi d n lam c hc) i).1 := by
    apply Subtype.ext
    change c*unitAction L true (iterateFrobeniusEquiv L p 0) i.1.val=c*i.1.val⁻¹
    rw [unit_zero]
  apply Sigma.ext he
  exact (Fin.heq_ext_iff (congrArg (fun x : fixedTorus phi d => weight L phi d n lam x.val) he)).mpr rfl

variable (z : Lˣ) (hgraph : ∀x,weight L phi d n lam (z*x⁻¹)=weight L phi d n lam x)

theorem weights_reverse (i : Index L phi d n lam) :
    sourceWeights L phi d n lam z hgraph (index L phi d n lam true (iterateFrobeniusEquiv L p 0) c hc i)=
      -sourceWeights L phi d n lam z hgraph i := by
  rw [index_eq L p phi d n lam c hc]
  exact ScalarLabelGraphCorrectionIndependenceR6.same_weights_reverse L phi d n lam z hgraph c
    (graphInvariant L p phi d n lam c hc) i

theorem transferred_reverse {J : Type*} (a : Index L phi d n lam≃J) (j : J) :
    (sourceWeights L phi d n lam z hgraph ∘ a.symm)
      (SourceStandardFrobeniusIndexR7.transfer a (index L phi d n lam true (iterateFrobeniusEquiv L p 0) c hc) j)=
        -(sourceWeights L phi d n lam z hgraph ∘ a.symm) j := by
  simpa only [Function.comp_apply,SourceStandardFrobeniusIndexR7.transfer_apply,Equiv.symm_apply_apply] using
    weights_reverse L p phi d n lam c hc z hgraph (a.symm j)

omit phi d n lam c hc z hgraph in
theorem ambient_zero {J : Type*} [Fintype J] [DecidableEq J] (v : Equiv.Perm J)
    (g : GeneralLinearGroup J L) :
    WeightCentralizerFrobeniusPowerR6.ambient J L v true (iterateFrobeniusEquiv L p 0) g=
      GeneralLinearCorrectedGraphR6.corrected J L v g := by
  rw [WeightCentralizerFrobeniusPowerR6.ambient_true]
  change GeneralLinearCorrectedGraphR6.corrected J L v (MatrixPrimeFrobeniusR6.coefficientFrobenius J L p 0 g)=_
  rw [MatrixPrimeFrobeniusR6.coefficient_zero]
  rfl

theorem transferred_positive_iff {J : Type*} [Fintype J] [DecidableEq J]
    (a : Index L phi d n lam≃J) (r : ℤ) (hr : 0<r) (g : GeneralLinearGroup J L) :
    WeightCentralizerFrobeniusPowerR6.ambient J L
      (SourceStandardFrobeniusIndexR7.transfer a (index L phi d n lam true (iterateFrobeniusEquiv L p 0) c hc))
      true (iterateFrobeniusEquiv L p 0) g∈WeightedUnipotentSubgroupsR2.unitSubgroup L
        (sourceWeights L phi d n lam z hgraph ∘ a.symm) r hr ↔
      g∈WeightedUnipotentSubgroupsR2.unitSubgroup L (sourceWeights L phi d n lam z hgraph ∘ a.symm) r hr := by
  rw [ambient_zero]
  exact CorrectedGraphUnipotentR6.corrected_mem J L _ _
    (transferred_reverse L p phi d n lam c hc z hgraph a) r hr g
end Feit.ScalarLabelZeroFieldGraphR8
