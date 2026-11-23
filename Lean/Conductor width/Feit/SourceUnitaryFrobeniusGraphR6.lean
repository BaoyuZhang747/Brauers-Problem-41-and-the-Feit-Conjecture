import Feit.SourceUnitaryFrobeniusCentralizerR6
import Feit.LangFixedTransporterR3

/-! The original degree-one inverse-Frobenius scalar makes the literal
graph and Frobenius index maps commute, with multiplicity coordinates
unchanged. Their actual GL/SL matrix automorphisms therefore commute and
graph restricts to the real matrix fixed subgroups. No identification with
standard GU/SU and no Lang surjectivity is assumed or asserted. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryFrobeniusGraphR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteFieldFixedMatricesR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryFrobeniusCentralizerR6 ScalarLabelGraphPermutationR6
open LangFixedTransporterR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n)
  (z : fixedTorus (inverseFrobenius F L) 1)
  (hgraph : ∀ x, weight L (inverseFrobenius F L) d n lam (z.val*x⁻¹) =
    weight L (inverseFrobenius F L) d n lam x)

theorem index_commute : Function.Commute (frobeniusIndex F L d n lam)
    (permutation L (inverseFrobenius F L) d n lam z.val hgraph) := by
  intro i
  have hz : inverseFrobenius F L z.val = z.val := by
    have hp := z.property
    change (inverseFrobenius F L)^[1] z.val = z.val at hp
    simpa only [Function.iterate_one] using hp
  have he : (frobeniusIndex F L d n lam
      (permutation L (inverseFrobenius F L) d n lam z.val hgraph i)).1 =
      (permutation L (inverseFrobenius F L) d n lam z.val hgraph
        (frobeniusIndex F L d n lam i)).1 := by
    apply Subtype.ext
    change eigenvalue L (inverseFrobenius F L) d n lam
      (frobeniusIndex F L d n lam
        (permutation L (inverseFrobenius F L) d n lam z.val hgraph i)) =
      eigenvalue L (inverseFrobenius F L) d n lam
        (permutation L (inverseFrobenius F L) d n lam z.val hgraph
          (frobeniusIndex F L d n lam i))
    rw [frobeniusIndex_eigenvalue, permutation_eigenvalue,
      permutation_eigenvalue, frobeniusIndex_eigenvalue, map_mul, map_inv, hz]
  apply Sigma.ext he
  exact (Fin.heq_ext_iff (congrArg (fun x : fixedTorus (inverseFrobenius F L) d =>
    weight L (inverseFrobenius F L) d n lam x.val) he)).mpr rfl

theorem corrected_commute : Function.Commute (corrected F L d n lam)
    (GeneralLinearCorrectedGraphR6.corrected _ L
      (permutation L (inverseFrobenius F L) d n lam z.val hgraph)) := by
  have hc : Commute (frobeniusIndex F L d n lam)
      (permutation L (inverseFrobenius F L) d n lam z.val hgraph) := by
    apply Equiv.ext
    exact index_commute F L d n lam z hgraph
  have hi (i : Index L (inverseFrobenius F L) d n lam) :
      (frobeniusIndex F L d n lam).symm
        ((permutation L (inverseFrobenius F L) d n lam z.val hgraph).symm i) =
      (permutation L (inverseFrobenius F L) d n lam z.val hgraph).symm
        ((frobeniusIndex F L d n lam).symm i) :=
    congrArg (fun f : Equiv.Perm _ => f i) hc.inv_inv.eq
  intro g
  apply Units.ext
  ext i j
  change qFrobeniusEquiv F L
      (g.val ((permutation L (inverseFrobenius F L) d n lam z.val hgraph).symm
        ((frobeniusIndex F L d n lam).symm i))
        ((permutation L (inverseFrobenius F L) d n lam z.val hgraph).symm
          ((frobeniusIndex F L d n lam).symm j))) =
    qFrobeniusEquiv F L
      (g.val ((frobeniusIndex F L d n lam).symm
        ((permutation L (inverseFrobenius F L) d n lam z.val hgraph).symm i))
        ((frobeniusIndex F L d n lam).symm
          ((permutation L (inverseFrobenius F L) d n lam z.val hgraph).symm j)))
  rw [hi i, hi j]

theorem correctedSL_commute : Function.Commute (correctedSL F L d n lam)
    (SpecialLinearCorrectedGraphR6.corrected _ L
      (permutation L (inverseFrobenius F L) d n lam z.val hgraph)) := by
  intro g
  apply SpecialLinearGroup.toGL_injective
  rw [correctedSL_toGL, SpecialLinearCorrectedGraphR6.corrected_toGL,
    SpecialLinearCorrectedGraphR6.corrected_toGL, correctedSL_toGL]
  exact corrected_commute F L d n lam z hgraph (SpecialLinearGroup.toGL g)

theorem graph_mem_fixed_iff
    (g : GeneralLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    GeneralLinearCorrectedGraphR6.corrected _ L
      (permutation L (inverseFrobenius F L) d n lam z.val hgraph) g ∈
      fixedSubgroup (corrected F L d n lam) ↔ g ∈ fixedSubgroup (corrected F L d n lam) := by
  simp only [mem_fixedSubgroup]
  rw [corrected_commute F L d n lam z hgraph g]
  exact (GeneralLinearCorrectedGraphR6.corrected _ L _).injective.eq_iff

theorem graph_mem_fixedSL_iff
    (g : SpecialLinearGroup (Index L (inverseFrobenius F L) d n lam) L) :
    SpecialLinearCorrectedGraphR6.corrected _ L
      (permutation L (inverseFrobenius F L) d n lam z.val hgraph) g ∈
      fixedSubgroup (correctedSL F L d n lam) ↔ g ∈ fixedSubgroup (correctedSL F L d n lam) := by
  simp only [mem_fixedSubgroup]
  rw [correctedSL_commute F L d n lam z hgraph g]
  exact (SpecialLinearCorrectedGraphR6.corrected _ L _).injective.eq_iff

def graphOnFixed : MulAut (fixedSubgroup (corrected F L d n lam)) where
  toFun g := ⟨GeneralLinearCorrectedGraphR6.corrected _ L
    (permutation L (inverseFrobenius F L) d n lam z.val hgraph) g.val,
    (graph_mem_fixed_iff F L d n lam z hgraph g.val).mpr g.property⟩
  invFun g := ⟨(GeneralLinearCorrectedGraphR6.corrected _ L
    (permutation L (inverseFrobenius F L) d n lam z.val hgraph)).symm g.val, by
      apply (graph_mem_fixed_iff F L d n lam z hgraph _).mp
      simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext (MulEquiv.symm_apply_apply _ g.val)
  right_inv g := Subtype.ext (MulEquiv.apply_symm_apply _ g.val)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

theorem graphOnFixed_val (g : fixedSubgroup (corrected F L d n lam)) :
    (graphOnFixed F L d n lam z hgraph g).val =
      GeneralLinearCorrectedGraphR6.corrected _ L
        (permutation L (inverseFrobenius F L) d n lam z.val hgraph) g.val := rfl

end Feit.SourceUnitaryFrobeniusGraphR6
