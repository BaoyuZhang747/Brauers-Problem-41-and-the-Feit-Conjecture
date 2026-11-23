import Feit.SourceLinearFrobeniusCoordinatesR6
import Feit.ScalarLabelFieldCentralizerR6
import Feit.LangFixedTransporterR3

/-! Actual same-source corrected field actions commute with the original
q-coefficient Frobenius. Scalar commutation follows from literal q-powers,
and the correction belongs to the genuine degree-one torus. The induced
field action on the actual matrix fixed subgroup is constructed; no
commutation premise, standard-GL recognition or Lang input is supplied. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearFrobeniusFieldR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteFieldFixedMatricesR3 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCoordinatesR6
open SourceLinearFrobeniusCentralizerR6 LangFixedTransporterR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (sigma : L ≃+* L) (c : fixedTorus (scalarFrobenius F L) 1)
  (hfield : ∀ x, weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x) =
    weight L (scalarFrobenius F L) d n lam x)

theorem scalar_commute : Function.Commute (scalarFrobenius F L)
    (ScalarLabelFieldCentralizerR6.unitAction L sigma) := by
  intro x
  apply Units.ext
  change qFrobeniusEquiv F L (sigma (x : L)) = sigma (qFrobeniusEquiv F L (x : L))
  rw [qFrobeniusEquiv_apply, qFrobeniusEquiv_apply, map_pow]

theorem fieldIndex_eigenvalue (i : Index L (scalarFrobenius F L) d n lam) :
    eigenvalue L (scalarFrobenius F L) d n lam
      (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield i) =
    c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma
      (eigenvalue L (scalarFrobenius F L) d n lam i) := rfl

theorem index_commute : Function.Commute (frobeniusIndex F L d n lam)
    (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield) := by
  intro i
  have hc : scalarFrobenius F L c.val = c.val := by
    have hp := c.property
    change (scalarFrobenius F L)^[1] c.val = c.val at hp
    simpa only [Function.iterate_one] using hp
  have he : (frobeniusIndex F L d n lam
      (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield i)).1 =
      (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield
        (frobeniusIndex F L d n lam i)).1 := by
    apply Subtype.ext
    change eigenvalue L (scalarFrobenius F L) d n lam
      (frobeniusIndex F L d n lam
        (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield i)) =
      eigenvalue L (scalarFrobenius F L) d n lam
        (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield
          (frobeniusIndex F L d n lam i))
    rw [frobeniusIndex_eigenvalue, fieldIndex_eigenvalue,
      fieldIndex_eigenvalue, frobeniusIndex_eigenvalue, map_mul, hc,
      scalar_commute F L sigma]
  apply Sigma.ext he
  exact (Fin.heq_ext_iff (congrArg (fun x : fixedTorus (scalarFrobenius F L) d =>
    weight L (scalarFrobenius F L) d n lam x.val) he)).mpr rfl

theorem corrected_commute : Function.Commute (corrected F L d n lam)
    (ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hfield) := by
  have hc : Commute (frobeniusIndex F L d n lam)
      (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield) := by
    apply Equiv.ext
    exact index_commute F L d n lam sigma c hfield
  have hi (i : Index L (scalarFrobenius F L) d n lam) :
      (frobeniusIndex F L d n lam).symm
        ((ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield).symm i) =
      (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield).symm
        ((frobeniusIndex F L d n lam).symm i) :=
    congrArg (fun f : Equiv.Perm _ => f i) hc.inv_inv.eq
  intro g
  apply Units.ext
  ext i j
  change qFrobeniusEquiv F L
      (sigma (g.val ((ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield).symm
        ((frobeniusIndex F L d n lam).symm i))
        ((ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield).symm
          ((frobeniusIndex F L d n lam).symm j)))) =
    sigma (qFrobeniusEquiv F L
      (g.val ((frobeniusIndex F L d n lam).symm
        ((ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield).symm i))
        ((frobeniusIndex F L d n lam).symm
          ((ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hfield).symm j))))
  rw [hi i, hi j, qFrobeniusEquiv_apply, qFrobeniusEquiv_apply, map_pow]

theorem correctedSL_commute : Function.Commute (correctedSL F L d n lam)
    (ScalarLabelFieldCentralizerR6.correctedSL L (scalarFrobenius F L) d n lam sigma c.val hfield) := by
  intro g
  apply SpecialLinearGroup.toGL_injective
  rw [correctedSL_toGL, ScalarLabelFieldCentralizerR6.correctedSL_toGL,
    ScalarLabelFieldCentralizerR6.correctedSL_toGL, correctedSL_toGL]
  exact corrected_commute F L d n lam sigma c hfield (SpecialLinearGroup.toGL g)

theorem field_mem_fixed_iff
    (g : GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hfield g ∈
      fixedSubgroup (corrected F L d n lam) ↔ g ∈ fixedSubgroup (corrected F L d n lam) := by
  simp only [mem_fixedSubgroup]
  rw [corrected_commute F L d n lam sigma c hfield g]
  exact (ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hfield).injective.eq_iff

theorem field_mem_fixedSL_iff
    (g : SpecialLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    ScalarLabelFieldCentralizerR6.correctedSL L (scalarFrobenius F L) d n lam sigma c.val hfield g ∈
      fixedSubgroup (correctedSL F L d n lam) ↔ g ∈ fixedSubgroup (correctedSL F L d n lam) := by
  simp only [mem_fixedSubgroup]
  rw [correctedSL_commute F L d n lam sigma c hfield g]
  exact (ScalarLabelFieldCentralizerR6.correctedSL L (scalarFrobenius F L) d n lam sigma c.val hfield).injective.eq_iff

def fieldOnFixed : MulAut (fixedSubgroup (corrected F L d n lam)) where
  toFun g := ⟨ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hfield g.val,
    (field_mem_fixed_iff F L d n lam sigma c hfield g.val).mpr g.property⟩
  invFun g := ⟨(ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hfield).symm g.val, by
      apply (field_mem_fixed_iff F L d n lam sigma c hfield _).mp
      simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext (MulEquiv.symm_apply_apply _ g.val)
  right_inv g := Subtype.ext (MulEquiv.apply_symm_apply _ g.val)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

theorem fieldOnFixed_val (g : fixedSubgroup (corrected F L d n lam)) :
    (fieldOnFixed F L d n lam sigma c hfield g).val =
      ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hfield g.val := rfl

end Feit.SourceLinearFrobeniusFieldR6
