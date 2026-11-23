import Feit.SourceLinearFrobeniusFieldR6
import Feit.SourceLinearFrobeniusCoordinatesR6
import Feit.SourceLinearFixedSourcePointR6
import Feit.ScalarLabelInverseFieldR6

/-! A genuine combined inverse-field correction, with its original
degree-one q-fixed scalar, commutes with the actual corrected Frobenius.
It acts on the SAME fixed matrix group and takes the SAME source point to
its proved scalar multiple. Separate graph or field invariance is not used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearFrobeniusInverseFieldR7
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteFieldFixedMatricesR3 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCoordinatesR6
open SourceLinearFrobeniusCentralizerR6 LangFixedTransporterR3

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (sigma : L ≃+* L) (c : fixedTorus (scalarFrobenius F L) 1)
  (hinv : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelInverseFieldR6.inverseUnitAction L sigma x)=weight L (scalarFrobenius F L) d n lam x)

theorem scalar_commute : Function.Commute (scalarFrobenius F L)
    (ScalarLabelInverseFieldR6.inverseUnitAction L sigma) := by
  intro x
  change scalarFrobenius F L ((ScalarLabelFieldCentralizerR6.unitAction L sigma x)⁻¹)=
    (ScalarLabelFieldCentralizerR6.unitAction L sigma (scalarFrobenius F L x))⁻¹
  rw [map_inv,SourceLinearFrobeniusFieldR6.scalar_commute F L sigma x]

theorem index_commute : Function.Commute (frobeniusIndex F L d n lam)
    (ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv) := by
  intro i
  have hc : scalarFrobenius F L c.val=c.val := by
    have hp := c.property
    change (scalarFrobenius F L)^[1] c.val=c.val at hp
    simpa only [Function.iterate_one] using hp
  have he : (frobeniusIndex F L d n lam
      (ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv i)).1 =
      (ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv
        (frobeniusIndex F L d n lam i)).1 := by
    apply Subtype.ext
    change eigenvalue L (scalarFrobenius F L) d n lam
      (frobeniusIndex F L d n lam
        (ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv i)) =
      eigenvalue L (scalarFrobenius F L) d n lam
        (ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv
          (frobeniusIndex F L d n lam i))
    rw [frobeniusIndex_eigenvalue,ScalarLabelInverseFieldR6.inverseIndex_eigenvalue,
      ScalarLabelInverseFieldR6.inverseIndex_eigenvalue,frobeniusIndex_eigenvalue,map_mul,hc,
      scalar_commute F L sigma]
  apply Sigma.ext he
  exact (Fin.heq_ext_iff (congrArg (fun x:fixedTorus (scalarFrobenius F L) d =>
    weight L (scalarFrobenius F L) d n lam x.val) he)).mpr rfl

theorem corrected_commute : Function.Commute (corrected F L d n lam)
    (ScalarLabelInverseFieldR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hinv) := by
  have hc : Commute (frobeniusIndex F L d n lam)
      (ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv) := by
    apply Equiv.ext
    exact index_commute F L d n lam sigma c hinv
  have hi (i:Index L (scalarFrobenius F L) d n lam) :
      (frobeniusIndex F L d n lam).symm
        ((ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv).symm i)=
      (ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv).symm
        ((frobeniusIndex F L d n lam).symm i) :=
    congrArg (fun f:Equiv.Perm _ =>f i) hc.inv_inv.eq
  intro g
  apply Units.ext
  ext i j
  change qFrobeniusEquiv F L
    (sigma (g.inv
      ((ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv).symm
        ((frobeniusIndex F L d n lam).symm j))
      ((ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv).symm
        ((frobeniusIndex F L d n lam).symm i)))) =
    sigma (qFrobeniusEquiv F L
      (g.inv ((frobeniusIndex F L d n lam).symm
        ((ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv).symm j))
        ((frobeniusIndex F L d n lam).symm
          ((ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma c.val hinv).symm i))))
  rw [hi i,hi j,qFrobeniusEquiv_apply,qFrobeniusEquiv_apply,map_pow]

theorem mem_fixed_iff (g:GeneralLinearGroup (Index L (scalarFrobenius F L) d n lam) L) :
    ScalarLabelInverseFieldR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hinv g∈
      fixedSubgroup (corrected F L d n lam) ↔g∈fixedSubgroup (corrected F L d n lam) := by
  simp only [mem_fixedSubgroup]
  rw [corrected_commute F L d n lam sigma c hinv g]
  exact (ScalarLabelInverseFieldR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hinv).injective.eq_iff

def actionOnFixed : MulAut (fixedSubgroup (corrected F L d n lam)) where
  toFun g := ⟨ScalarLabelInverseFieldR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hinv g.val,
    (mem_fixed_iff F L d n lam sigma c hinv g.val).mpr g.property⟩
  invFun g := ⟨(ScalarLabelInverseFieldR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hinv).symm g.val,by
    apply (mem_fixed_iff F L d n lam sigma c hinv _).mp
    simpa only [MulEquiv.apply_symm_apply] using g.property⟩
  left_inv g := Subtype.ext (MulEquiv.symm_apply_apply _ g.val)
  right_inv g := Subtype.ext (MulEquiv.apply_symm_apply _ g.val)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

theorem actionOnFixed_val (g:fixedSubgroup (corrected F L d n lam)) :
    (actionOnFixed F L d n lam sigma c hinv g).val=
      ScalarLabelInverseFieldR6.corrected L (scalarFrobenius F L) d n lam sigma c.val hinv g.val := rfl

theorem action_sourcePoint : actionOnFixed F L d n lam sigma c hinv
    (SourceLinearFixedSourcePointR6.sourcePoint F L d n lam)=
      SourceLinearFixedSourcePointR6.scalarHom F L d n lam c⁻¹*
        SourceLinearFixedSourcePointR6.sourcePoint F L d n lam := by
  apply Subtype.ext
  exact ScalarLabelInverseFieldR6.corrected_source_matrix L (scalarFrobenius F L) d n lam sigma c.val hinv

end Feit.SourceLinearFrobeniusInverseFieldR7
