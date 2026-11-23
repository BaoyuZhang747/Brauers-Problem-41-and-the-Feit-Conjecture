import Feit.CarterTransportedBaseR15
import Feit.RootBasePositiveDeterminationR15

/-! Identity, multiplication and inverse laws for the actual transported
root-pairing base. Equality follows from the literal mapped supports;
no base-transitivity, positivity-covariance or Gamma premise is added. -/
noncomputable section
namespace Feit.CarterBaseTransportLawsR15
open CarterSplitRootCarrierR14 CarterTransportedBaseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem movedBase_one (base : P.Base) : movedBase C 1 base = base := by
  apply RootBasePositiveDeterminationR15.eq_of_support_eq
  rw [movedBase_support]
  have he : (C.act 1).toEmbedding = Function.Embedding.refl I := by
    ext i
    change C.act 1 i = i
    simp [RootCoordinates.act]
  rw [he, Finset.map_refl]

theorem movedBase_mul (w v : D.W) (base : P.Base) :
    movedBase C (w * v) base = movedBase C w (movedBase C v base) := by
  apply RootBasePositiveDeterminationR15.eq_of_support_eq
  rw [movedBase_support, movedBase_support, movedBase_support, Finset.map_map]
  have he : (C.act (w * v)).toEmbedding =
      (C.act v).toEmbedding.trans (C.act w).toEmbedding := by
    ext i
    change C.act (w * v) i = C.act w (C.act v i)
    simp [RootCoordinates.act]
  rw [he]

theorem movedBase_inv (w : D.W) (base : P.Base) :
    movedBase C w⁻¹ (movedBase C w base) = base := by
  rw [← movedBase_mul, inv_mul_cancel, movedBase_one]

end Feit.CarterBaseTransportLawsR15
