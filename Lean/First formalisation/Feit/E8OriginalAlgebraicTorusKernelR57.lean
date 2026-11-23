import Feit.E8OriginalAlgebraicTorusEvaluationR57
import Feit.E8FiveOriginalPointRootKernelR55

/-! Apply the retained original order-five kernel calculation to the GIVEN
algebraic torus point and its natural character dictionary. The top-subgroup
equivalence only matches the retained theorem's telescope; it does not
choose a second point, torus or evaluation. Original root-pair annihilation
and order five are the raw original point hypotheses, not its exact kernel.
No root datum, algebraic centralizer or isogeny outcome is assumed here. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalAlgebraicTorusKernelR57
open AlgebraicSchemeActionR8 E8A4PairCentralIsogenyStatementR57
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20

/-- The natural characters of the SAME algebraic point have exactly the
original root-pair kernel, by the already passed lattice calculation. -/
theorem original_algebraic_point_kernel
    (K : Type) [Field K] (D : Grp (Over (Spec (CommRingCat.of K))))
    (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L D)
    (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair, x ∈ L ↔
      ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
    (sD : base K ⟶ D.X) (horder : orderOf sD = 5)
    (hrootKernel : rootPair.comap L.subtype ≤
      ((coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd).ker) :
    ((coordinates.evaluation (CommAlgCat.of K K)
      ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd).ker =
        rootPair.comap L.subtype := by
  let e : (⊤ : Subgroup (base K ⟶ D.X)) ≃* (base K ⟶ D.X) :=
    Subgroup.topEquiv
  let evaluation := e.trans ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm.trans
    (coordinates.evaluation (CommAlgCat.of K K)))
  let s := e.symm sD
  have hs : orderOf s = 5 := (e.symm.orderOf_eq sD).trans horder
  have hev : evaluation s = coordinates.evaluation (CommAlgCat.of K K)
      ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD) := by
    change coordinates.evaluation (CommAlgCat.of K K)
      ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm (e (e.symm sD))) = _
    rw [e.apply_symm_apply]
  have hk : rootPair.comap L.subtype ≤ ((evaluation s).toAdd).ker := by
    rw [hev]
    exact hrootKernel
  have h := E8FiveOriginalPointRootKernelR55.original_point_kernel
    (⊤ : Subgroup (base K ⟶ D.X)) L hroot hself evaluation s hs hk
  rw [hev] at h
  exact h

/-- The GIVEN root set is restricted by the SAME natural point evaluation;
no independently chosen coordinate root system or point is substituted. -/
theorem original_algebraic_annihilated_roots
    (K : Type) [Field K] (D : Grp (Over (Spec (CommRingCat.of K))))
    (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L D)
    (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair, x ∈ L ↔
      ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
    (sD : base K ⟶ D.X) (horder : orderOf sD = 5)
    (hrootKernel : rootPair.comap L.subtype ≤
      ((coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd).ker)
    (roots : Set L) :
    {r : L | r ∈ roots ∧
      ((coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd r).toMul = 1} =
    {r : L | r ∈ roots ∧ r.val ∈ rootPair} := by
  have hk := original_algebraic_point_kernel K D L coordinates hroot hself
    sD horder hrootKernel
  ext r
  change (r ∈ roots ∧ r ∈ ((coordinates.evaluation (CommAlgCat.of K K)
      ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD)).toAdd).ker) ↔
    (r ∈ roots ∧ r ∈ rootPair.comap L.subtype)
  rw [hk]

end Feit.E8OriginalAlgebraicTorusKernelR57
