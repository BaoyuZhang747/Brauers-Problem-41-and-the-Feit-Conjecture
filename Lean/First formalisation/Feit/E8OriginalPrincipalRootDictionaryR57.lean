import Feit.E8OriginalAlgebraicTorusEvaluationR57
import Feit.LinearCharacters
import Feit.CarterStableWallSquareR15
import Feit.CarterMovingWallConditionsR15
import Feit.CarterBaseTransitivityR15

/-! Fixed-original principal root dictionary and its order-five consequence.

The input concerns the designated primal Carter model and its actual dual
algebraic torus, natural character lattice, paired Weyl action and GIVEN
point. Its uniform clauses range over the original rational split Borels
transported by C.representative w. Applying them requires that actual
root/Borel/torus interpretation and Lusztig 4.23 for the original torus and
rank-one Levis. No source inhabitant is supplied here.

The source records natural duality, the root/coroot reflection formula and
raw rank-one constituent degrees. Gamma membership is DERIVED using the
same point's order five; no selected W, T, ell, Xi or Hecke parameter is
part of the source. The original positive-base and selected-family join
remains a separate application of this exact root criterion. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Feit.E8OriginalPrincipalRootDictionaryR57
open AlgebraicSchemeActionR8 E8A4PairCentralIsogenyStatementR57
open TypeA4PairGlueLatticeR20 CarterSplitRootCarrierR14
open CarterOriginalBaseFactProposalsR14 CarterTransportedBaseR15

variable (K : Type) [Field K]
  (Dstar : Grp (Over (Spec (CommRingCat.of K))))
  (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L Dstar)

private def pointEvaluation : (base K ⟶ Dstar.X) ≃*
    Multiplicative (L →+ Additive Kˣ) :=
  (AlgebraicSchemeBasePointsR8.pointEquiv K Dstar).symm.trans
    (coordinates.evaluation (CommAlgCat.of K K))

/-- Evaluation of a fixed natural character on the actual algebraic torus. -/
def rootValue (x : L) : (base K ⟶ Dstar.X) →* Kˣ where
  toFun t := ((pointEvaluation K Dstar L coordinates t).toAdd x).toMul
  map_one' := by
    change ((pointEvaluation K Dstar L coordinates 1).toAdd x).toMul = 1
    rw [map_one]
    rfl
  map_mul' t v := by
    change ((pointEvaluation K Dstar L coordinates (t * v)).toAdd x).toMul = _
    rw [map_mul]
    rfl

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (lam : C.levi ∅ →* ℂˣ) (sD : base K ⟶ Dstar.X)
  (rootStar : I → L) (rootCoroot : I → L → ℤ)
  (dualAction : D.W →* MulAut (base K ⟶ Dstar.X))

/-- Precise source projection at the fixed original models. The last
clause is the actual split rank-one degree statement under the published
4.23 hypotheses, not a Gamma, selected-family or matched outcome. -/
def OriginalPrincipalRootInput : Prop :=
  (∀ w : D.W,
    pairStabilizes C ∅ (linearCharacterRepresentation lam) w ↔
      dualAction w sD = sD) ∧
  (∀ a : I, rootCoroot a (rootStar a) = 2) ∧
  (∀ (w : D.W) (a : I)
    (hK : insert a ∅ ⊆ (movedBase C w b).support)
    (t : base K ⟶ Dstar.X) (x : L),
    rootValue K Dstar L coordinates x
        (dualAction (wall C longest (movedBase C w b) ∅ a) t) =
      rootValue K Dstar L coordinates x t *
        rootValue K Dstar L coordinates (rootStar a) t ^ (-rootCoroot a x)) ∧
  (∀ (w : D.W) (a : I)
    (hK : insert a ∅ ⊆ (movedBase C w b).support),
    rootValue K Dstar L coordinates (rootStar a) sD = 1 →
      unequalRankOneDegrees C hgeo (movedBase C w b) ∅ a hK
        (linearCharacterRepresentation lam))

private theorem inverse_fixed_fifth {A : Type*} [Group A] (z : A)
    (hi : z = z⁻¹) (h5 : z ^ 5 = 1) : z = 1 := by
  have h2 : z * z = 1 := by
    calc z * z = z⁻¹ * z := congrArg (fun x => x * z) hi
         _ = 1 := inv_mul_cancel z
  have h : z ^ 5 = z := by
    calc z ^ 5 = ((z * z) * (z * z)) * z := by
           simp only [pow_succ, pow_zero, one_mul, mul_assoc]
         _ = z := by simp only [h2, one_mul]
  exact h.symm.trans h5

private theorem actual_base_wall_square (a : I) :
    ∃ w : D.W, ∃ hK : insert a ∅ ⊆ (movedBase C w b).support,
      wall C longest (movedBase C w b) ∅ a ^ 2 = 1 := by
  let w := (C.rootTransporter a).1
  let i : b.support := (C.rootTransporter a).2
  have he : C.act w i.val = a := C.rootTransporter_spec a
  have hi : insert i.val ∅ ⊆ b.support := by
    intro j hj
    simpa only [Finset.insert_empty, Finset.mem_singleton.mp hj] using i.property
  have ha : a ∈ (movedBase C w b).support := by
    rw [movedBase_support]
    exact Finset.mem_map.mpr ⟨i.val, i.property, he⟩
  have hK : insert a ∅ ⊆ (movedBase C w b).support := by
    intro j hj
    simpa only [Finset.insert_empty, Finset.mem_singleton.mp hj] using ha
  let first : StandardLongestChoices C :=
    { value := longest.value b
      in_subgroup := longest.in_subgroup b
      reverses := longest.reverses b }
  have hs : wall C longest b ∅ i.val ^ 2 = 1 :=
    CarterStableWallSquareR15.square_eq_one C first ∅ (Finset.empty_subset _)
      i.val i.property (Finset.notMem_empty _) (by
        simp only [RootCoordinates.imageSimple, Finset.map_empty])
  have hm := CarterMovingWallConditionsR15.wall_moving C longest w ∅ i.val hi
  simp only [RootCoordinates.imageSimple, Finset.map_empty, he] at hm
  refine ⟨w, hK, ?_⟩
  rw [hm]
  exact (CarterMovingWallConditionsR15.conjugate_square_eq_one_iff w _).mpr hs

/-- Literal Gamma membership for the SAME order-five dual point. The
quadratic-reflection exception is excluded by native square/fifth powers. -/
theorem gamma_iff_root_value_eq_one
    (hinput : OriginalPrincipalRootInput K Dstar L coordinates C hgeo longest
      lam sD rootStar rootCoroot dualAction)
    (horder : orderOf sD = 5) (a : I) :
    a ∈ Gamma C hgeo longest ∅ (linearCharacterRepresentation lam) ↔
      rootValue K Dstar L coordinates (rootStar a) sD = 1 := by
  constructor
  · rintro ⟨_, beta, hK, _, hpair, _⟩
    obtain ⟨w, rfl⟩ := CarterBaseTransitivityR15.exists_movedBase C beta
    have hfixed := (hinput.1 _).mp hpair
    have he := hinput.2.2.1 w a hK sD (rootStar a)
    rw [hfixed, hinput.2.1 a] at he
    have hinv : rootValue K Dstar L coordinates (rootStar a) sD =
        (rootValue K Dstar L coordinates (rootStar a) sD)⁻¹ := by
      simpa only [zpow_neg, zpow_ofNat, pow_two, mul_inv_rev,
        mul_assoc, mul_inv_cancel_left] using he
    apply inverse_fixed_fifth _ hinv
    rw [← map_pow, ← horder, pow_orderOf_eq_one, map_one]
  · intro hz
    obtain ⟨w, hK, hsquare⟩ := actual_base_wall_square C longest a
    have hfixed : dualAction (wall C longest (movedBase C w b) ∅ a) sD = sD := by
      apply (pointEvaluation K Dstar L coordinates).injective
      change (pointEvaluation K Dstar L coordinates
        (dualAction (wall C longest (movedBase C w b) ∅ a) sD)).toAdd =
          (pointEvaluation K Dstar L coordinates sD).toAdd
      apply AddMonoidHom.ext
      intro x
      change rootValue K Dstar L coordinates x
        (dualAction (wall C longest (movedBase C w b) ∅ a) sD) =
          rootValue K Dstar L coordinates x sD
      simpa only [hz, one_zpow, mul_one] using hinput.2.2.1 w a hK sD x
    exact ⟨Finset.notMem_empty _, movedBase C w b, hK, hsquare,
      (hinput.1 _).mpr hfixed, hinput.2.2.2 w a hK hz⟩

end Feit.E8OriginalPrincipalRootDictionaryR57
