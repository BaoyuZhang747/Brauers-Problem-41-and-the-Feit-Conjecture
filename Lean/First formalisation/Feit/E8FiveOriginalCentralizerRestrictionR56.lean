import Feit.ConnectedCentralizerFiniteModelStatementR56
import Feit.ClosedGroupSchemeFactorR8

/-! Restrict the original Frobenius to the full scheme centralizer of the
SAME fixed order-five point. The precise universal representability source
is separate from this application. Its all-test-scheme property constructs
the factor; the retained closed-subgroup factor theorem supplies group laws.
No subgroup Frobenius, connectedness, finite model or Lang outcome is given.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8FiveOriginalCentralizerRestrictionR56
open AlgebraicSchemeActionR8 ConnectedCentralizerFiniteModelStatementR56

/-- Full centralizer functor plus fixedness of the SAME point constructs
the restriction. No fixedness of a normalizer representative is used. -/
theorem exists_restricted_frobenius
    (K : Type) [Field K]
    (G H : Grp (Over (Spec (CommRingCat.of K))))
    (sigma : End G) (t : base K ⟶ G.X) (i : H ⟶ G)
    (hi : IsClosedImmersion i.hom.hom.left)
    (hcentralizer : IsCentralizer K G H t i)
    (ht : t ≫ sigma.hom.hom = t) :
    ∃ tau : End H, tau ≫ i = i ≫ sigma := by
  letI := hi
  letI : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
  have hiCommute : Commute i.hom.hom (baseMap K H.X ≫ t) := by
    apply (hcentralizer H.X i.hom.hom).mpr
    refine ⟨𝟙 H.X, by simp, ?_⟩
    intro y hy
    apply (cancel_mono i.hom.hom).mp
    simpa only [Category.id_comp] using hy
  let post : (H.X ⟶ G.X) →* (H.X ⟶ G.X) :=
    { toFun := fun a => a ≫ sigma.hom.hom
      map_one' := MonObj.one_comp _
      map_mul' := fun a b => MonObj.mul_comp a b _ }
  have hfixedCommute := hiCommute.map post
  change Commute (i.hom.hom ≫ sigma.hom.hom)
    ((baseMap K H.X ≫ t) ≫ sigma.hom.hom) at hfixedCommute
  rw [Category.assoc, ht] at hfixedCommute
  obtain ⟨f, hf, _⟩ :=
    (hcentralizer H.X (i.hom.hom ≫ sigma.hom.hom)).mp hfixedCommute
  have hk : i.hom.hom.left.ker ≤ (i ≫ sigma).hom.hom.left.ker := by
    have hleft := congrArg (fun a => a.left) hf
    change f.left ≫ i.hom.hom.left = (i ≫ sigma).hom.hom.left at hleft
    rw [← hleft]
    exact Scheme.Hom.le_ker_comp f.left i.hom.hom.left
  exact ⟨ClosedGroupSchemeFactorR8.lift K i (i ≫ sigma) hi hk,
    ClosedGroupSchemeFactorR8.lift_fac K i (i ≫ sigma) hi hk⟩

/-- Apply the precise source at the original order-five point and derive
its restricted Frobenius, without choosing a replacement point. Actual E8
affine/reduced model, point and characteristic applicability remain visible. -/
theorem exists_original_order_five_centralizer
    (hsource : PrimeToCharacteristicCentralizerStatement)
    (K : Type) [Field K] [IsAlgClosed K]
    (G : Grp (Over (Spec (CommRingCat.of K)))) (sigma : End G)
    (hfinite : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
    (haffine : IsAffine G.X.left) (hreduced : AlgebraicGeometry.IsReduced G.X.left)
    (t : base K ⟶ G.X) (hfive : (5 : K) ≠ 0) (horder : t ^ 5 = 1)
    (ht : t ≫ sigma.hom.hom = t) :
    ∃ (H : Grp (Over (Spec (CommRingCat.of K)))) (i : H ⟶ G) (tau : End H),
      IsClosedImmersion i.hom.hom.left ∧
      AlgebraicGeometry.IsReduced H.X.left ∧ IsCentralizer K G H t i ∧
      tau ≫ i = i ≫ sigma := by
  obtain ⟨H, i, hi, hred, hcent⟩ :=
    hsource K G hfinite hqc haffine hreduced t 5 (by decide) hfive horder
  obtain ⟨tau, htau⟩ := exists_restricted_frobenius K G H sigma t i hi hcent ht
  exact ⟨H, i, tau, hi, hred, hcent, htau⟩

end Feit.E8FiveOriginalCentralizerRestrictionR56
