import Feit.E8A4PairCentralIsogenyStatementR57
import Feit.AlgebraicSchemeBasePointsR8
import Feit.GroupSchemeNormTransportR12

/-! Start with the actual algebraic torus and its natural character
coordinates. The closed original inclusion and its literal point range
construct the point-torus equivalence and evaluation used upstream.
No arbitrary point equivalence is extended to an algebraic morphism.
The GIVEN torus point is lifted through that same inclusion exactly once.
Actual maximality, roots/coroots and the interpretation of the natural
character dictionary remain precise original source obligations. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalAlgebraicTorusEvaluationR57
open AlgebraicSchemeActionR8 GroupSchemeNormTransportR12
open E8A4PairCentralIsogenyStatementR57 TypeA4PairGlueLatticeR20

/-- Derive the point evaluation from the SAME algebraic torus and carry
the prescribed original point through the exact inclusion square. -/
theorem exists_original_torus_evaluation
    (K : Type) [Field K]
    (Galg D : Grp (Over (Spec (CommRingCat.of K))))
    (j : D ⟶ Galg) (hj : IsClosedImmersion j.hom.hom.left)
    (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L D)
    {G : Type} [Group G] (eG : (base K ⟶ Galg.X) ≃* G)
    (T : Subgroup G)
    (hrange : (eG.toMonoidHom.comp (pointMap K j)).range = T)
    (s : T) :
    ∃ ep : (base K ⟶ D.X) ≃* T,
    ∃ evaluation : T ≃* Multiplicative (L →+ Additive Kˣ),
    ∃ sD : base K ⟶ D.X,
      (∀ x, (ep x : G) = eG (pointMap K j x)) ∧
      (∀ x, evaluation (ep x) = coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm x)) ∧
      ep sD = s ∧ eG (pointMap K j sD) = (s : G) ∧
      coordinates.evaluation (CommAlgCat.of K K)
        ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm sD) = evaluation s := by
  letI := hj
  letI : Mono j.hom.hom := Over.mono_of_mono_left j.hom.hom
  let f : (base K ⟶ D.X) →* G := eG.toMonoidHom.comp (pointMap K j)
  let q : (base K ⟶ D.X) →* T :=
    { toFun := fun x => ⟨f x, hrange ▸ (show f x ∈ f.range from ⟨x, rfl⟩)⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun x y => Subtype.ext (f.map_mul x y) }
  have hqi : Function.Injective q := by
    intro x y h
    have he : eG (pointMap K j x) = eG (pointMap K j y) :=
      congrArg Subtype.val h
    exact (cancel_mono j.hom.hom).mp (eG.injective he)
  have hqs : Function.Surjective q := by
    intro t
    have ht : t.val ∈ f.range := hrange.symm ▸ t.property
    obtain ⟨x, hx⟩ := ht
    exact ⟨x, Subtype.ext hx⟩
  let ep : (base K ⟶ D.X) ≃* T := MulEquiv.ofBijective q ⟨hqi, hqs⟩
  let evaluation : T ≃* Multiplicative (L →+ Additive Kˣ) :=
    ep.symm.trans ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm.trans
      (coordinates.evaluation (CommAlgCat.of K K)))
  have hp : ∀ x, (ep x : G) = eG (pointMap K j x) := fun _ => rfl
  have he : ∀ x, evaluation (ep x) = coordinates.evaluation (CommAlgCat.of K K)
      ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm x) := by
    intro x
    change coordinates.evaluation (CommAlgCat.of K K)
      ((AlgebraicSchemeBasePointsR8.pointEquiv K D).symm (ep.symm (ep x))) = _
    rw [ep.symm_apply_apply]
  refine ⟨ep, evaluation, ep.symm s, hp, he, ep.apply_symm_apply s, ?_, ?_⟩
  · exact (hp (ep.symm s)).symm.trans (congrArg Subtype.val (ep.apply_symm_apply s))
  · exact (he (ep.symm s)).symm.trans (congrArg evaluation (ep.apply_symm_apply s))

end Feit.E8OriginalAlgebraicTorusEvaluationR57
