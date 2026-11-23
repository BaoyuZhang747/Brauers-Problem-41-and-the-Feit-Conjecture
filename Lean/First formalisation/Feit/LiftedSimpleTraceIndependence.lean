import Feit.PrimeRegularEvaluationMatrix

/-!
# Independence of integral lifts of the actual simple modular traces

The residue map is one explicit ring homomorphism for every value and every
simple class. The determinant of the actual prime-regular trace matrix is
nonzero after reduction, hence before reduction, and hence in any field
receiving an injective ring homomorphism from the coefficient ring.

This is a generic lifting argument. It assumes neither a root-group
isomorphism nor an independence statement for the lifted functions.
The modular independence input is the proved theorem imported above.
-/

noncomputable section
namespace Feit.LiftedSimpleTraceIndependence

open SimpleRepresentationClasses

universe u v w
variable {k G : Type u} {O : Type v} {F : Type w}
  [Field k] [IsAlgClosed k] [Group G] [Finite G]
  [CommRing O] [Field F] {p : ℕ} [CharP k p]

section Determinants

variable [DecidableEq (Class k G)]

/-- The integral evaluation determinant is already nonzero, as witnessed by
its image under the same residue map used for every simple trace. -/
theorem exists_integral_evaluation_det_ne_zero
    (hp : p.Prime) (reduction : O →+* k)
    (f : Class k G → PrimeRegularElement (G := G) p → O)
    (hred : ∀ c g, reduction (f c g) = (representation k G c).character g.val) :
    ∃ x : Class k G → PrimeRegularElement (G := G) p,
      Matrix.det (fun i j => f i (x j)) ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ :=
    PrimeRegularEvaluationMatrix.exists_simpleClass_character_evaluation_det_ne_zero
      (k := k) (G := G) hp
  let M : Matrix (Class k G) (Class k G) O := fun i j => f i (x j)
  have hM : reduction.mapMatrix M =
      fun i j => (representation k G i).character (x j).val := by
    funext i j
    exact hred i (x j)
  refine ⟨x, ?_⟩
  change M.det ≠ 0
  intro hzero
  apply hx
  rw [← hM, ← RingHom.map_det, hzero, map_zero]

/-- Injective transport of integral values preserves the nonzero evaluation
determinant. No relation between the field and the residue field is imposed. -/
theorem exists_evaluation_det_ne_zero
    (hp : p.Prime) (reduction : O →+* k) (inclusion : O →+* F)
    (hinj : Function.Injective inclusion)
    (f : Class k G → PrimeRegularElement (G := G) p → O)
    (hred : ∀ c g, reduction (f c g) = (representation k G c).character g.val) :
    ∃ x : Class k G → PrimeRegularElement (G := G) p,
      Matrix.det (fun i j => inclusion (f i (x j))) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_integral_evaluation_det_ne_zero hp reduction f hred
  let M : Matrix (Class k G) (Class k G) O := fun i j => f i (x j)
  refine ⟨x, ?_⟩
  change Matrix.det (inclusion.mapMatrix M) ≠ 0
  rw [← RingHom.map_det]
  intro hzero
  apply hx
  exact hinj (by simpa only [map_zero] using hzero)

end Determinants

/-- Actual lifts of all simple modular traces are independent over the field
containing their integral values. In particular this applies to compatible
integral Brauer root sums in characteristic zero. -/
theorem linearIndependent
    (hp : p.Prime) (reduction : O →+* k) (inclusion : O →+* F)
    (hinj : Function.Injective inclusion)
    (f : Class k G → PrimeRegularElement (G := G) p → O)
    (hred : ∀ c g, reduction (f c g) = (representation k G c).character g.val) :
    LinearIndependent F (fun c g => inclusion (f c g)) := by
  classical
  obtain ⟨x, hx⟩ := exists_evaluation_det_ne_zero hp reduction inclusion hinj f hred
  let ev : (PrimeRegularElement (G := G) p → F) →ₗ[F] (Class k G → F) :=
    { toFun := fun h j => h (x j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp ev
    (Matrix.linearIndependent_rows_of_det_ne_zero hx)

end Feit.LiftedSimpleTraceIndependence
