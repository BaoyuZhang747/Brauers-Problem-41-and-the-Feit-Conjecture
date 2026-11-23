import Feit.ModularScalarExtensionMultiplicity

/-! Actual scalar extension factors through the complete finite list of
original simple classes. Equality of original composition-factor lists
therefore implies equality after any coefficient-field extension. -/

noncomputable section
namespace Feit.ModularScalarExtension

open CompositionMultiplicity SimpleRepresentationClasses

universe u
variable {k E G : Type u} [Field k] [Field E] [Algebra k E] [Group G] [Finite G]
  (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra E G) T]
  (M : Type u) [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M] [FiniteDimensional k M]

local instance : IsNoetherian (MonoidAlgebra k G) M := isNoetherian_of_tower k inferInstance
local instance : IsArtinian (MonoidAlgebra k G) M := isArtinian_of_tower k inferInstance

/-- The complete base-change coefficient formula, allowing each original
simple factor to have multiple extended composition factors. -/
theorem coefficient_eq_sum_classes :
    coefficient (k := k) (E := E) (G := G) T M = ∑ c : Class k G,
      multiplicity (R := MonoidAlgebra k G) (Carrier k G c) M *
        coefficient (k := k) (E := E) (G := G) T (Carrier k G c) := by
  classical
  let s := chosenSeries (R := MonoidAlgebra k G) M
  have hc : ∀ i : Fin s.length, ∃ c : ULift.{u} (Class k G),
      Nonempty (Carrier k G c.down ≃ₗ[MonoidAlgebra k G] compositionFactor s i) := by
    intro i
    let : IsSimpleModule (MonoidAlgebra k G) (compositionFactor s i) :=
      compositionFactor_isSimple s i
    obtain ⟨c, ⟨e⟩⟩ := RegularSimpleClasses.exists_carrier_equiv
      (MonoidAlgebra k G) (compositionFactor s i)
    exact ⟨⟨c⟩, ⟨e.symm⟩⟩
  have h := coefficient_grouped (E := E) T (fun c : ULift.{u} (Class k G) => Carrier k G c.down)
    s (chosenSeries_head _) (chosenSeries_last _) hc
    (fun c d h => ULift.ext _ _ ((RegularSimpleClasses.class_eq_iff _ _ _).mpr h))
  exact h.trans (Fintype.sum_equiv _root_.Equiv.ulift _ _ (fun _ => rfl))

variable {M} {N : Type u} [AddCommGroup N] [Module k N]
  [Module (MonoidAlgebra k G) N] [IsScalarTower k (MonoidAlgebra k G) N]
  [FiniteDimensional k N]

local instance : IsNoetherian (MonoidAlgebra k G) N := isNoetherian_of_tower k inferInstance
local instance : IsArtinian (MonoidAlgebra k G) N := isArtinian_of_tower k inferInstance

/-- Equality of all original simple coefficients, rather than equality of
one selected coefficient, suffices for scalar extension. -/
theorem coefficient_eq_of_classes
    (h : ∀ c : Class k G, multiplicity (R := MonoidAlgebra k G) (Carrier k G c) M =
      multiplicity (R := MonoidAlgebra k G) (Carrier k G c) N) :
    coefficient (k := k) (E := E) (G := G) T M =
      coefficient (k := k) (E := E) (G := G) T N := by
  rw [coefficient_eq_sum_classes T M, coefficient_eq_sum_classes T N]
  exact Finset.sum_congr rfl (fun c _ => congrArg (· * _) (h c))

end Feit.ModularScalarExtension
