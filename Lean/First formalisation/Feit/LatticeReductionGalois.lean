import Feit.LatticeReductionTransport
import Feit.IntegralReductionSemilinear

/-!
# Actual coefficient-conjugacy transport of lattice reductions

Compatible automorphisms of the integral ring, fraction field and residue field
transport an actual stable lattice and all of its group operators. The residue
map is constructed on pure tensors. Semilinear transport of actual composition
factors proves the coefficient equality for this image lattice. Only comparison
with an independently selected lattice invokes the explicit Serre 32 input.
No Galois-compatible lattice choice or coefficient identity is assumed.
-/

noncomputable section
namespace Feit.StableIntegralLattice

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
open scoped TensorProduct

universe u
variable {O F k G V W : Type u} [CommRing O] [Field F] [Field k]
  [Algebra O F] [Algebra O k] [Group G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [AddCommGroup W] [Module O W] [Module F W] [IsScalarTower O F W]
  (α : O ≃+* O) (γ : F ≃+* F) (β : k ≃+* k)
  (hOF : ∀ r : O, γ (algebraMap O F r) = algebraMap O F (α r))
  (hOk : ∀ r : O, β (algebraMap O k r) = algebraMap O k (α r))
  {ρ : Representation F G V} {τ : Representation F G W}

def restrictCoefficientEquiv (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W) :
    V ≃ₛₗ[RingHomClass.toRingHom α] W where
  __ := e.toAddEquiv
  map_smul' r v := by
    change e (r • v) = α r • e v
    rw [← IsScalarTower.algebraMap_smul F r v, e.map_smulₛₗ]
    change γ (algebraMap O F r) • e v = α r • e v
    rw [hOF, IsScalarTower.algebraMap_smul]

/-- The image under the actual ambient coefficient-semilinear map. -/
def semilinearMap (L : StableIntegralLattice O ρ)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (he : ∀ g x, e (ρ g x) = τ g (e x)) : StableIntegralLattice O τ where
  toSubrepresentation :=
    { toSubmodule := L.toSubrepresentation.toSubmodule.map
        (restrictCoefficientEquiv α γ hOF e).toLinearMap
      apply_mem_toSubmodule := by
        intro g w hw
        obtain ⟨v, hv, rfl⟩ := hw
        refine ⟨ρ g v, L.toSubrepresentation.apply_mem_toSubmodule g hv, ?_⟩
        exact he g v }
  fg := L.fg.map (restrictCoefficientEquiv α γ hOF e).toLinearMap
  span_eq_top := by
    rw [Submodule.map_coe]
    change Submodule.span F (e.toLinearMap '' (L.toSubrepresentation.toSubmodule : Set V)) = ⊤
    rw [← Submodule.map_span, L.span_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective

def integralSemilinearEquiv (L : StableIntegralLattice O ρ)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (he : ∀ g x, e (ρ g x) = τ g (e x)) :
    L.toSubrepresentation.toSubmodule ≃ₛₗ[RingHomClass.toRingHom α]
      (L.semilinearMap α γ hOF e he).toSubrepresentation.toSubmodule :=
  Submodule.equivMapOfInjective (restrictCoefficientEquiv α γ hOF e).toLinearMap
    (restrictCoefficientEquiv α γ hOF e).injective L.toSubrepresentation.toSubmodule

theorem integralSemilinearEquiv_intertwines (L : StableIntegralLattice O ρ)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (he : ∀ g x, e (ρ g x) = τ g (e x)) (g : G)
    (v : L.toSubrepresentation.toSubmodule) :
    L.integralSemilinearEquiv α γ hOF e he (L.integralRepresentation g v) =
      (L.semilinearMap α γ hOF e he).integralRepresentation g
        (L.integralSemilinearEquiv α γ hOF e he v) := by
  apply Subtype.ext
  exact he g v.val

def reductionSemilinearEquiv (L : StableIntegralLattice O ρ)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (he : ∀ g x, e (ρ g x) = τ g (e x)) :
    (k ⊗[O] L.toSubrepresentation.toSubmodule) ≃ₛₗ[RingHomClass.toRingHom β]
      (k ⊗[O] (L.semilinearMap α γ hOF e he).toSubrepresentation.toSubmodule) :=
  IntegralReduction.baseChangeSemilinearEquiv α β hOk
    (L.integralSemilinearEquiv α γ hOF e he)

theorem reductionSemilinearEquiv_intertwines (L : StableIntegralLattice O ρ)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (he : ∀ g x, e (ρ g x) = τ g (e x)) (g : G)
    (x : k ⊗[O] L.toSubrepresentation.toSubmodule) :
    L.reductionSemilinearEquiv α γ β hOF hOk e he (L.reduction k g x) =
      (L.semilinearMap α γ hOF e he).reduction k g
        (L.reductionSemilinearEquiv α γ β hOF hOk e he x) :=
  IntegralReduction.baseChangeSemilinearEquiv_intertwines α β hOk
    L.integralRepresentation (L.semilinearMap α γ hOF e he).integralRepresentation
    (L.integralSemilinearEquiv α γ hOF e he)
    (L.integralSemilinearEquiv_intertwines α γ hOF e he) g x

include hOk in
/-- Every actual composition coefficient transforms along the residue automorphism. -/
theorem reductionMultiplicity_semilinear (L : StableIntegralLattice O ρ)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (he : ∀ g x, e (ρ g x) = τ g (e x))
    {T U : Type u} [AddCommGroup T] [Module (MonoidAlgebra k G) T]
    [AddCommGroup U] [Module (MonoidAlgebra k G) U]
    (eT : T ≃ₛₗ[RingHomClass.toRingHom (MonoidAlgebra.mapRingEquiv G β)] U) :
    L.reductionMultiplicity (k := k) T =
      (L.semilinearMap α γ hOF e he).reductionMultiplicity (k := k) U :=
  CompositionMultiplicity.multiplicity_semilinear (MonoidAlgebra.mapRingEquiv G β) eT
    (RepresentationSemilinear.moduleEquiv β (L.reduction k)
      ((L.semilinearMap α γ hOF e he).reduction k)
      (L.reductionSemilinearEquiv α γ β hOF hOk e he)
      (L.reductionSemilinearEquiv_intertwines α γ β hOF hOk e he))

include α hOF hOk in
/-- Coefficient conjugacy for independently chosen genuine lattices, with
only the narrow published lattice-independence input. -/
theorem reductionMultiplicity_eq_of_semilinear [IsDomain O] [Finite G]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ) (M : StableIntegralLattice O τ)
    (e : V ≃ₛₗ[RingHomClass.toRingHom γ] W)
    (he : ∀ g x, e (ρ g x) = τ g (e x))
    {T U : Type u} [AddCommGroup T] [Module (MonoidAlgebra k G) T]
    [AddCommGroup U] [Module (MonoidAlgebra k G) U]
    [IsSimpleModule (MonoidAlgebra k G) U]
    (eT : T ≃ₛₗ[RingHomClass.toRingHom (MonoidAlgebra.mapRingEquiv G β)] U) :
    L.reductionMultiplicity (k := k) T = M.reductionMultiplicity (k := k) U :=
  (L.reductionMultiplicity_semilinear α γ β hOF hOk e he eT).trans
    (h G W τ (L.semilinearMap α γ hOF e he) M U)

end Feit.StableIntegralLattice
