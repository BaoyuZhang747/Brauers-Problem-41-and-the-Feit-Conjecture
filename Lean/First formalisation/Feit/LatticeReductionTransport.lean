import Feit.LatticeReductionIndependence

/-!
# Reduction multiplicities under actual representation equivalence

An actual ambient equivalence transports a stable lattice to its literal image.
The lattice representations and their tensor reductions are genuinely equivalent.
Only the comparison with an independently chosen second lattice uses the explicit
published lattice-independence input; that input has no equivalence or detector
conclusion built into it.
-/

noncomputable section
namespace Feit.StableIntegralLattice

open scoped TensorProduct

universe u
variable {O F k G V W : Type u} [CommRing O] [Field F] [Field k]
  [Algebra O F] [Algebra O k] [Group G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [AddCommGroup W] [Module O W] [Module F W] [IsScalarTower O F W]
  {ρ : Representation F G V} {τ : Representation F G W}

/-- Literal image lattice under an actual equivalence of ambient representations. -/
def map (L : StableIntegralLattice O ρ) (e : Representation.Equiv ρ τ) :
    StableIntegralLattice O τ where
  toSubrepresentation :=
    { toSubmodule := L.toSubrepresentation.toSubmodule.map (e.toLinearMap.restrictScalars O)
      apply_mem_toSubmodule := by
        intro g w hw
        obtain ⟨v, hv, rfl⟩ := hw
        refine ⟨ρ g v, L.toSubrepresentation.apply_mem_toSubmodule g hv, ?_⟩
        exact LinearMap.congr_fun (e.isIntertwining' g) v }
  fg := L.fg.map (e.toLinearMap.restrictScalars O)
  span_eq_top := by
    rw [Submodule.map_coe]
    change Submodule.span F (e.toLinearMap '' (L.toSubrepresentation.toSubmodule : Set V)) = ⊤
    rw [← Submodule.map_span, L.span_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective

/-- The actual lattice equivalence is the restriction of the ambient equivalence. -/
def integralEquiv (L : StableIntegralLattice O ρ) (e : Representation.Equiv ρ τ) :
    Representation.Equiv L.integralRepresentation (L.map e).integralRepresentation := by
  let E : L.toSubrepresentation.toSubmodule ≃ₗ[O]
      (L.map e).toSubrepresentation.toSubmodule :=
    Submodule.equivMapOfInjective (e.toLinearMap.restrictScalars O)
      e.injective L.toSubrepresentation.toSubmodule
  refine Representation.Equiv.mk E ?_
  intro g
  ext v
  exact LinearMap.congr_fun (e.isIntertwining' g) v.val

/-- Tensor extension of the actual integral intertwiner. -/
def reductionEquiv (L : StableIntegralLattice O ρ) (e : Representation.Equiv ρ τ) :
    Representation.Equiv (L.reduction k) ((L.map e).reduction k) := by
  let E := L.integralEquiv e
  refine Representation.Equiv.mk (LinearEquiv.baseChange O k _ _ E.toLinearEquiv) ?_
  intro g
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
      change a ⊗ₜ[O] (E (L.integralRepresentation g v)) =
        a ⊗ₜ[O] ((L.map e).integralRepresentation g (E v))
      exact congrArg (fun z => a ⊗ₜ[O] z) (LinearMap.congr_fun (E.isIntertwining' g) v)
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy

def reductionModuleEquiv (L : StableIntegralLattice O ρ) (e : Representation.Equiv ρ τ) :
    (L.reduction k).asModule ≃ₗ[MonoidAlgebra k G] ((L.map e).reduction k).asModule :=
  LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _
      (L.reductionEquiv e).toIntertwiningMap) (L.reductionEquiv e).bijective

theorem reductionMultiplicity_map (L : StableIntegralLattice O ρ)
    (e : Representation.Equiv ρ τ)
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra k G) T] :
    L.reductionMultiplicity (k := k) T = (L.map e).reductionMultiplicity (k := k) T :=
  CompositionMultiplicity.multiplicity_equiv T (L.reductionModuleEquiv e)

/-- Arbitrarily selected lattices in equivalent ambient representations have
the same actual composition coefficients, conditional only on Serre 32. -/
theorem reductionMultiplicity_eq_of_equiv [IsDomain O] [Finite G]
    [FiniteDimensional F V] [FiniteDimensional F W]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (L : StableIntegralLattice O ρ) (M : StableIntegralLattice O τ)
    (e : Representation.Equiv ρ τ)
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra k G) T]
    [IsSimpleModule (MonoidAlgebra k G) T] :
    L.reductionMultiplicity (k := k) T = M.reductionMultiplicity (k := k) T :=
  (L.reductionMultiplicity_map e T).trans (h G W τ (L.map e) M T)

end Feit.StableIntegralLattice

namespace Feit

universe u
variable {O F k G V W : Type u} [CommRing O] [Field F] [Field k]
  [Algebra O F] [Algebra O k] [Group G] [Finite G]
  [AddCommGroup V] [Module O V] [Module F V] [IsScalarTower O F V]
  [AddCommGroup W] [Module O W] [Module F W] [IsScalarTower O F W]
  [FiniteDimensional F V] [FiniteDimensional F W]

/-- An actual decomposition coefficient, using the proved basis-orbit lattice. -/
def decompositionMultiplicity (O k : Type u) [CommRing O] [Field k]
    [Algebra O F] [Algebra O k] [Module O V] [IsScalarTower O F V]
    (ρ : Representation F G V)
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra k G) T] : ℕ :=
  (stableIntegralLattice O ρ).reductionMultiplicity (k := k) T

theorem decompositionMultiplicity_eq [IsDomain O]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    (ρ : Representation F G V) (L : StableIntegralLattice O ρ)
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra k G) T]
    [IsSimpleModule (MonoidAlgebra k G) T] :
    decompositionMultiplicity O k ρ T = L.reductionMultiplicity (k := k) T :=
  h G V ρ (stableIntegralLattice O ρ) L T

theorem decompositionMultiplicity_equiv [IsDomain O]
    (system : DVRModularSystem O F k) (h : LatticeIndependenceInput system)
    {ρ : Representation F G V} {τ : Representation F G W}
    (e : Representation.Equiv ρ τ)
    (T : Type u) [AddCommGroup T] [Module (MonoidAlgebra k G) T]
    [IsSimpleModule (MonoidAlgebra k G) T] :
    decompositionMultiplicity O k ρ T = decompositionMultiplicity O k τ T :=
  StableIntegralLattice.reductionMultiplicity_eq_of_equiv system h
    (stableIntegralLattice O ρ) (stableIntegralLattice O τ) e T

end Feit
