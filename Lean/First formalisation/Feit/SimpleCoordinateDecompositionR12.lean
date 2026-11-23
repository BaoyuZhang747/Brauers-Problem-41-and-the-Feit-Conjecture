import Feit.OrdinaryVirtualExpansionR2
import Feit.RepresentationHomBaseChangeR2

/-! Actual finite simple coordinate constituents over an arbitrary
characteristic-zero field, with their literal trace sum. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.SimpleCoordinateDecompositionR12
open Representation

variable {k G V : Type} [Field k] [CharZero k] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [Finite G] in
/-- Trace of a genuine finite direct sum of possibly different modules. -/
theorem character_sum_of_moduleEquiv {ι : Type} [Fintype ι]
    {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    [∀ i, FiniteDimensional k (W i)]
    (R : Representation k G V) (S : ∀ i, Representation k G (W i))
    (E : R.asModule ≃ₗ[MonoidAlgebra k G] (∀ i, (S i).asModule)) :
    R.character = fun g => ∑ i, (S i).character g := by
  let f (i : ι) : Representation.IntertwiningMap (S i) R :=
    (Representation.IntertwiningMap.equivLinearMapAsModule (S i) R).symm
      (E.symm.toLinearMap.comp (LinearMap.single (MonoidAlgebra k G)
        (fun i => (S i).asModule) i))
  let p (i : ι) : Representation.IntertwiningMap R (S i) :=
    (Representation.IntertwiningMap.equivLinearMapAsModule R (S i)).symm
      ((LinearMap.proj i).comp E.toLinearMap)
  have hf (i : ι) (v : W i) : f i v =
      R.asModuleEquiv (E.symm (Pi.single i ((S i).asModuleEquiv.symm v))) := rfl
  have hp (i : ι) (v : V) : p i v =
      (S i).asModuleEquiv (E (R.asModuleEquiv.symm v) i) := rfl
  have hpf (i : ι) : (p i).toLinearMap.comp (f i).toLinearMap = 1 := by
    ext v
    simp [hf, hp]
  have hsum : ∑ i : ι, (f i).toLinearMap.comp (p i).toLinearMap = 1 := by
    ext v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply,
      Representation.IntertwiningMap.toLinearMap_apply, hf, hp, LinearEquiv.symm_apply_apply]
    rw [← map_sum, ← map_sum, LinearMap.sum_single_apply]
    simp
  funext g
  change LinearMap.trace k V (R g) = ∑ i, LinearMap.trace k (W i) (S i g)
  calc
    _ = LinearMap.trace k V ((R g).comp
        (∑ i : ι, (f i).toLinearMap.comp (p i).toLinearMap)) := by rw [hsum]; rfl
    _ = ∑ i : ι, LinearMap.trace k V
        ((R g).comp ((f i).toLinearMap.comp (p i).toLinearMap)) := by
      change LinearMap.trace k V ((R g) *
        (∑ i : ι, (f i).toLinearMap.comp (p i).toLinearMap)) = _
      rw [Finset.mul_sum, map_sum]
      rfl
    _ = ∑ i : ι, LinearMap.trace k (W i)
        ((p i).toLinearMap.comp ((R g).comp (f i).toLinearMap)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← (f i).isIntertwining' g, ← LinearMap.comp_assoc, hpf]
      rfl

omit [CharZero k] [Finite G] in
/-- Coordinate transport preserves actual irreducibility over the original field. -/
theorem coordinates_irreducible (R : Representation k G V) [IsIrreducible R] :
    IsIrreducible (RepresentationHomBaseChangeR2.coordinates R) := by
  apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
  exact (SimpleRepresentationClasses.moduleEquivOfEquiv
    (RepresentationHomBaseChangeR2.coordinateEquiv R)).isSimpleModule_iff.mp inferInstance

/-- A finite decomposition into actual simple coordinate representations,
with trace equality derived from the module decomposition. -/
theorem exists_simple_coordinate_sum (R : Representation k G V) :
    ∃ (n : ℕ) (d : Fin n → ℕ)
      (S : ∀ i, Representation k G (Fin (d i) → k)),
      (∀ i, IsIrreducible (S i)) ∧
      R.character = fun g => ∑ i, (S i).character g := by
  letI : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  letI : Module.Finite (MonoidAlgebra k G) R.asModule :=
    Module.Finite.of_restrictScalars_finite k (MonoidAlgebra k G) R.asModule
  obtain ⟨n, U, E, hU⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (MonoidAlgebra k G) R.asModule
  letI (i : Fin n) : IsSimpleModule (MonoidAlgebra k G) (U i) := hU i
  letI (i : Fin n) : FiniteDimensional k (U i) :=
    Module.Finite.of_injective ((U i).subtype.restrictScalars k) (U i).subtype_injective
  let P (i : Fin n) : Representation k G (U i) :=
    GroupAlgebraRepresentation.representation
  letI (i : Fin n) : IsIrreducible (P i) := inferInstanceAs
    (IsIrreducible (GroupAlgebraRepresentation.representation
      (K := k) (G := G) (M := U i)))
  let Q (i : Fin n) := RepresentationHomBaseChangeR2.coordinates (P i)
  have hQ (i : Fin n) : IsIrreducible (Q i) := coordinates_irreducible (P i)
  let E' : R.asModule ≃ₗ[MonoidAlgebra k G] (∀ i, (P i).asModule) :=
    (E.trans (DFinsupp.linearEquivFunOnFintype (R := MonoidAlgebra k G))).trans
      (LinearEquiv.piCongrRight fun i =>
        (GroupAlgebraRepresentation.moduleEquiv (K := k) (G := G) (M := U i)).symm)
  refine ⟨n, fun i => Module.finrank k (U i), Q, hQ, ?_⟩
  rw [character_sum_of_moduleEquiv R P E']
  funext g
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (Representation.char_iso
    (RepresentationHomBaseChangeR2.coordinateEquiv (P i))) g

end Feit.SimpleCoordinateDecompositionR12
