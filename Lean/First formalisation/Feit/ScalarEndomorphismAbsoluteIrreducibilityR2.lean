import Feit.RepresentationHomBaseChangeR2
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Irreducible

/-!
# Scalar endomorphisms imply absolute irreducibility

Maschke projections first prove simplicity over the original field. Simplicity
over the finite group algebra then proves finite dimensionality, even when it
was not assumed. The actual Hom base-change theorem preserves the
one-dimensional endomorphism space over every extension field, where a second
Maschke argument proves irreducibility. No splitting or algebraic-closure
irreducibility is an input.
-/

noncomputable section

open Representation
open scoped TensorProduct

namespace Feit.ScalarEndomorphismAbsoluteIrreducibilityR2

section Maschke

variable {k G V : Type*} [Field k] [Group G] [Finite G]
  [NeZero (Nat.card G : k)] [AddCommGroup V] [Module k V] [Nontrivial V]

/-- Maschke's actual projections detect irreducibility, without a dimension
assumption on the original representation. -/
theorem irreducible_of_zero_or_surjective (ρ : Representation k G V)
    (h : ∀ f : IntertwiningMap ρ ρ, f = 0 ∨ Function.Surjective f) :
    Representation.IsIrreducible ρ := by
  let : Nontrivial ρ.asModule := ρ.asModuleEquiv.toEquiv.nontrivial
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  refine { eq_bot_or_eq_top := ?_ }
  intro S
  obtain ⟨T, hST⟩ := exists_isCompl S
  let π : Module.End (MonoidAlgebra k G) ρ.asModule := S.projection T hST
  let f : IntertwiningMap ρ ρ :=
    (IntertwiningMap.equivLinearMapAsModule ρ ρ).symm π
  obtain hzero | hsurj := h f
  · left
    have hπ : π = 0 := by
      have he := congrArg (IntertwiningMap.equivLinearMapAsModule ρ ρ) hzero
      simpa [f] using he
    have hr := Submodule.range_projection hST
    change LinearMap.range π = S at hr
    rw [hπ, LinearMap.range_zero] at hr
    exact hr.symm
  · right
    have hπ : Function.Surjective π := hsurj
    have hr := LinearMap.range_eq_top.mpr hπ
    simpa [π] using hr

/-- A nonzero genuine representation with scalar equivariant endomorphisms
is irreducible in every characteristic allowed by Maschke. -/
theorem irreducible_of_scalar_endomorphisms (ρ : Representation k G V)
    (h : ∀ f : IntertwiningMap ρ ρ, ∃ a : k, f = a • 1) :
    Representation.IsIrreducible ρ := by
  apply irreducible_of_zero_or_surjective ρ
  intro f
  obtain ⟨a, rfl⟩ := h f
  by_cases ha : a = 0
  · left
    simp [ha]
  · right
    intro v
    refine ⟨a⁻¹ • v, ?_⟩
    change a • (a⁻¹ • v) = v
    simp [smul_smul, ha]

end Maschke

section FiniteDimension

variable {k G V : Type*} [Field k] [Group G] [Finite G]
  [AddCommGroup V] [Module k V]

/-- A simple module over a finite group algebra is finite-dimensional. The
surjection is the actual cyclic action map from that group algebra. -/
theorem finiteDimensional_of_irreducible (ρ : Representation k G V)
    [Representation.IsIrreducible ρ] : FiniteDimensional k V := by
  let : Fintype G := Fintype.ofFinite G
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra k G) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ.asModule)
  let f := (LinearMap.toSpanSingleton (MonoidAlgebra k G) ρ.asModule v).restrictScalars k
  have hf : Function.Surjective f :=
    IsSimpleModule.toSpanSingleton_surjective (MonoidAlgebra k G) hv
  let : Module.Finite k ρ.asModule := Module.Finite.of_surjective f hf
  exact Module.Finite.equiv ρ.asModuleEquiv

end FiniteDimension

section DimensionOne

variable {k G V : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [Nontrivial V]

private theorem end_one_ne_zero (ρ : Representation k G V) :
    (1 : IntertwiningMap ρ ρ) ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (congrArg (fun f : IntertwiningMap ρ ρ => f v) h)

/-- The scalar-endomorphism condition is exactly dimension one for the
actual endomorphism space of a nonzero representation. -/
theorem finrank_end_eq_one_iff (ρ : Representation k G V) :
    Module.finrank k (IntertwiningMap ρ ρ) = 1 ↔
      ∀ f : IntertwiningMap ρ ρ, ∃ a : k, f = a • 1 := by
  rw [finrank_eq_one_iff_of_nonzero' (1 : IntertwiningMap ρ ρ)
    (end_one_ne_zero ρ)]
  exact forall_congr' fun f => exists_congr fun a => eq_comm

end DimensionOne

section Absolute

variable {k G V : Type*} [Field k] [Group G] [Finite G]
  [NeZero (Nat.card G : k)] [AddCommGroup V] [Module k V] [Nontrivial V]
  (K : Type*) [Field K] [Algebra k K]

/-- Scalar endomorphisms of the actual original module force irreducibility
after every field extension. Finite dimensionality is derived internally. -/
theorem baseChange_irreducible_of_scalar_endomorphisms (ρ : Representation k G V)
    (h : ∀ f : IntertwiningMap ρ ρ, ∃ a : k, f = a • 1) :
    Representation.IsIrreducible (IntegralReduction.baseChange (k := K) ρ) := by
  let : Representation.IsIrreducible ρ := irreducible_of_scalar_endomorphisms ρ h
  let : FiniteDimensional k V := finiteDimensional_of_irreducible ρ
  let : NeZero (Nat.card G : K) := ⟨by
    intro hz
    apply NeZero.ne (Nat.card G : k)
    apply (algebraMap k K).injective
    simpa using hz⟩
  let : Nontrivial (K ⊗[k] V) :=
    Function.Injective.nontrivial
      (Module.Flat.tensorProduct_mk_injective (R := k) (M := V) (S := K))
  apply irreducible_of_scalar_endomorphisms
  apply (finrank_end_eq_one_iff _).mp
  rw [RepresentationHomBaseChangeR2.finrank_hom_baseChange K ρ ρ]
  exact (finrank_end_eq_one_iff ρ).mpr h

/-- Equivalent form with the literal endomorphism-space dimension as input. -/
theorem baseChange_irreducible_of_finrank_end_eq_one (ρ : Representation k G V)
    (h : Module.finrank k (IntertwiningMap ρ ρ) = 1) :
    Representation.IsIrreducible (IntegralReduction.baseChange (k := K) ρ) :=
  baseChange_irreducible_of_scalar_endomorphisms K ρ ((finrank_end_eq_one_iff ρ).mp h)

end Absolute

section CharacteristicZero

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [Finite G]
  [AddCommGroup V] [Module k V] [Nontrivial V]
  (K : Type*) [Field K] [Algebra k K]

/-- The characteristic-zero form used by the Hecke corner argument. No
finite-dimensionality, algebraic-closure, or base-change premise remains. -/
theorem absolutely_irreducible_of_scalar_endomorphisms (ρ : Representation k G V)
    (h : ∀ f : IntertwiningMap ρ ρ, ∃ a : k, f = a • 1) :
    Representation.IsIrreducible (IntegralReduction.baseChange (k := K) ρ) := by
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact baseChange_irreducible_of_scalar_endomorphisms K ρ h

end CharacteristicZero

end Feit.ScalarEndomorphismAbsoluteIrreducibilityR2
