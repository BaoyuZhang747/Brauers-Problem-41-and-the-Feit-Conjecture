import Feit.ScalarExtensionHom
import Feit.ModularCyclicExtensionScalar

/-! Schur scalars over the original field, derived from the actual
one-dimensional intertwiner algebra. The coordinate specialization obtains
that dimension from irreducibility after scalar extension. -/
noncomputable section
namespace Feit.ScalarCommutantDimensionR12

section General
variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [Nontrivial V]
  (R : Representation K G V)

theorem scalar_linearMap_of_finrank_one
    (hd : Module.finrank K (Representation.IntertwiningMap R R) = 1)
    (A : Module.End K V) (hcomm : ∀ g, A.comp (R g) = (R g).comp A) :
    ∃ c : K, A = c • (1 : Module.End K V) := by
  let f : Representation.IntertwiningMap R R := ⟨A, hcomm⟩
  have hid : (1 : Representation.IntertwiningMap R R) ≠ 0 := by
    intro h
    have he : (1 : Module.End K V) = 0 :=
      congrArg Representation.IntertwiningMap.toLinearMap h
    exact one_ne_zero he
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hd hid f
  exact ⟨c, (congrArg Representation.IntertwiningMap.toLinearMap hc).symm⟩

theorem scalar_unit_of_finrank_one
    (hd : Module.finrank K (Representation.IntertwiningMap R R) = 1)
    (t : (Module.End K V)ˣ) (ht : ∀ g, Commute t (R.asGroupHom g)) :
    ∃ c : Kˣ, t = ModularCyclicExtension.scalarUnit c := by
  obtain ⟨c, hc⟩ := scalar_linearMap_of_finrank_one R hd (t : Module.End K V)
    (fun g => congrArg Units.val (ht g).eq)
  have hc0 : c ≠ 0 := by
    intro h
    have hz : (t : Module.End K V) = 0 := by simpa only [h, zero_smul] using hc
    exact t.ne_zero hz
  exact ⟨Units.mk0 c hc0, Units.ext hc⟩
end General

section Coordinates
variable {K L G I : Type*} [Field K] [Field L] [IsAlgClosed L]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  (φ : K →+* L) (R : Representation K G (I → K))
  [Representation.IsIrreducible (coordinateScalarExtension φ R)]

include φ in
theorem finrank_self_intertwiner :
    Module.finrank K (Representation.IntertwiningMap R R) = 1 := by
  rw [← finrank_intertwiningMap_map φ R R]
  exact Representation.IsIrreducible.finrank_intertwiningMap_self
    (coordinateScalarExtension φ R)
end Coordinates
end Feit.ScalarCommutantDimensionR12
