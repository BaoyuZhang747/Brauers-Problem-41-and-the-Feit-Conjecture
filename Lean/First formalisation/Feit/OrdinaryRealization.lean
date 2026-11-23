import Feit.IsotypicEvaluation

/-!
# Coordinate realizations and actual irreducible constituents

Finite-dimensional complex representations are transported to the fixed
coordinate spaces used by `OrdinaryIrreducibleCharacter`. Maschke's theorem
then supplies an actual nonzero intertwiner from such an ordinary irreducible
into every nonzero finite-dimensional representation of a finite group.
-/

noncomputable section

namespace Feit

section CoordinateRealization

variable {G V W : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Irreducibility transports through an actual representation equivalence. -/
theorem isIrreducible_of_representationEquiv {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (e : Representation.Equiv ρ σ)
    [Representation.IsIrreducible σ] : Representation.IsIrreducible ρ := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let E : ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] σ.asModule :=
    LinearEquiv.ofBijective
      (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ e.toIntertwiningMap) e.bijective
  exact IsSimpleModule.congr E

variable [FiniteDimensional ℂ V]

/-- Transport to a finite coordinate space along an actual basis. -/
def coordinateRepresentation (ρ : Representation ℂ G V) :
    Representation ℂ G (Fin (Module.finrank ℂ V) → ℂ) :=
  ((Module.finBasis ℂ V).equivFun.conjAlgEquiv ℂ).toMonoidHom.comp ρ

def coordinateRepresentationEquiv (ρ : Representation ℂ G V) :
    Representation.Equiv ρ (coordinateRepresentation ρ) :=
  .mk (Module.finBasis ℂ V).equivFun (fun g => by
    ext v
    simp [coordinateRepresentation, LinearEquiv.conjAlgEquiv_apply])

/-- Every finite-dimensional ordinary irreducible has an actual realization
on the coordinate carrier used by this development. -/
def ordinaryRealization (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] :
    OrdinaryIrreducibleCharacter G where
  dimension := Module.finrank ℂ V
  representation := coordinateRepresentation ρ
  irreducible := isIrreducible_of_representationEquiv (coordinateRepresentationEquiv ρ).symm

theorem ordinaryRealization_character (ρ : Representation ℂ G V)
    [Representation.IsIrreducible ρ] : (ordinaryRealization ρ).character = ρ.character :=
  (Representation.char_iso (coordinateRepresentationEquiv ρ)).symm

end CoordinateRealization

section Constituents

variable {G W : Type*} [Group G] [Finite G]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero finite-dimensional ordinary representation of a finite group
contains an actual coordinate irreducible through a nonzero intertwiner. -/
theorem exists_ordinary_irreducible_intertwiner (σ : Representation ℂ G W) :
    ∃ χ : OrdinaryIrreducibleCharacter G,
      ∃ f : Representation.IntertwiningMap χ.representation σ, f ≠ 0 := by
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let : Nontrivial σ.asModule := σ.asModuleEquiv.toEquiv.nontrivial
  obtain ⟨m, hm⟩ := IsSemisimpleModule.exists_simple_submodule
    (MonoidAlgebra ℂ G) σ.asModule
  let : IsSimpleModule (MonoidAlgebra ℂ G) m := hm
  letI : Module ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) m) :=
    RestrictScalars.module ℂ (MonoidAlgebra ℂ G) m
  let ρ := Representation.ofModule (k := ℂ) (G := G) m
  let f := submoduleIntertwiner σ m
  have hfinj : Function.Injective f := submoduleIntertwiner_injective σ m
  letI : FiniteDimensional ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) m) :=
    Module.Finite.of_injective f.toLinearMap hfinj
  let : Representation.IsIrreducible ρ :=
    (Representation.isSimpleModule_iff_irreducible_ofModule m).mp hm
  let χ := ordinaryRealization ρ
  let e : Representation.Equiv χ.representation ρ := (coordinateRepresentationEquiv ρ).symm
  let F : Representation.IntertwiningMap χ.representation σ := f.comp e.toIntertwiningMap
  refine ⟨χ, F, ?_⟩
  have hF : Function.Injective F := hfinj.comp e.injective
  have hpos := χ.degree_pos
  let : Nonempty (Fin χ.dimension) := ⟨⟨0, hpos⟩⟩
  have : Nontrivial (Fin χ.dimension → ℂ) := inferInstance
  obtain ⟨v, hv⟩ := exists_ne (0 : Fin χ.dimension → ℂ)
  intro hzero
  apply hv
  apply hF
  rw [hzero]
  rfl

end Constituents

end Feit
