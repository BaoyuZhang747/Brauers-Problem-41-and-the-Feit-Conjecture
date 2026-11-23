import Feit.ModularIsotypicEvaluation
import Feit.CliffordHomUnits
import Feit.ModularCliffordRestriction

/-!
# Modular Clifford evaluation from actual projective extensions

The evaluation image is invariant under the ambient representation. A
nonzero normal-group Hom and ambient simplicity make it the entire space.
Actual normal semisimplicity and the resulting isotypy then give copies of
the simple normal module. Generic Schur evaluation proves bijectivity.
There is no homogeneous-character, dimension, or evaluation premise.
-/

noncomputable section
namespace Feit.ModularCliffordEvaluation

open scoped TensorProduct
open ModularIsotypicEvaluation

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N V}

section Extension
variable (P : CliffordHom.Extension N ρ) (σ : Representation K G W)

theorem evaluation_tensor_equivariant (g : G)
    (t : Representation.IntertwiningMap ρ (σ.comp N.subtype) ⊗[K] V) :
    evaluation ρ (σ.comp N.subtype)
      (TensorProduct.map (P.action σ g) (P.projective g).toLinearMap t) =
      σ g (evaluation ρ (σ.comp N.subtype) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f v => exact P.evaluation_equivariant σ g f v
  | add x y hx hy => simp [hx, hy]

def evaluationImage : Subrepresentation σ where
  toSubmodule := LinearMap.range (evaluation ρ (σ.comp N.subtype))
  apply_mem_toSubmodule g := by
    rintro w ⟨t, rfl⟩
    exact ⟨TensorProduct.map (P.action σ g) (P.projective g).toLinearMap t,
      evaluation_tensor_equivariant P σ g t⟩

theorem evaluationImage_ne_bot
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    evaluationImage P σ ≠ ⊥ := by
  obtain ⟨f, hf⟩ := hAbove
  intro hbot
  apply hf
  ext v
  have hmem : f v ∈ evaluationImage P σ := ⟨f ⊗ₜ[K] v, rfl⟩
  rw [hbot] at hmem
  exact hmem

include P in
theorem evaluation_surjective [Representation.IsIrreducible σ]
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    Function.Surjective (evaluation ρ (σ.comp N.subtype)) := by
  have htop : evaluationImage P σ = ⊤ :=
    (eq_bot_or_eq_top (evaluationImage P σ)).resolve_left
      (evaluationImage_ne_bot P σ hAbove)
  intro w
  have hm : w ∈ evaluationImage P σ := by rw [htop]; trivial
  exact hm
end Extension

section Isotypy
variable {H : Type*} [Monoid H]
variable (ρ : Representation K H V) (σ : Representation K H W)
variable [Representation.IsIrreducible ρ]

theorem evaluation_mem_isotypicComponent (t : Representation.IntertwiningMap ρ σ ⊗[K] V) :
    σ.asModuleEquiv.symm (evaluation ρ σ t) ∈
      isotypicComponent (MonoidAlgebra K H) σ.asModule ρ.asModule := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f v =>
    let F := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f
    have hrange : LinearMap.range F ≤
        isotypicComponent (MonoidAlgebra K H) σ.asModule ρ.asModule := by
      obtain hinj | hzero := F.injective_or_eq_zero
      · exact le_sSup ⟨(LinearEquiv.ofInjective F hinj).symm⟩
      · simp [hzero]
    exact hrange ⟨ρ.asModuleEquiv.symm v, rfl⟩
  | add x y hx hy =>
    simpa using (isotypicComponent (MonoidAlgebra K H) σ.asModule ρ.asModule).add_mem hx hy

theorem isIsotypicOfType_of_evaluation_surjective
    (hsurj : Function.Surjective (evaluation ρ σ)) :
    IsIsotypicOfType (MonoidAlgebra K H) σ.asModule ρ.asModule := by
  apply IsIsotypicOfType.of_isotypicComponent_eq_top
  apply top_unique
  intro w _
  obtain ⟨t, ht⟩ := hsurj (σ.asModuleEquiv w)
  have hm := evaluation_mem_isotypicComponent ρ σ t
  simpa [ht] using hm
end Isotypy

section Extension
variable (P : CliffordHom.Extension N ρ) (σ : Representation K G W)
variable [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]

include P in
theorem restriction_isIsotypicOfType
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    IsIsotypicOfType (MonoidAlgebra K N) (Representation.asModule (σ.comp N.subtype))
      ρ.asModule :=
  isIsotypicOfType_of_evaluation_surjective ρ (σ.comp N.subtype)
    (evaluation_surjective P σ hAbove)

include P in
/-- A genuine finite decomposition is derived, without a multiplicity premise. -/
theorem exists_restriction_copies [FiniteDimensional K W]
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    ∃ n : ℕ, Nonempty ((Representation.asModule (σ.comp N.subtype)) ≃ₗ[MonoidAlgebra K N]
      (Fin n → ρ.asModule)) := by
  let : IsSemisimpleModule (MonoidAlgebra K N) (Representation.asModule (σ.comp N.subtype)) :=
    ModularCliffordRestriction.restriction_semisimple N σ
  let : Module.Finite (MonoidAlgebra K N) (Representation.asModule (σ.comp N.subtype)) :=
    Module.Finite.of_restrictScalars_finite K (MonoidAlgebra K N) _
  exact (restriction_isIsotypicOfType P σ hAbove).linearEquiv_fun

include P in
/-- Actual modular evaluation is bijective over an algebraically closed field. -/
theorem evaluation_bijective [IsAlgClosed K]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    Function.Bijective (evaluation ρ (σ.comp N.subtype)) := by
  obtain ⟨n, ⟨E⟩⟩ := exists_restriction_copies P σ hAbove
  exact evaluation_bijective_of_copies ρ (σ.comp N.subtype) n E

end Extension
end Feit.ModularCliffordEvaluation
