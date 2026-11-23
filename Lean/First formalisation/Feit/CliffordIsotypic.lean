import Feit.IsotypicEvaluation
import Feit.CliffordHom

/-!
# Isotypy from an actual projective Clifford extension

The evaluation image is stable under the full representation by the explicit
Clifford multiplicity action. If the full representation is irreducible and
the multiplicity space is nonzero, evaluation is onto. No homogeneous
character hypothesis or evaluation-surjectivity hypothesis is assumed.
-/

noncomputable section

open scoped TensorProduct

namespace Feit

variable {G V W : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {N : Subgroup G} [N.Normal]
  {ρ : Representation ℂ N V}

namespace CliffordHom.Extension

variable (P : CliffordHom.Extension N ρ) (σ : Representation ℂ G W)

/-- The constructed Clifford action intertwines evaluation on arbitrary
tensors, not just pure tensors. -/
theorem evaluation_tensor_equivariant (g : G)
    (t : Representation.IntertwiningMap ρ (σ.comp N.subtype) ⊗[ℂ] V) :
    isotypicEvaluation ρ (σ.comp N.subtype)
      (TensorProduct.map (P.action σ g) (P.projective g).toLinearMap t) =
      σ g (isotypicEvaluation ρ (σ.comp N.subtype) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f v =>
    simpa using P.evaluation_equivariant σ g f v
  | add x y hx hy => simp [hx, hy]

/-- The literal evaluation image is a subrepresentation of the full group. -/
def evaluationImage : Subrepresentation σ where
  toSubmodule := LinearMap.range (isotypicEvaluation ρ (σ.comp N.subtype))
  apply_mem_toSubmodule g := by
    rintro w ⟨t, rfl⟩
    exact ⟨TensorProduct.map (P.action σ g) (P.projective g).toLinearMap t,
      P.evaluation_tensor_equivariant σ g t⟩

/-- A nonzero normal-group intertwiner gives a nonzero evaluation image. -/
theorem evaluationImage_ne_bot
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    P.evaluationImage σ ≠ ⊥ := by
  obtain ⟨f, hf⟩ := hAbove
  intro hbot
  apply hf
  ext v
  have hmem : f v ∈ P.evaluationImage σ :=
    ⟨TensorProduct.tmul ℂ f v, rfl⟩
  rw [hbot] at hmem
  exact hmem

include P in
/-- Full-group irreducibility forces evaluation onto, solely from a nonzero
normal-group intertwiner and the actual projective extension. -/
theorem evaluation_surjective [Representation.IsIrreducible σ]
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    Function.Surjective (isotypicEvaluation ρ (σ.comp N.subtype)) := by
  have htop : P.evaluationImage σ = ⊤ :=
    (eq_bot_or_eq_top (P.evaluationImage σ)).resolve_left (P.evaluationImage_ne_bot σ hAbove)
  intro w
  have hmem : w ∈ P.evaluationImage σ := by rw [htop]; trivial
  exact hmem

end CliffordHom.Extension

/-- Every evaluated vector belongs to the actual isotypic component of the
source irreducible module. -/
theorem evaluation_mem_isotypicComponent {H : Type*} [Group H] [Finite H]
    (ρ : Representation ℂ H V) (σ : Representation ℂ H W)
    [Representation.IsIrreducible ρ]
    (t : Representation.IntertwiningMap ρ σ ⊗[ℂ] V) :
    σ.asModuleEquiv.symm (isotypicEvaluation ρ σ t) ∈
      isotypicComponent (MonoidAlgebra ℂ H) σ.asModule ρ.asModule := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f v =>
    let F := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f
    have hrange : LinearMap.range F ≤
        isotypicComponent (MonoidAlgebra ℂ H) σ.asModule ρ.asModule := by
      obtain hinj | hzero := F.injective_or_eq_zero
      · exact le_sSup ⟨(LinearEquiv.ofInjective F hinj).symm⟩
      · simp [hzero]
    exact hrange ⟨ρ.asModuleEquiv.symm v, rfl⟩
  | add x y hx hy =>
    simpa using (isotypicComponent (MonoidAlgebra ℂ H) σ.asModule ρ.asModule).add_mem hx hy

/-- Onto evaluation entails genuine module isotypy; this implication does not
assume a homogeneous character identity. -/
theorem isIsotypicOfType_of_evaluation_surjective {H : Type*} [Group H] [Finite H]
    (ρ : Representation ℂ H V) (σ : Representation ℂ H W)
    [Representation.IsIrreducible ρ]
    (hsurj : Function.Surjective (isotypicEvaluation ρ σ)) :
    IsIsotypicOfType (MonoidAlgebra ℂ H) σ.asModule ρ.asModule := by
  apply IsIsotypicOfType.of_isotypicComponent_eq_top
  apply top_unique
  intro w _
  obtain ⟨t, ht⟩ := hsurj (σ.asModuleEquiv w)
  have hm := evaluation_mem_isotypicComponent ρ σ t
  simpa [ht] using hm

namespace CliffordHom.Extension

variable (P : CliffordHom.Extension N ρ) (σ : Representation ℂ G W)

include P in
/-- An irreducible full representation lying above the normal irreducible
representation restricts isotypically when that representation has the given
literal projective extension. -/
theorem restriction_isIsotypicOfType [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible σ]
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    IsIsotypicOfType (MonoidAlgebra ℂ N) (Representation.asModule (σ.comp N.subtype))
      ρ.asModule :=
  isIsotypicOfType_of_evaluation_surjective ρ (σ.comp N.subtype)
    (P.evaluation_surjective σ hAbove)

end CliffordHom.Extension
end Feit
