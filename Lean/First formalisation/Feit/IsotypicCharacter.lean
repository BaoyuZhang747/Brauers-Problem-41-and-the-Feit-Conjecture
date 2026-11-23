import Feit.CliffordIsotypic

/-!
# Characters of actual isotypic modules

An actual module decomposition into copies gives the corresponding trace
identity. Combined with Clifford isotypy this supplies homogeneous restriction
and bijective literal evaluation from a nonzero normal-group intertwiner.
-/

noncomputable section

open scoped TensorProduct

namespace Feit

variable {G V W : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Trace of a representation actually decomposed as `e` copies. -/
theorem character_eq_multiple_of_moduleEquiv_copies
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (e : ℕ)
    (E : σ.asModule ≃ₗ[MonoidAlgebra ℂ G] (Fin e → ρ.asModule)) :
    σ.character = fun g => (e : ℂ) * ρ.character g := by
  classical
  let f (i : Fin e) : Representation.IntertwiningMap ρ σ :=
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ σ).symm
      (E.symm.toLinearMap.comp (LinearMap.single (MonoidAlgebra ℂ G)
        (fun _ : Fin e => ρ.asModule) i))
  let p (i : Fin e) : Representation.IntertwiningMap σ ρ :=
    (Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm
      ((LinearMap.proj i).comp E.toLinearMap)
  have hf (i : Fin e) (v : V) : f i v =
      σ.asModuleEquiv (E.symm (Pi.single i (ρ.asModuleEquiv.symm v))) := rfl
  have hp (i : Fin e) (w : W) : p i w =
      ρ.asModuleEquiv (E (σ.asModuleEquiv.symm w) i) := rfl
  have hpf (i : Fin e) : (p i).toLinearMap.comp (f i).toLinearMap = 1 := by
    ext v
    simp [hf, hp]
  have hsum : ∑ i : Fin e, (f i).toLinearMap.comp (p i).toLinearMap = 1 := by
    ext w
    simp only [LinearMap.sum_apply, LinearMap.comp_apply,
      Representation.IntertwiningMap.toLinearMap_apply, hf, hp, LinearEquiv.symm_apply_apply]
    rw [← map_sum, ← map_sum, LinearMap.sum_single_apply]
    simp
  funext g
  change LinearMap.trace ℂ W (σ g) = (e : ℂ) * LinearMap.trace ℂ V (ρ g)
  calc
    _ = LinearMap.trace ℂ W ((σ g).comp
        (∑ i : Fin e, (f i).toLinearMap.comp (p i).toLinearMap)) := by rw [hsum]; rfl
    _ = ∑ i : Fin e, LinearMap.trace ℂ W
        ((σ g).comp ((f i).toLinearMap.comp (p i).toLinearMap)) := by
      change LinearMap.trace ℂ W ((σ g) *
        (∑ i : Fin e, (f i).toLinearMap.comp (p i).toLinearMap)) = _
      rw [Finset.mul_sum, map_sum]
      rfl
    _ = ∑ i : Fin e, LinearMap.trace ℂ V
        ((p i).toLinearMap.comp ((σ g).comp (f i).toLinearMap)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    _ = ∑ i : Fin e, LinearMap.trace ℂ V (ρ g) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← (f i).isIntertwining' g, ← LinearMap.comp_assoc, hpf]
      rfl
    _ = _ := by simp

/-- Actual isotypy entails an actual natural multiple of the trace character. -/
theorem exists_character_multiple_of_isIsotypicOfType
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (h : IsIsotypicOfType (MonoidAlgebra ℂ G) σ.asModule ρ.asModule) :
    ∃ e : ℕ, σ.character = fun g => (e : ℂ) * ρ.character g := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  letI : Module.Finite (MonoidAlgebra ℂ G) σ.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ (MonoidAlgebra ℂ G) σ.asModule
  obtain ⟨e, ⟨E⟩⟩ := h.linearEquiv_fun
  exact ⟨e, character_eq_multiple_of_moduleEquiv_copies ρ σ e E⟩

namespace CliffordHom.Extension

variable {N : Subgroup G} [N.Normal] {ρ : Representation ℂ N V}
  (P : CliffordHom.Extension N ρ) (σ : Representation ℂ G W)

include P in
/-- The homogeneous restriction character is derived from the actual
projective extension, full irreducibility, and lying above. -/
theorem exists_restriction_character_multiple [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible σ]
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    ∃ e : ℕ, Representation.character (σ.comp N.subtype) =
      fun n => (e : ℂ) * ρ.character n :=
  exists_character_multiple_of_isIsotypicOfType ρ (σ.comp N.subtype)
    (P.restriction_isIsotypicOfType σ hAbove)

include P in
/-- Full Clifford evaluation is bijective without assuming homogeneous
restriction or evaluation bijectivity. -/
theorem evaluation_bijective [Representation.IsIrreducible ρ]
    [Representation.IsIrreducible σ]
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    Function.Bijective (isotypicEvaluation ρ (σ.comp N.subtype)) := by
  obtain ⟨e, he⟩ := P.exists_restriction_character_multiple σ hAbove
  exact isotypicEvaluation_bijective_of_character_multiple ρ (σ.comp N.subtype) e he

/-- The literal Clifford evaluation equivalence on the normal subgroup. -/
def evaluationEquiv [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0) :
    Representation.Equiv
      (Representation.tprod
        (Representation.trivial ℂ N (Representation.IntertwiningMap ρ (σ.comp N.subtype))) ρ)
      (σ.comp N.subtype) :=
  (isotypicEvaluationIntertwiner ρ (σ.comp N.subtype)).ofBijective
    (P.evaluation_bijective σ hAbove)

end CliffordHom.Extension
end Feit
