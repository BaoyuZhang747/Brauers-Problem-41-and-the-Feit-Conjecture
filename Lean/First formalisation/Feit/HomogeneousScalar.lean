import Feit.IsotypicEvaluation
import Feit.Ordinary
import Feit.NilpotentAbelianNormal

/-!
# Homogeneous restriction to an abelian subgroup is scalar

The scalar action is derived by surjectivity of the actual isotypic evaluation
map. Faithfulness then makes every abelian normal subgroup central. The
nilpotent group lemma yields the faithful homogeneous-character endpoint.
No primitive-character or monomial-character assertion is assumed here.
-/

noncomputable section
open scoped TensorProduct
namespace Feit

section Scalar

variable {N V W : Type*} [Group N] [Finite N] [IsMulCommutative N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- An actual homogeneous representation of an abelian group acts by scalars.
The isotypic evaluation map supplies the spanning argument. -/
theorem scalar_of_abelian_character_multiple
    (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ]
    (σ : Representation ℂ N W) (m : ℕ)
    (hc : σ.character = fun n => (m : ℂ) * ρ.character n) (n : N) :
    ∃ a : ℂ, σ n = a • (1 : Module.End ℂ W) := by
  obtain ⟨a, ha⟩ := scalar_linearMap_of_commutes ρ (ρ n) (fun t => by
    change ρ n * ρ t = ρ t * ρ n
    rw [← map_mul, ← map_mul]
    exact congrArg ρ (IsMulCommutative.is_comm.comm n t))
  refine ⟨a, LinearMap.ext fun w => ?_⟩
  obtain ⟨z, rfl⟩ := isotypicEvaluation_surjective_of_character_multiple ρ σ m hc w
  change σ n (isotypicEvaluation ρ σ z) = a • isotypicEvaluation ρ σ z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f v =>
    change σ n (f v) = a • f v
    rw [← f.isIntertwining, ha]
    simp
  | add z t hz ht => simp only [map_add, smul_add, hz, ht]

end Scalar

section Faithful

variable {G : Type*} [Group G] [Finite G]

/-- In a faithful ordinary representation, an abelian subgroup with a
homogeneous restriction is central. Normality is not needed for this step. -/
theorem abelian_subgroup_le_center_of_faithful_homogeneous
    (χ : OrdinaryIrreducibleCharacter G) (hf : Function.Injective χ.representation)
    (N : Subgroup G) [IsMulCommutative N]
    (θ : OrdinaryIrreducibleCharacter N) (m : ℕ)
    (hc : ∀ n : N, χ.character (n : G) = (m : ℂ) * θ.character n) :
    N ≤ Subgroup.center G := by
  let : Representation.IsIrreducible θ.representation := θ.irreducible
  intro n hn
  obtain ⟨a, ha⟩ := scalar_of_abelian_character_multiple θ.representation
    (χ.representation.comp N.subtype) m (funext hc) ⟨n, hn⟩
  change χ.representation n = a • (1 : Module.End ℂ (Fin χ.dimension → ℂ)) at ha
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply hf
  rw [map_mul, map_mul, ha]
  ext v
  simp

/-- The faithful nilpotent endpoint uses actual homogeneous restrictions,
with no induction or primitivity assumption in this intermediate lemma. -/
theorem degree_one_of_faithful_nilpotent_homogeneous
    [Group.IsNilpotent G]
    (χ : OrdinaryIrreducibleCharacter G) (hf : Function.Injective χ.representation)
    (hhom : ∀ (N : Subgroup G) [N.Normal],
      ∃ θ : OrdinaryIrreducibleCharacter N, ∃ m : ℕ, 0 < m ∧
        ∀ n : N, χ.character (n : G) = (m : ℂ) * θ.character n) :
    χ.degree = 1 := by
  let : IsMulCommutative G := isMulCommutative_of_nilpotent_abelian_normal_central
    (fun N hN hC => by
      let : N.Normal := hN
      let : IsMulCommutative N := hC
      obtain ⟨θ, m, _, hc⟩ := hhom N
      exact abelian_subgroup_le_center_of_faithful_homogeneous χ hf N θ m hc)
  let : Representation.IsIrreducible χ.representation := χ.irreducible
  simpa [OrdinaryIrreducibleCharacter.degree] using
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative χ.representation

end Faithful
end Feit
