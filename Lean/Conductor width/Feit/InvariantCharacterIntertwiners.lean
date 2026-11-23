import Feit.CyclicIrreducibleExtension
import Feit.CommonLift

/-!
# Determinant-one intertwiners of an invariant irreducible normal character

This is the first construction in exc:virtual-projective. Invariance gives
an actual invertible operator; a complex root corrects its determinant.
The chosen operators are indexed by genuine quotient cosets, with identity
operator at the identity coset. No projective factor law is assumed here.
-/

noncomputable section
namespace Feit.InvariantCharacterIntertwiners

open CyclicIrreducibleExtension

variable {A V : Type*} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
variable (N : Subgroup A) [N.Normal]
  (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ]

def determinant : (Module.End ℂ V)ˣ →* ℂˣ :=
  Units.map (LinearMap.det : Module.End ℂ V →* ℂ)

omit [FiniteDimensional ℂ V] [Nontrivial V] in
@[simp] theorem determinant_coe (t : (Module.End ℂ V)ˣ) :
    (determinant t : ℂ) = LinearMap.det (t : Module.End ℂ V) := rfl

omit [Finite A] [FiniteDimensional ℂ V] [Nontrivial V] [Representation.IsIrreducible ρ] in
theorem scalar_multiple_conjugation (a : A) (t : (Module.End ℂ V)ˣ)
    (ht : ρ.asGroupHom.comp (conjugationAction N a).toMonoidHom =
      (MulAut.conj t).toMonoidHom.comp ρ.asGroupHom) (c : ℂˣ) :
    ρ.asGroupHom.comp (conjugationAction N a).toMonoidHom =
      (MulAut.conj (scalarUnit c * t)).toMonoidHom.comp ρ.asGroupHom := by
  apply MonoidHom.ext
  intro n
  have he := DFunLike.congr_fun ht n
  change ρ.asGroupHom (conjugationAction N a n) = t * ρ.asGroupHom n * t⁻¹ at he
  change ρ.asGroupHom (conjugationAction N a n) =
    (scalarUnit c * t) * ρ.asGroupHom n * (scalarUnit c * t)⁻¹
  rw [he, mul_inv_rev]
  calc
    _ = scalarUnit c * (t * ρ.asGroupHom n * t⁻¹) * (scalarUnit c)⁻¹ := by
      rw [(scalarUnit_commute c (t * ρ.asGroupHom n * t⁻¹)).eq]
      simp [mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- Actual character invariance supplies an intertwiner with determinant one. -/
theorem exists_determinant_one (a : A)
    (hinv : ∀ n : N, ρ.character (conjugationAction N a n) = ρ.character n) :
    ∃ t : (Module.End ℂ V)ˣ,
      ρ.asGroupHom.comp (conjugationAction N a).toMonoidHom =
        (MulAut.conj t).toMonoidHom.comp ρ.asGroupHom ∧ determinant t = 1 := by
  obtain ⟨t, ht⟩ := exists_generator_intertwiner N ρ a hinv
  obtain ⟨c, hc⟩ := exists_unit_root (determinant t)⁻¹
    (show 0 < Module.finrank ℂ V from Module.finrank_pos)
  refine ⟨scalarUnit c * t, scalar_multiple_conjugation N ρ a t ht c, ?_⟩
  apply Units.ext
  change LinearMap.det ((scalarUnit c * t : (Module.End ℂ V)ˣ) : Module.End ℂ V) = 1
  simp only [Units.val_mul, scalarUnit_coe, smul_mul_assoc, one_mul]
  rw [LinearMap.det_smul]
  have hp : (c : ℂ) ^ Module.finrank ℂ V = (determinant t : ℂ)⁻¹ := by
    exact_mod_cast hc
  rw [hp]
  exact inv_mul_cancel₀ (determinant t).ne_zero

omit [Finite A] [N.Normal] in
theorem fullCover : ∀ a : A, ∃ n : N, ∃ u : (⊤ : Subgroup A), a = n.val * u.val :=
  fun a => ⟨1, ⟨a, Subgroup.mem_top _⟩, (one_mul a).symm⟩

def representative (q : A ⧸ N) : A :=
  (CommonLift.representative N ⊤ (fullCover N) q).val

omit [Finite A] in
@[simp] theorem representative_one : representative N 1 = 1 := by
  simp [representative]

omit [Finite A] in
@[simp] theorem representative_quotient (q : A ⧸ N) :
    QuotientGroup.mk' N (representative N q) = q :=
  CommonLift.representative_quotient N ⊤ (fullCover N) q

variable (hinv : ∀ a : A, ∀ n : N,
  ρ.character (conjugationAction N a n) = ρ.character n)

/-- Normalized choice of the determinant-one operator for each actual coset. -/
def operator (q : A ⧸ N) : (Module.End ℂ V)ˣ := by
  classical
  exact if q = 1 then 1 else Classical.choose
    (exists_determinant_one N ρ (representative N q) (hinv (representative N q)))

@[simp] theorem operator_one : operator N ρ hinv 1 = 1 := by
  classical
  simp [operator]

theorem operator_conjugation (q : A ⧸ N) :
    ρ.asGroupHom.comp (conjugationAction N (representative N q)).toMonoidHom =
      (MulAut.conj (operator N ρ hinv q)).toMonoidHom.comp ρ.asGroupHom := by
  classical
  by_cases hq : q = 1
  · subst q
    simp only [representative_one, operator_one, map_one]
    rfl
  · rw [operator, if_neg hq]
    exact (Classical.choose_spec
      (exists_determinant_one N ρ (representative N q) (hinv (representative N q)))).1

@[simp] theorem operator_determinant (q : A ⧸ N) : determinant (operator N ρ hinv q) = 1 := by
  classical
  by_cases hq : q = 1
  · subst q
    rw [operator_one, map_one]
  · rw [operator, if_neg hq]
    exact (Classical.choose_spec
      (exists_determinant_one N ρ (representative N q) (hinv (representative N q)))).2

end Feit.InvariantCharacterIntertwiners
