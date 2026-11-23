import Feit.ModularCyclicExtension
import Feit.CommonLift

/-!
# Actual projective operators from conjugate-module equivalences

This reuses the transversal construction of InvariantProjectiveOperators
over an arbitrary field. The input is an actual representation equivalence
with each conjugate, not equality of modular trace characters. No determinant
normalization, semisimplicity or factor law is assumed at this stage.
-/

noncomputable section
namespace Feit.ModularInvariantProjective

variable {K A V : Type*} [Field K] [Group A] [AddCommGroup V] [Module K V]
  (N : Subgroup A) [N.Normal] (ρ : Representation K N V)

omit [N.Normal] in
theorem fullCover : ∀ a : A, ∃ n : N, ∃ u : (⊤ : Subgroup A), a = n.val * u.val :=
  fun a => ⟨1, ⟨a, Subgroup.mem_top _⟩, (one_mul a).symm⟩

def representative (q : A ⧸ N) : A :=
  (CommonLift.representative N ⊤ (fullCover N) q).val

@[simp] theorem representative_one : representative N 1 = 1 := by
  simp [representative]

@[simp] theorem representative_quotient (q : A ⧸ N) :
    QuotientGroup.mk' N (representative N q) = q :=
  CommonLift.representative_quotient N ⊤ (fullCover N) q

variable (hinv : ∀ a : A, Nonempty (Representation.Equiv ρ
  (ρ.comp (conjugationAction N a).toMonoidHom)))

/-- A normalized choice of genuine intertwiners on the actual quotient. -/
def operator (q : A ⧸ N) : (Module.End K V)ˣ := by
  classical
  exact if q = 1 then 1 else Classical.choose
    (ModularCyclicExtension.exists_generator_intertwiner N ρ (representative N q)
      (hinv (representative N q)))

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
    exact Classical.choose_spec
      (ModularCyclicExtension.exists_generator_intertwiner N ρ (representative N q)
        (hinv (representative N q)))

abbrev normalPart (a : A) : N := CommonLift.normalPart N ⊤ (fullCover N) a

theorem normalPart_factor (a : A) :
    (normalPart N a : A) * representative N (QuotientGroup.mk' N a) = a :=
  CommonLift.normalPart_factor N ⊤ (fullCover N) a

def projective (a : A) : (Module.End K V)ˣ :=
  ρ.asGroupHom (normalPart N a) * operator N ρ hinv (QuotientGroup.mk' N a)

@[simp] theorem projective_one : projective N ρ hinv 1 = 1 := by
  simp [projective, normalPart]

theorem projective_normal_mul (n : N) (a : A) :
    projective N ρ hinv (n.val * a) = ρ.asGroupHom n * projective N ρ hinv a := by
  have hn : QuotientGroup.mk' N n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
  simp only [projective, normalPart, CommonLift.normalPart_mul_left, map_mul,
    hn, one_mul, mul_assoc]

@[simp] theorem projective_normal (n : N) : projective N ρ hinv n.val = ρ.asGroupHom n := by
  simpa using projective_normal_mul N ρ hinv n 1

@[simp] theorem projective_representative (q : A ⧸ N) :
    projective N ρ hinv (representative N q) = operator N ρ hinv q := by
  simp only [projective, representative_quotient]
  have hp : normalPart N (representative N q) = 1 :=
    CommonLift.normalPart_representative N ⊤ (fullCover N) q
  rw [hp, map_one, one_mul]

/-- Actual pairs implementing the normal conjugation action form a subgroup. -/
def implementers : Subgroup (A × (Module.End K V)ˣ) :=
  (CyclicQuotientActionExtension.intertwiningPairs ρ.asGroupHom).comap
    ((conjugationAction N).prodMap (MulAut.conj : (Module.End K V)ˣ →*
      MulAut (Module.End K V)ˣ))

theorem normal_implements (n : N) : (n.val, ρ.asGroupHom n) ∈ implementers N ρ := by
  intro m
  change ρ.asGroupHom (n * m * n⁻¹) =
    ρ.asGroupHom n * ρ.asGroupHom m * (ρ.asGroupHom n)⁻¹
  simp

theorem operator_implements (q : A ⧸ N) :
    (representative N q, operator N ρ hinv q) ∈ implementers N ρ := by
  intro n
  exact DFunLike.congr_fun (operator_conjugation N ρ hinv q) n

theorem projective_implements (a : A) : (a, projective N ρ hinv a) ∈ implementers N ρ := by
  have hp := (implementers N ρ).mul_mem
    (normal_implements N ρ (normalPart N a))
    (operator_implements N ρ hinv (QuotientGroup.mk' N a))
  change ((normalPart N a : A) * representative N (QuotientGroup.mk' N a),
    projective N ρ hinv a) ∈ implementers N ρ at hp
  rw [normalPart_factor] at hp
  exact hp

theorem projective_conjugation (a : A) (n : N) :
    ρ.asGroupHom (conjugationAction N a n) =
      projective N ρ hinv a * ρ.asGroupHom n * (projective N ρ hinv a)⁻¹ :=
  projective_implements N ρ hinv a n

theorem projective_intertwines (a : A) (n : N) :
    projective N ρ hinv a * ρ.asGroupHom n =
      ρ.asGroupHom (conjugationAction N a n) * projective N ρ hinv a := by
  rw [projective_conjugation N ρ hinv a n]
  simp [mul_assoc]

theorem projective_mul_normal (a : A) (n : N) :
    projective N ρ hinv (a * n.val) = projective N ρ hinv a * ρ.asGroupHom n := by
  have ha : a * n.val = (conjugationAction N a n : A) * a := by
    simp [conjugationAction_apply_coe, mul_assoc]
  rw [ha, projective_normal_mul, projective_intertwines]

end Feit.ModularInvariantProjective
