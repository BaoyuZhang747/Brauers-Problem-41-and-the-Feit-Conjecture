import Feit.InvariantCharacterIntertwiners

/-! Actual operators extending the normal representation, before the factor set. -/

noncomputable section
namespace Feit.InvariantCharacterIntertwiners

open CyclicIrreducibleExtension

variable {A V : Type*} [Group A] [Finite A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
variable (N : Subgroup A) [N.Normal]
  (ρ : Representation ℂ N V) [Representation.IsIrreducible ρ]
variable (hinv : ∀ a : A, ∀ n : N,
  ρ.character (conjugationAction N a n) = ρ.character n)

abbrev normalPart (a : A) : N := CommonLift.normalPart N ⊤ (fullCover N) a

omit [Finite A] in
theorem normalPart_factor (a : A) :
    (normalPart N a : A) * representative N (QuotientGroup.mk' N a) = a :=
  CommonLift.normalPart_factor N ⊤ (fullCover N) a

/-- Extend the determinant-one coset operators by the actual normal representation. -/
def projective (a : A) : (Module.End ℂ V)ˣ :=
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

/-- Pairs of actual group elements and operators implementing their normal action. -/
def implementers : Subgroup (A × (Module.End ℂ V)ˣ) :=
  (CyclicQuotientActionExtension.intertwiningPairs ρ.asGroupHom).comap
    ((conjugationAction N).prodMap (MulAut.conj : (Module.End ℂ V)ˣ →*
      MulAut (Module.End ℂ V)ˣ))

omit [Finite A] [FiniteDimensional ℂ V] [Nontrivial V] [Representation.IsIrreducible ρ] in
theorem normal_implements (n : N) : (n.val, ρ.asGroupHom n) ∈ implementers N ρ := by
  intro m
  change ρ.asGroupHom (n * m * n⁻¹) =
    ρ.asGroupHom n * ρ.asGroupHom m * (ρ.asGroupHom n)⁻¹
  simp

theorem operator_implements (q : A ⧸ N) :
    (representative N q, operator N ρ hinv q) ∈ implementers N ρ := by
  intro n
  exact DFunLike.congr_fun (operator_conjugation N ρ hinv q) n

/-- Covariance follows from the genuine transversal decomposition and chosen intertwiners. -/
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

theorem projective_determinant (a : A) :
    determinant (projective N ρ hinv a) = determinant (ρ.asGroupHom (normalPart N a)) := by
  rw [projective, map_mul, operator_determinant, mul_one]

/-- Every operator determinant is a root of unity, with an explicit positive exponent. -/
theorem projective_determinant_pow (a : A) :
    determinant (projective N ρ hinv a) ^ orderOf (normalPart N a) = 1 := by
  rw [projective_determinant, ← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]

end Feit.InvariantCharacterIntertwiners
