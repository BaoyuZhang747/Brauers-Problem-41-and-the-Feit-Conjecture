import Feit.LocalGlobalCharacterReturns

/-! Literal scalar equations for the cyclic quotient Kummer return.
The integer exponent is constructed from the given quotient generator.
This lets local coefficient embeddings express the character-return equation
without choosing any new realization or assuming nonzero character values. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.CyclicKummerCharacterEquations

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal]
  (g : A ⧸ N) (hg : ∀ x : A ⧸ N, x ∈ Subgroup.zpowers g)

def exponent (a : A) : ℤ :=
  (Subgroup.mem_zpowers_iff.mp (hg (QuotientGroup.mk' N a))).choose

omit [Finite A] in
theorem generator_zpow_exponent (a : A) :
    g ^ exponent N g hg a = QuotientGroup.mk' N a :=
  (Subgroup.mem_zpowers_iff.mp (hg (QuotientGroup.mk' N a))).choose_spec

variable (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (t : cyclotomicClosureˣ)
  (ht : ((t : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K)

theorem line_apply (σ : (IntermediateField.restrict hK).fixingSubgroup) (a : A) :
    ((CyclotomicKummerCocycle.line hg K hK t ht σ)
      (QuotientGroup.mk' N a) : ℂ) =
      ((σ.val (t : cyclotomicClosure) / t : cyclotomicClosure) : ℂ) ^
        exponent N g hg a := by
  rw [← generator_zpow_exponent N g hg a, map_zpow,
    CyclotomicKummerCocycle.line_generator, Units.val_zpow_eq_zpow_val]
  simp only [CyclotomicKummerCocycle.complexRatio, Units.coe_map]
  rw [CyclotomicKummerCocycle.ratio_val]
  rfl

private theorem coe_zpow (x : cyclotomicClosure) (k : ℤ) :
    ((x ^ k : cyclotomicClosure) : ℂ) = (x : ℂ) ^ k :=
  map_zpow₀ cyclotomicClosure.val x k

theorem return_iff (h : BrauerRealisationInput A) (X : Irr A)
    (σ : (IntermediateField.restrict hK).fixingSubgroup) :
    Irr.galoisConjugate h σ.val X = X.twist
      ((CyclotomicKummerCocycle.line hg K hK t ht σ).comp (QuotientGroup.mk' N)) ↔
    ∀ a : A, σ.val (X.closureValue a) = X.closureValue a *
      (σ.val (t : cyclotomicClosure) / t) ^ exponent N g hg a := by
  constructor
  · intro heq a
    apply Subtype.ext
    have hv := congrArg (fun Y : Irr A => Y a) heq
    simpa only [Irr.galoisConjugate_apply, Irr.twist_apply, MonoidHom.comp_apply,
      line_apply N g hg K hK t ht, IntermediateField.coe_mul,
      coe_zpow, Irr.closureValue_coe, mul_comm] using hv
  · intro heq
    ext a
    have hv := congrArg (fun z : cyclotomicClosure => (z : ℂ)) (heq a)
    simpa only [Irr.galoisConjugate_apply, Irr.twist_apply, MonoidHom.comp_apply,
      line_apply N g hg K hK t ht, IntermediateField.coe_mul,
      coe_zpow, Irr.closureValue_coe, mul_comm] using hv

end Feit.CyclicKummerCharacterEquations
