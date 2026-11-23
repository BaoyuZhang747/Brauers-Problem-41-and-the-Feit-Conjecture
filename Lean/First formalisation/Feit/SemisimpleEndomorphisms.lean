import Feit.IsotypicEvaluation

/-!
# Detecting ordinary irreducibility using actual endomorphisms

For finite groups over the complex numbers, Maschke projections onto every
submodule show that a nonzero module whose every nonzero equivariant
endomorphism is onto is irreducible. The projection argument is explicit.
-/

namespace Feit

noncomputable section

variable {G W : Type*} [Group G] [Finite G]
variable [AddCommGroup W] [Module ℂ W] [Nontrivial W]

/-- A concrete semisimple endomorphism criterion, proved using actual projections. -/
theorem irreducible_of_endomorphisms_zero_or_surjective
    (σ : Representation ℂ G W)
    (h : ∀ A : Representation.IntertwiningMap σ σ, A = 0 ∨ Function.Surjective A) :
    Representation.IsIrreducible σ := by
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  letI : Nontrivial σ.asModule := σ.asModuleEquiv.toEquiv.nontrivial
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  refine { eq_bot_or_eq_top := ?_ }
  intro S
  obtain ⟨T, hST⟩ := exists_isCompl S
  let π : Module.End (MonoidAlgebra ℂ G) σ.asModule := S.projection T hST
  let A : Representation.IntertwiningMap σ σ :=
    (Representation.IntertwiningMap.equivLinearMapAsModule σ σ).symm π
  obtain hzero | hsurj := h A
  · left
    have hπ : π = 0 := by
      have heq := congrArg (Representation.IntertwiningMap.equivLinearMapAsModule σ σ) hzero
      simpa [A] using heq
    have hr := Submodule.range_projection hST
    change LinearMap.range π = S at hr
    rw [hπ, LinearMap.range_zero] at hr
    exact hr.symm
  · right
    have hπ : Function.Surjective π := hsurj
    have hr := LinearMap.range_eq_top.mpr hπ
    simpa [π] using hr

end
end Feit
