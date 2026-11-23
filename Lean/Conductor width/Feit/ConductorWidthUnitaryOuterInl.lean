import Feit.ConductorWidthUnitaryOuterNonzero
import Feit.CharacterTransport

/-! The nonzero outer trace, stated using restriction along the original
SU3 inclusion. The proved base equivalence identifies that restriction
with restriction to the literal parity kernel. -/

noncomputable section
namespace Feit.ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]

theorem exists_nonzero_odd_trace_of_original_restriction
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Outer q) V)
    (hρ : Representation.IsIrreducible
      (ρ.comp (SemidirectProduct.inl : SU3 q →* Outer q))) :
    ∃ g : Outer q, parity q g ≠ 1 ∧ ρ.character g ≠ 0 := by
  apply exists_nonzero_odd_trace q ρ
  apply (isIrreducible_comp_iff_of_surjective
    (ρ.comp (parity q).ker.subtype) (baseEquiv q).toMonoidHom
      (baseEquiv q).surjective).mp
  exact hρ

end Feit.ConductorWidthUnitary
