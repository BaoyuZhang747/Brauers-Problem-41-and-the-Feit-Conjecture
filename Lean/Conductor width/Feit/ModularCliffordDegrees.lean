import Feit.ModularCliffordIrreducibility
import Feit.ProjectiveOperatorCocycle
import Feit.TwistedProjectiveDegrees

/-!
# Actual modular restriction multiplicities and the two-group obstruction

The normal restriction is explicitly a sum of as many copies as the
dimension of its actual Hom space. Its inverse-factor projective Hom action
is proved irreducible, and its cocycle is forced by actual operator units.
The twisted-algebra parity theorem therefore applies to this genuine
restriction multiplicity. No multiplicity formula or projective simplicity
is a premise.
-/

noncomputable section
namespace Feit.ModularCliffordDegrees

open CliffordHom.Extension ProjectiveCochains ProjectiveObstruction
open scoped IsMulCommutative

variable {K G V W : Type*} [Field K] [IsAlgClosed K] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {N : Subgroup G} [N.Normal] {ρ : Representation K N V}
  (P : CliffordHom.Extension N ρ) (σ : Representation K G W)
  [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
  (hAbove : ∃ f : Representation.IntertwiningMap ρ (σ.comp N.subtype), f ≠ 0)

include P hAbove in
theorem restriction_copies_exact :
    Nonempty ((Representation.asModule (σ.comp N.subtype)) ≃ₗ[MonoidAlgebra K N]
      (Fin (Module.finrank K (Multiplicity (ρ := ρ) σ)) → ρ.asModule)) := by
  obtain ⟨n, ⟨E⟩⟩ := ModularCliffordEvaluation.exists_restriction_copies P σ hAbove
  have hn := ModularIsotypicEvaluation.finrank_hom_of_copies ρ (σ.comp N.subtype) n E
  rw [hn]
  exact ⟨E⟩

include P hAbove in
theorem finrank_eq_multiplicity_mul :
    Module.finrank K W = Module.finrank K (Multiplicity (ρ := ρ) σ) * Module.finrank K V := by
  have h := (LinearEquiv.ofBijective
    (ModularIsotypicEvaluation.evaluation ρ (σ.comp N.subtype))
    (ModularCliffordEvaluation.evaluation_bijective P σ hAbove)).finrank_eq
  rw [Module.finrank_tensorProduct] at h
  exact h.symm

include P hAbove in
theorem inverse_factor_isTwoCocycle : IsTwoCocycle (fun q r => (P.factor q r)⁻¹) := by
  let : Nontrivial (Multiplicity (ρ := ρ) σ) :=
    (ModularCliffordIrreducibility.quotientUnit_irreducible P σ hAbove).1
  exact ProjectiveOperatorCocycle.isTwoCocycle_of_units
    (fun q r => (P.factor q r)⁻¹) (P.quotientUnit σ) (by intro q r; simpa using P.quotientUnit_mul σ q r)

omit [IsAlgClosed K] [FiniteDimensional K V] [Representation.IsIrreducible ρ] in
theorem inverse_factor_isNormalized : IsNormalized (fun q r => (P.factor q r)⁻¹) := by
  constructor
  · intro q; simp [P.normalized.1]
  · intro q; simp [P.normalized.2]

variable [Finite G] [IsMulCommutative (G ⧸ N)]

include P hAbove in
theorem multiplicity_is_two_power (hQ : IsPGroup 2 (G ⧸ N)) (hchar : ringChar K ≠ 2) :
    ∃ k : ℕ, Module.finrank K (Multiplicity (ρ := ρ) σ) = 2 ^ k := by
  classical
  let : Fintype (G ⧸ N) := Fintype.ofFinite _
  exact TwistedGroupAlgebra.projective_finrank_is_two_power
    (fun q r => (P.factor q r)⁻¹) (inverse_factor_isTwoCocycle P σ hAbove)
    (inverse_factor_isNormalized P) (fun q => (P.quotientUnit σ q : Module.End K _))
    (by simp) (by intro q r; simpa using P.quotientUnit_mul σ q r)
    (ModularCliffordIrreducibility.quotientUnit_irreducible P σ hAbove) hQ hchar

include P hAbove in
theorem multiplicity_even_of_not_coboundary
    (hQ : IsPGroup 2 (G ⧸ N)) (hchar : ringChar K ≠ 2) (hobs : ¬ IsCoboundary P.factor) :
    Even (Module.finrank K (Multiplicity (ρ := ρ) σ)) := by
  classical
  let : Fintype (G ⧸ N) := Fintype.ofFinite _
  exact TwistedGroupAlgebra.projective_finrank_even_of_not_coboundary
    (fun q r => (P.factor q r)⁻¹) (inverse_factor_isTwoCocycle P σ hAbove)
    (inverse_factor_isNormalized P) (fun q => (P.quotientUnit σ q : Module.End K _))
    (by simp) (by intro q r; simpa using P.quotientUnit_mul σ q r)
    (ModularCliffordIrreducibility.quotientUnit_irreducible P σ hAbove) hQ hchar
    (fun h => hobs (ProjectiveOperatorCocycle.isCoboundary_inv_iff P.factor |>.mp h))

include P hAbove in
theorem factor_coboundary_of_odd_multiplicity
    (hQ : IsPGroup 2 (G ⧸ N)) (hchar : ringChar K ≠ 2)
    (hodd : Odd (Module.finrank K (Multiplicity (ρ := ρ) σ))) : IsCoboundary P.factor := by
  by_contra hobs
  exact (Nat.not_even_iff_odd.mpr hodd)
    (multiplicity_even_of_not_coboundary P σ hAbove hQ hchar hobs)

end Feit.ModularCliffordDegrees
