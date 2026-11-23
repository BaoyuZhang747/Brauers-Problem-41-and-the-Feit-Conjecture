import Feit.F4EqualVirtualSelectionR35
import Feit.G2PlusOriginalOddConclusionR29
import Feit.OrdinarySelectedCyclotomicR6

/-! The equal-label F4 upper extension uses the actual complementary quotient
preimages. Signed virtual selection supplies the first local extension, and
retained odd-duality and cyclic joining supply the second and the global one.
The original rationality, invariance, and geometric virtual-character inputs
remain separate application obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4EqualJoinedUpperR35
open CharacterExtensions

/-- A signed coefficient on the exact first preimage gives one fixed global extension. -/
theorem exists_fixed_upper_of_signed_pairing
    {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    [IsCyclic (A ⧸ N)] (theta : Irr N)
    (E0 E3 : Subgroup (A ⧸ N)) (hcomp : E0.IsComplement' E3)
    (hodd : Odd (Nat.card E3)) (hrat : theta.field = ⊥)
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (hA : BrauerRealisationInput A)
    (hB0 : BrauerRealisationInput (quotientPreimage N E0))
    (hN0 : BrauerRealisationInput (N.subgroupOf (quotientPreimage N E0)))
    (hQ0 : BrauerRealisationInput
      ((quotientPreimage N E0) ⧸ N.subgroupOf (quotientPreimage N E0)))
    (hB3 : BrauerRealisationInput (quotientPreimage N E3))
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hK : K ≤ cyclotomicClosure)
    (beta : VirtualCharacter (quotientPreimage N E0)) (d : ℤ)
    (hd : d = 1 ∨ d = -1)
    (hpair : characterInnerProduct
      (normalCharacter N theta (quotientPreimage N E0) (le_quotientPreimage N E0) :
        N.subgroupOf (quotientPreimage N E0) → ℂ)
      (fun n : N.subgroupOf (quotientPreimage N E0) =>
        VirtualCharacter.character beta (n : quotientPreimage N E0)) = (d : ℂ))
    (hbeta : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K tau → VirtualCharacter.galois hB0 tau beta = beta) :
    ∃ Z : CharacterExtensions N theta, Z.val.field ≤ K ∧
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure K tau → Irr.galoisConjugate hA tau Z.val = Z.val := by
  let B0 := quotientPreimage N E0
  let N0 := N.subgroupOf B0
  let theta0 := normalCharacter N theta B0 (le_quotientPreimage N E0)
  let e0 := preimageQuotientEquiv N E0
  letI : IsCyclic (B0 ⧸ N0) :=
    isCyclic_of_surjective e0.symm.toMonoidHom e0.symm.surjective
  have hfield0 : theta0.field = ⊥ :=
    (normalCharacter_field N theta B0 (le_quotientPreimage N E0)).trans hrat
  have hinv0 : ∀ a : B0, ∀ n : N0,
      theta0 (conjugationAction N0 a n) = theta0 n := by
    run_tac
      let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29
        `Feit.G2PlusOriginalOddConclusionR29.normalCharacter_invariant_on_subgroup
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        exact $(Lean.mkIdent declaration) $(Lean.mkIdent `N) $(Lean.mkIdent `B0)
          (le_quotientPreimage $(Lean.mkIdent `N) $(Lean.mkIdent `E0))
          $(Lean.mkIdent `theta) $(Lean.mkIdent `hinv)))
  have htheta0 : theta0.field ≤ K := by rw [hfield0]; exact bot_le
  obtain ⟨X0, hX0⟩ := F4EqualVirtualSelectionR35.exists_fixed_extension_of_signed_pairing
    N0 theta0 hB0 hN0 hQ0 hinv0 K htheta0 beta d hd hpair hbeta
  have hsmall : X0.val.field ≤ K := by
    apply (Irr.field_le_iff_galois_fixed_numberField_r2 hB0 X0.val K hK).mpr
    intro tau
    apply hX0 tau.val
    intro z hz
    exact (IntermediateField.mem_fixingSubgroup_iff _ tau.val).mp tau.property z
      ((IntermediateField.mem_restrict hK z).mpr hz)
  have hlocal : ∃ X : OnPreimage N theta E0, X.val.field ≤ K := ⟨X0, hsmall⟩
  have hglobal : ∃ Z : CharacterExtensions N theta,
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure K tau → Irr.galoisConjugate hA tau Z.val = Z.val := by
    run_tac
      let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29
        `Feit.G2PlusOriginalOddConclusionR29.joined_rational_odd_extension
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        exact $(Lean.mkIdent declaration) $(Lean.mkIdent `N) $(Lean.mkIdent `theta)
          $(Lean.mkIdent `E0) $(Lean.mkIdent `E3) $(Lean.mkIdent `hcomp)
          $(Lean.mkIdent `hodd) $(Lean.mkIdent `hrat) $(Lean.mkIdent `hinv)
          $(Lean.mkIdent `hA) $(Lean.mkIdent `hB3) $(Lean.mkIdent `K) $(Lean.mkIdent `K)
          le_rfl $(Lean.mkIdent `hlocal)))
  obtain ⟨Z, hZ⟩ := hglobal
  refine ⟨Z, ?_, hZ⟩
  apply (Irr.field_le_iff_galois_fixed_numberField_r2 hA Z.val K hK).mpr
  intro tau
  apply hZ tau.val
  intro z hz
  exact (IntermediateField.mem_fixingSubgroup_iff _ tau.val).mp tau.property z
    ((IntermediateField.mem_restrict hK z).mpr hz)

end Feit.F4EqualJoinedUpperR35
