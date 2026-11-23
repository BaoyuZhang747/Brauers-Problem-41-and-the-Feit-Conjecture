import Feit.HarishChandraAverageExtensionR32

/-! The actual signed coefficient selects one K-fixed extension.
The arbitrary-virtual pairing theorem is reused by its exact audited private
constant; its determinant proof is neither copied nor repeated. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4EqualVirtualSelectionR35

/-- The original virtual character need not restrict homogeneously to theta. -/
theorem exists_fixed_extension_of_signed_pairing
    {A : Type} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    [IsCyclic (A ⧸ N)] (theta : Irr N)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hQ : BrauerRealisationInput (A ⧸ N))
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (K : IntermediateField ℚ ℂ) (htheta : theta.field ≤ K)
    (beta : VirtualCharacter A) (d : ℤ) (hd : d = 1 ∨ d = -1)
    (hpair : characterInnerProduct (theta : N → ℂ)
      (fun n : N => VirtualCharacter.character beta (n : A)) = (d : ℂ))
    (hbeta : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K tau → VirtualCharacter.galois hA tau beta = beta) :
    ∃ X : CharacterExtensions N theta,
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure K tau → Irr.galoisConjugate hA tau X.val = X.val := by
  let J := {tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure //
    FixesFieldInCyclotomicClosure K tau}
  let sigma : J → (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) := fun j => j.val
  have hfixed : ∀ j : J, FixesFieldInCyclotomicClosure theta.field (sigma j) :=
    fun j z hz => j.property z (htheta hz)
  have hcoprime : d.natAbs.Coprime (Nat.card (A ⧸ N)) := by
    rcases hd with rfl | rfl <;> simp
  let nu : J → (A ⧸ N →* ℂˣ) := fun _ => 1
  have hreturn : ∀ j : J, VirtualCharacter.galois hA (sigma j) beta =
      VirtualCharacter.twist beta ((nu j).comp (QuotientGroup.mk' N)) := by
    intro j
    rw [hbeta j.val j.property]
    apply VirtualCharacter.character_injective
    funext g
    simp only [VirtualCharacter.character_twist, nu, MonoidHom.one_comp,
      MonoidHom.one_apply, Units.val_one, one_mul]
  have hex : ∃ X : CharacterExtensions N theta, ∀ j : J,
      Irr.galoisConjugate hA (sigma j) X.val =
        X.val.twist ((nu j).comp (QuotientGroup.mk' N)) := by
    run_tac
      let declaration := Lean.mkPrivateNameCore `Feit.HarishChandraAverageExtensionR32
        `Feit.HarishChandraAverageExtensionR32.exists_extension_of_pairing
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        exact $(Lean.mkIdent declaration) $(Lean.mkIdent `N) $(Lean.mkIdent `theta) $(Lean.mkIdent `hA) $(Lean.mkIdent `hN) $(Lean.mkIdent `hQ) $(Lean.mkIdent `hinv) $(Lean.mkIdent `sigma) $(Lean.mkIdent `hfixed)
          $(Lean.mkIdent `beta) $(Lean.mkIdent `d) $(Lean.mkIdent `hpair) $(Lean.mkIdent `hcoprime) $(Lean.mkIdent `nu) $(Lean.mkIdent `hreturn)))
  obtain ⟨X, hX⟩ := hex
  refine ⟨X, ?_⟩
  intro tau hfix
  simpa only [sigma, nu, MonoidHom.one_comp, Irr.twist_one] using hX ⟨tau, hfix⟩

end Feit.F4EqualVirtualSelectionR35
