import Feit.CyclicNormReturnExponent
import Feit.CanonicalCyclicExtension

/-! Select the diagonal E7 phase from the same given upper character.
Only A/D is cyclic.  The irreducible restriction to D is constructed from
the original extension over S; neither it nor a desired return is an input. -/

noncomputable section
namespace Feit.E7DiagonalUpperExponentR38

variable {A : Type*} [Group A] [Finite A]

/-- The manuscript's two field hypotheses select one exponent for every
coefficient return, without assuming that A/S is cyclic. -/
theorem exists_same_upper_exponent
    (S D : Subgroup A) [S.Normal] [D.Normal] (hSD : S ≤ D)
    (rho : Irr S) (X : CharacterExtensions S rho) (hA : BrauerRealisationInput A)
    (phi : A) (a B m p : ℕ) [NeZero B] [NeZero p]
    (hgen : ∀ q : A ⧸ D, q ∈ Subgroup.zpowers (QuotientGroup.mk' D phi))
    (hcard : Nat.card (A ⧸ D) = 2 ^ a * m)
    (hfour : 4 ∣ B) (hp : Odd p) (hBp : B.Coprime p)
    (hX : X.val.field ≤ cyclotomicField (B * 2 ^ a * p))
    (hvalues : ∀ d : (D ⊔ Subgroup.zpowers (phi ^ (2 ^ a)) : Subgroup A),
      X (d : A) ∈ cyclotomicField (B * p)) :
    ∃ j : Fin (2 ^ a), ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField (B * p)) sigma →
      ∃ ell : A ⧸ D →* ℂˣ,
        Irr.galoisConjugate hA sigma X.val =
          X.val.twist (ell.comp (QuotientGroup.mk' D)) ∧
        ell (QuotientGroup.mk' D phi) =
          CyclotomicKummerCocycle.complexRatio
            (CyclicNormReturnExponent.rootUnit a
              (CanonicalCyclicExtension.primitiveRoot_isPrimitive (B * 2 ^ a)) ^
                (j : ℕ)) sigma := by
  let theta : Irr D := (CharacterExtensions.restriction S rho D hSD X).val
  let XD : CharacterExtensions D theta := ⟨X.val, fun d =>
    (CharacterExtensions.restriction_apply S rho D hSD X d).symm⟩
  have htheta : theta.field ≤ cyclotomicField (B * p) := by
    apply characterField_le_iff.mpr
    intro d
    change (CharacterExtensions.restriction S rho D hSD X) d ∈ _
    rw [CharacterExtensions.restriction_apply]
    exact hvalues ⟨(d : A),
      (show D ≤ D ⊔ Subgroup.zpowers (phi ^ (2 ^ a)) from le_sup_left) d.property⟩
  obtain ⟨j, hj⟩ := CyclicNormReturnExponent.exists_exponent a
    (CanonicalCyclicExtension.primitiveRoot_isPrimitive (B * 2 ^ a))
    D theta XD hA phi hgen m hcard hfour hp hBp htheta hX hvalues
  refine ⟨j, ?_⟩
  intro sigma hfix
  let hK := (CyclicNormGeneratorLift.base_le a (B := B) (p := p)).trans
    (CyclicNormGeneratorLift.ambient_le a)
  let delta : (IntermediateField.restrict hK).fixingSubgroup :=
    ⟨sigma, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      (fun z hz => hfix z ((IntermediateField.mem_restrict hK z).mp hz))⟩
  let ell := CyclicNormExtensionReturns.returnLine D theta XD
    (cyclotomicField (B * p)) hK htheta hA delta
  refine ⟨ell, ?_, ?_⟩
  · have he := congrArg (fun Z : CharacterExtensions D theta => Z.val)
      (CyclicNormExtensionReturns.returnLine_smul D theta XD
        (cyclotomicField (B * p)) hK htheta hA delta)
    exact he.symm
  · have he := congrArg (fun L => L delta (QuotientGroup.mk' D phi)) hj
    exact he.trans (CyclotomicKummerCocycle.line_generator hgen
      (cyclotomicField (B * p)) hK _ _ delta)

end Feit.E7DiagonalUpperExponentR38
