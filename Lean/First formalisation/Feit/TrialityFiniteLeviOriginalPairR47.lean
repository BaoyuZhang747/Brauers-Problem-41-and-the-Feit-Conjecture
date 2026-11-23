import Feit.TrialityCoprimeOriginalVirtualReturnR44
import Feit.ClassicalCompactSupportInterfaceR8
import Feit.FiniteAlternatingCharacterR8
import Feit.FiniteBimoduleContractionR8
import Feit.TensorCharacterNormalization

/-! Original triality Step 2 for an arbitrary Levi character. The actual
finite action on the published compact-support spaces and its normal-only
signed DL comparison construct an integral signed virtual character on the
literal fibre product. Its multiplicity one is derived by contraction, then
the retained ordinary determinant theorem constructs the two extensions on
the same groups. No virtual character, pairing-one or common-return outcome
is a source premise. This needs neither an abelian Levi nor a linear theta.
The actual variety/action and normal DL comparison remain precise source
applications of the manuscript's finite-Levi-action lemma; they are not
inferred from an action on geometric points. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityFiniteLeviOriginalPairR47
open ClassicalCompactSupportInterfaceR8 VirtualDiagonalCentralizer
open CharacterExtensions

variable {k : Type} [Field k] {p : ℕ}
  (C : PublishedCompactSupport k p) (X : Geometry k) (ell : CoefficientPrime p)
  {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
  (action : Ambient N H →* CategoryTheory.Aut X.obj) (s : ℕ)

/-- The signed actual alternating cohomology character on the original fibre. -/
def signedVirtual : VirtualCharacter (Ambient N H) :=
  ((-1 : ℤ)^s) • FiniteAlternatingCharacterR8.virtualCharacter
    (C.dimension X ell) (representation C X ell action) (C.lastDegree X ell)

theorem signed_values (g : Ambient N H) :
    VirtualCharacter.character (signedVirtual C X ell N H action s) g =
      (-1 : ℂ)^s * eulerTrace C X ell action g := by
  simp only [signedVirtual, VirtualCharacter.character_zsmul, Pi.smul_apply,
    zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    FiniteAlternatingCharacterR8.character_values]
  rfl

theorem signed_integer [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hInt : IntegerTraceInput C) (g : Ambient N H) :
    ∃ z : ℤ, VirtualCharacter.character (signedVirtual C X ell N H action s) g = (z : ℂ) := by
  obtain ⟨z,hz⟩ := hInt inferInstance hp inferInstance X ell (Ambient N H) action g
  refine ⟨(-1 : ℤ)^s*z,?_⟩
  rw [signed_values,hz]
  simp

theorem original_normal_pairing (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hcontract : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell action (normalProductInclusion N H x)) (theta : _ → ℂ) =
      fun n => (-1 : ℂ)^s * chi n) :
    characterInnerProduct
      (fun x : N × N.subgroupOf H =>
        VirtualCharacter.character (signedVirtual C X ell N H action s)
          (normalProductInclusion N H x))
      (fun x => chi x.1 * star (theta x.2)) = 1 := by
  letI : Fintype N := Fintype.ofFinite _
  letI : Fintype (N.subgroupOf H) := Fintype.ofFinite _
  rw [characterInnerProduct_comm]
  simp only [signed_values]
  rw [characterInnerProduct_const_mul_right]
  rw [← FiniteBimoduleContractionR8.pairing_conjugate, hcontract]
  rw [characterInnerProduct_const_mul_right]
  have hself : characterInnerProduct (chi : N → ℂ) (chi : N → ℂ) = 1 := by
    simpa only [VirtualCharacter.character_single, Int.cast_one, one_mul,
      Finsupp.single_eq_same] using
      (VirtualCharacter.coefficient_eq_pairing (Finsupp.single chi 1) chi)
  change (-1 : ℂ)^s * ((-1 : ℂ)^s * characterInnerProduct (chi : N → ℂ) (chi : N → ℂ)) = 1
  rw [hself, mul_one, ← mul_pow]
  norm_num

/-- General-Levi T2 extensions, retaining the actual chi, theta and quotient line. -/
theorem original_pair_from_compact_support [IsAlgClosed k] [CharP k p]
    [IsCyclic (A ⧸ N)] (hp : p.Prime) (hInt : IntegerTraceInput C)
    (hcover : N ⊔ H = ⊤) (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hinvChi : ∀ a : A, ∀ n : N, chi (conjugationAction N a n) = chi n)
    (hinvTheta : ∀ h : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) h m) = theta m)
    (hfields : chi.field ≤ theta.field)
    (hcontract : FiniteBimoduleContractionR8.contract
      (fun x => eulerTrace C X ell action (normalProductInclusion N H x)) (theta : _ → ℂ) =
      fun n => (-1 : ℂ)^s * chi n)
    (hBrauer : ∀ (J : Type) [Group J] [Finite J], BrauerRealisationInput J) :
    ∃ X0 : CharacterExtensions N chi,
    ∃ Y0 : CharacterExtensions (N.subgroupOf H) theta,
      ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
        FixesFieldInCyclotomicClosure theta.field tau →
        ∃ lam : (A ⧸ N) →* ℂˣ,
          (∀ g : A, (tau (X0.val.closureValue g) : ℂ) =
            (lam (QuotientGroup.mk' N g) : ℂ) * X0 g) ∧
          (∀ h : H, (tau (Y0.val.closureValue h) : ℂ) =
            (lam (QuotientGroup.mk' N (h : A)) : ℂ) * Y0 h) := by
  apply TrialityCoprimeOriginalVirtualReturnR44.original_cyclic_pair N H hcover chi theta
    hinvChi hinvTheta hfields (signedVirtual C X ell N H action s)
  · intro g
    obtain ⟨z,hz⟩ := signed_integer C X ell N H action s hp hInt g
    rw [hz]
    exact theta.field.intCast_mem z
  · exact original_normal_pairing C X ell N H action s chi theta hcontract
  · exact hBrauer A
  · exact hBrauer H
  · exact hBrauer (Ambient N H)
  · exact hBrauer _
  · exact hBrauer (A ⧸ N)

end Feit.TrialityFiniteLeviOriginalPairR47
