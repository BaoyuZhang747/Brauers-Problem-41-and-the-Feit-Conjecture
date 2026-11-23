import Feit.B3MixedOriginalInducedReturnR50
import Feit.MultiplicityOneMackeyR6

/-! The mixed signed sum restricts by the actual product-cover Mackey
formula. Its normal pairing is the original signed induction pairing,
not an assumed irreducible restriction of the whole virtual character. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.B3MixedOriginalSignedRestrictionR50
open B3MixedOriginalInducedReturnR50

variable {A : Type} [Group A] [Finite A]

def normalInduced (N H : Subgroup A) (Y : H →* ℂˣ) : N → ℂ :=
  inducedCharacterFunction (H.subgroupOf N)
    (fun c => (Y ⟨((c : N) : A), c.property⟩ : ℂ))

theorem inducedLine_restriction (N H : Subgroup A) (Y : H →* ℂˣ)
    (cover : ∀ a : A, ∃ n : N, ∃ h : H, a = (n : A) * (h : A)) (n : N) :
    VirtualCharacter.character (inducedLine H Y) (n : A) = normalInduced N H Y n := by
  rw [inducedLine_character]
  have hchar : (OrdinaryIrreducibleCharacter.ofLinearCharacter Y).character =
      (fun h => (Y h : ℂ)) :=
    funext (OrdinaryIrreducibleCharacter.ofLinearCharacter_character Y)
  simpa only [normalInduced, hchar]
    using MultiplicityOneMackeyR6.restrict_induced H N cover
      (OrdinaryIrreducibleCharacter.ofLinearCharacter Y) n

theorem signed_normal_restriction {I : Type*} [Fintype I]
    (N : Subgroup A) (H : I → Subgroup A) (Y : ∀ i, H i →* ℂˣ) (eps : I → ℤ)
    (cover : ∀ i (a : A), ∃ n : N, ∃ h : H i, a = (n : A) * (h : A)) (n : N) :
    VirtualCharacter.character
      (CuspidalSignedVirtualBridgeR29.signedSum eps (fun i => inducedLine (H i) (Y i)))
      (n : A) = ∑ i, (eps i : ℂ) * normalInduced N (H i) (Y i) n := by
  change VirtualCharacter.characterAddHom
    (∑ i, eps i • inducedLine (H i) (Y i)) (n : A) = _
  rw [map_sum]
  simp only [Finset.sum_apply, map_zsmul, Pi.smul_apply, zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (eps i : ℂ) * VirtualCharacter.character (inducedLine (H i) (Y i)) (n : A) = _
  rw [inducedLine_restriction N (H i) (Y i) (cover i)]

theorem original_upper_from_normal_pairing {I : Type*} [Fintype I]
    (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (theta : Irr N)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hQ : BrauerRealisationInput (A ⧸ N))
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (Gamma : Subgroup (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (hfixed : ∀ sigma : Gamma, Irr.galoisConjugate hN sigma.val theta = theta)
    (H : I → Subgroup A) (Y : ∀ i, H i →* ℂˣ) (eps : I → ℤ)
    (cover : ∀ i (a : A), ∃ n : N, ∃ h : H i, a = (n : A) * (h : A))
    (hpair : characterInnerProduct (theta : N → ℂ)
      (fun n => ∑ i, (eps i : ℂ) * normalInduced N (H i) (Y i) n) = 1)
    (nu : Gamma → (A ⧸ N →* ℂˣ))
    (hY : ∀ sigma : Gamma, ∀ i,
      LinearCharacterGalois.coefficient sigma.val (Y i) =
        (((nu sigma).comp (QuotientGroup.mk' N)).comp (H i).subtype) * Y i) :
    ∃ X : CharacterExtensions N theta, ∀ sigma : Gamma,
      Irr.galoisConjugate hA sigma.val X.val =
        X.val.twist ((nu sigma).comp (QuotientGroup.mk' N)) := by
  apply original_signed_upper N theta hA hN hQ hinv Gamma hfixed H Y eps _ nu hY
  simpa only [signed_normal_restriction N H Y eps cover] using hpair

set_option pp.maxSteps 20000 in
#check normalInduced
set_option pp.maxSteps 20000 in
#check inducedLine_restriction
set_option pp.maxSteps 20000 in
#check signed_normal_restriction
set_option pp.maxSteps 20000 in
#check original_upper_from_normal_pairing

end Feit.B3MixedOriginalSignedRestrictionR50
