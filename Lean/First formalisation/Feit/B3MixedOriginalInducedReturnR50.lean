import Feit.B3MixedOriginalVirtualReturnR50
import Feit.EvenDCommonFibreInductionR43
import Feit.CuspidalSignedVirtualBridgeR29

/-! Actual induction of the mixed carrier lines and their fixed signed sum.
The coefficient return is derived from the inducing lines over the
cyclotomic closure, without extending its automorphism to all of C. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.B3MixedOriginalInducedReturnR50

variable {A : Type} [Group A] [Finite A]

def inducedLine (H : Subgroup A) (Y : H →* ℂˣ) : VirtualCharacter A :=
  EvenDCommonFibreInductionR43.induce H
    (Finsupp.single (Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter Y)) 1)

theorem inducedLine_character (H : Subgroup A) (Y : H →* ℂˣ) :
    VirtualCharacter.character (inducedLine H Y) =
      inducedCharacterFunction H (fun h => (Y h : ℂ)) := by
  rw [inducedLine, EvenDCommonFibreInductionR43.induce_character]
  congr 1
  funext h
  simp only [VirtualCharacter.character_single, Int.cast_one, one_mul,
    Irr.coe_ofOrdinary, OrdinaryIrreducibleCharacter.ofLinearCharacter_character]

theorem inducedLine_closure (H : Subgroup A) (Y : H →* ℂˣ) (a : A) :
    VirtualCharacter.closureCharacter (inducedLine H Y) a =
      inducedCharacterFunctionOver H
        (fun h => (LinearCharacterGalois.closure Y h : cyclotomicClosure)) a := by
  apply Subtype.ext
  rw [VirtualCharacter.closureCharacter_coe, inducedLine_character,
    cyclotomic_inducedCharacterFunction_coe]
  simp only [LinearCharacterGalois.closure_coe]

private theorem induced_twist (H : Subgroup A) (f : H → cyclotomicClosure)
    (ell : A →* cyclotomicClosureˣ) (a : A) :
    inducedCharacterFunctionOver H (fun h => (ell h : cyclotomicClosure) * f h) a =
      (ell a : cyclotomicClosure) * inducedCharacterFunctionOver H f a := by
  letI : Fintype A := Fintype.ofFinite A
  have hs (x : A) :
      inductionSummandOver H (fun h => (ell h : cyclotomicClosure) * f h) a x =
        (ell a : cyclotomicClosure) * inductionSummandOver H f a x := by
    unfold inductionSummandOver
    split_ifs with hx
    · have he : ell (x⁻¹ * a * x) = ell a := by
        simp [map_mul, map_inv, mul_comm, mul_left_comm]
      change (ell (x⁻¹ * a * x) : cyclotomicClosure) * f ⟨x⁻¹ * a * x, hx⟩ = _
      rw [he]
    · exact (mul_zero _).symm
  unfold inducedCharacterFunctionOver
  simp_rw [hs]
  rw [← Finset.mul_sum]
  ac_rfl

theorem inducedLine_closure_return (H : Subgroup A) (Y : H →* ℂˣ)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ell : A →* ℂˣ)
    (hY : LinearCharacterGalois.coefficient sigma Y = (ell.comp H.subtype) * Y)
    (a : A) :
    sigma (VirtualCharacter.closureCharacter (inducedLine H Y) a) =
      (LinearCharacterGalois.closure ell a : cyclotomicClosure) *
        VirtualCharacter.closureCharacter (inducedLine H Y) a := by
  have hf (h : H) : sigma (LinearCharacterGalois.closure Y h : cyclotomicClosure) =
      (LinearCharacterGalois.closure ell h : cyclotomicClosure) *
        (LinearCharacterGalois.closure Y h : cyclotomicClosure) := by
    apply Subtype.ext
    change (LinearCharacterGalois.coefficient sigma Y h : ℂ) = _
    rw [hY]
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Units.val_mul,
      IntermediateField.coe_mul, LinearCharacterGalois.closure_coe, Subgroup.subtype_apply]
  rw [inducedLine_closure, cyclotomic_inducedCharacterFunction_coefficient_conjugate]
  simp_rw [hf]
  exact induced_twist H _ (LinearCharacterGalois.closure ell) a

theorem signed_induction_return {I : Type*} [Fintype I]
    (H : I → Subgroup A) (Y : ∀ i, H i →* ℂˣ) (eps : I → ℤ)
    (hA : BrauerRealisationInput A)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ell : A →* ℂˣ)
    (hY : ∀ i, LinearCharacterGalois.coefficient sigma (Y i) =
      (ell.comp (H i).subtype) * Y i) :
    VirtualCharacter.galois hA sigma
      (CuspidalSignedVirtualBridgeR29.signedSum eps (fun i => inducedLine (H i) (Y i))) =
    VirtualCharacter.twist
      (CuspidalSignedVirtualBridgeR29.signedSum eps (fun i => inducedLine (H i) (Y i))) ell := by
  have he : CuspidalSignedVirtualBridgeR29.complexLine
      (LinearCharacterGalois.closure ell) = ell := by
    apply MonoidHom.ext
    intro a
    apply Units.ext
    exact LinearCharacterGalois.closure_coe ell a
  simpa only [he] using CuspidalSignedVirtualBridgeR29.galois_return
    (AlgHom.id ℚ cyclotomicClosure) eps (fun i => inducedLine (H i) (Y i))
    (fun i a => VirtualCharacter.closureCharacter (inducedLine (H i) (Y i)) a)
    (fun _ _ => rfl) hA sigma.toRingEquiv sigma (fun _ => rfl)
    (LinearCharacterGalois.closure ell)
    (fun i a => inducedLine_closure_return (H i) (Y i) sigma ell (hY i) a)

theorem original_signed_upper {I : Type*} [Fintype I]
    (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)] (theta : Irr N)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hQ : BrauerRealisationInput (A ⧸ N))
    (hinv : ∀ a : A, ∀ n : N, theta (conjugationAction N a n) = theta n)
    (Gamma : Subgroup (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (hfixed : ∀ sigma : Gamma, Irr.galoisConjugate hN sigma.val theta = theta)
    (H : I → Subgroup A) (Y : ∀ i, H i →* ℂˣ) (eps : I → ℤ)
    (hpair : characterInnerProduct (theta : N → ℂ)
      (fun n : N => VirtualCharacter.character
        (CuspidalSignedVirtualBridgeR29.signedSum eps
          (fun i => inducedLine (H i) (Y i))) (n : A)) = 1)
    (nu : Gamma → (A ⧸ N →* ℂˣ))
    (hY : ∀ sigma : Gamma, ∀ i,
      LinearCharacterGalois.coefficient sigma.val (Y i) =
        (((nu sigma).comp (QuotientGroup.mk' N)).comp (H i).subtype) * Y i) :
    ∃ X : CharacterExtensions N theta, ∀ sigma : Gamma,
      Irr.galoisConjugate hA sigma.val X.val =
        X.val.twist ((nu sigma).comp (QuotientGroup.mk' N)) := by
  exact B3MixedOriginalVirtualReturnR50.original_virtual_return N theta hA hN hQ
    hinv Gamma hfixed (CuspidalSignedVirtualBridgeR29.signedSum eps
      (fun i => inducedLine (H i) (Y i))) hpair nu
    (fun sigma => signed_induction_return H Y eps hA sigma.val
      ((nu sigma).comp (QuotientGroup.mk' N)) (hY sigma))

set_option pp.maxSteps 20000 in
#check inducedLine
set_option pp.maxSteps 20000 in
#check inducedLine_character
set_option pp.maxSteps 20000 in
#check inducedLine_closure
set_option pp.maxSteps 20000 in
#check inducedLine_closure_return
set_option pp.maxSteps 20000 in
#check signed_induction_return
set_option pp.maxSteps 20000 in
#check original_signed_upper

end Feit.B3MixedOriginalInducedReturnR50
