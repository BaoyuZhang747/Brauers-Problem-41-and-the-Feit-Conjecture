import Feit.EvenDOriginalCommonFibreTransportR46
import Feit.EvenDOriginalFullSupplementR46
import Feit.SignedGaloisOperatorFieldR7

/-! Original full-triality assembly after the two constructions have been
conjugated into the same original Levi pair. The two lower characters are
identified by the same ordinary signed-series uniqueness, rather than being
assumed equal. Their actual branch virtual characters are transported to the
full preimages, and the original quotient images imply the full supplement
and the indices. The checked 3 minus 2 construction then produces the virtual
character on the exact diagonal quotient.

The original branch embeddings, transported ordinary-series identities, and
normal cohomological characters are explicit application inputs, supplied by
the preceding source and geometry chains. Full H is not assumed split. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalAlignedCommonVirtualR46
open VirtualDiagonalCentralizer VirtualFiberProduct EvenDTrialityCommonFibreR43
open EvenDOriginalCommonFibreTransportR46 EvenDOriginalFullSupplementR46

variable {A : Type} [Group A] [Finite A]
  (N H L2 L3 : Subgroup A) [N.Normal]
  (Actor2 Actor3 : Subgroup (A ⧸ N))
  (hL2 : L2 ≤ H) (hL3 : L3 ≤ H)
  (hN2 : N ⊓ H ≤ L2) (hN3 : N ⊓ H ≤ L3)
  (himage2 : L2.map (quotientProjection N)=Actor2)
  (himage3 : L3.map (quotientProjection N)=Actor3)
  (hindex2 : Actor2.index=3) (hindex3 : Actor3.index=2)

include himage2 himage3 hindex2 hindex3 in
/-- Both original branch series select one full lower character; its field
and full invariance follow from the ordinary source operator, and the actual
same-fibre induction constructs the coefficient-one quotient character. -/
theorem original_aligned_virtual
    (hC : centralizer N ≤ H) (htriv : centralizer N=⊥)
    (chi : Irr N)
    (hchi : ∀ a : A, ∀ n : N, chi (conjugationAction N a n)=chi n)
    (R : (N.subgroupOf H → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (N → cyclotomicClosure))
    (series : Set (Irr (N.subgroupOf H))) (s : ℕ)
    (hUnique : ∃! theta : Irr (N.subgroupOf H), theta ∈ series ∧
      ∀ n, chi n=((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ))
    (hseries : ∀ (h : H) (theta : Irr (N.subgroupOf H)), theta ∈ series →
      Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) theta ∈ series)
    (hCovariance : ∀ (h : H) (theta : Irr (N.subgroupOf H)), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) theta).closureValue n=
        R theta.closureValue (conjugationAction N h.val n))
    (hGalois : ∀ (theta : Irr (N.subgroupOf H)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n=tau (R theta.closureValue n))
    (theta2 : Irr (N.subgroupOf L2)) (theta3 : Irr (N.subgroupOf L3))
    (hsource2 : pullbackIrr (normalEquiv N H L2 hL2 hN2).symm theta2 ∈ series ∧
      ∀ n, chi n=((-1 : cyclotomicClosure)^s *
        R (pullbackIrr (normalEquiv N H L2 hL2 hN2).symm theta2).closureValue n : ℂ))
    (hsource3 : pullbackIrr (normalEquiv N H L3 hL3 hN3).symm theta3 ∈ series ∧
      ∀ n, chi n=((-1 : cyclotomicClosure)^s *
        R (pullbackIrr (normalEquiv N H L3 hL3 hN3).symm theta3).closureValue n : ℂ))
    (v2 : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N L2))
    (v3 : VirtualCharacter (VirtualDiagonalCentralizer.Ambient N L3))
    (hvalues2 : ∀ z, VirtualCharacter.character v2 z ∈ theta2.field)
    (hvalues3 : ∀ z, VirtualCharacter.character v3 z ∈ theta3.field)
    (hpair2 : characterInnerProduct
      (fun x : N × N.subgroupOf L2 => VirtualCharacter.character v2
        (normalProductInclusion N L2 x)) (fun x => chi x.1 * star (theta2 x.2))=1)
    (hpair3 : characterInnerProduct
      (fun x : N × N.subgroupOf L3 => VirtualCharacter.character v3
        (normalProductInclusion N L3 x)) (fun x => chi x.1 * star (theta3 x.2))=1) :
    ∃ theta : Irr (N.subgroupOf H), theta ∈ series ∧
      (∀ n, chi n=((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
      chi.field ≤ theta.field ∧
      (∀ h : H, ∀ m : N.subgroupOf H,
        theta (conjugationAction (N.subgroupOf H) h m)=theta m) ∧
      ∃ beta : VirtualCharacter (Quotient N H hC),
        (∀ q, VirtualCharacter.character beta q ∈ theta.field) ∧
        characterInnerProduct
          (fun x : N × N.subgroupOf H => VirtualCharacter.character
            (VirtualCharacter.inflate (quotientMap N H hC)
              (quotientMap_surjective N H hC) beta) (normalProductInclusion N H x))
          (fun x => chi x.1 * star (theta x.2))=1 := by
  obtain ⟨theta,htheta,hunique⟩ := hUnique
  have heq2 := hunique _ hsource2
  have heq3 := hunique _ hsource3
  have hfield := SignedGaloisOperatorFieldR7.field_le R chi theta s htheta.2
    (hGalois theta htheta.1)
  have hinv : ∀ h : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) h m)=theta m := by
    intro h m
    have heq : Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) theta=theta := by
      apply hunique _ ⟨hseries h theta htheta.1,?_⟩
      intro n
      calc
        chi n=chi (conjugationAction N h.val n) := (hchi h.val n).symm
        _=((-1 : cyclotomicClosure)^s *
          R theta.closureValue (conjugationAction N h.val n) : ℂ) := htheta.2 _
        _=((-1 : cyclotomicClosure)^s *
          R (Irr.domainConjugate (conjugationAction (N.subgroupOf H) h)
            theta).closureValue n : ℂ) := by rw [hCovariance h theta htheta.1]
    simpa only [Irr.domainConjugate_apply] using
      congrArg (fun eta : Irr (N.subgroupOf H) => eta m) heq
  obtain ⟨w2,hw2,hp2⟩ := exists_original_preimage_virtual N H L2 Actor2
    hL2 hN2 himage2 chi theta2 v2 hvalues2 hpair2
  obtain ⟨w3,hw3,hp3⟩ := exists_original_preimage_virtual N H L3 Actor3
    hL3 hN3 himage3 chi theta3 v3 hvalues3 hpair3
  rw [heq2] at hw2 hp2
  rw [heq3] at hw3 hp3
  obtain ⟨hd2,hd3⟩ := original_common_fibre_indices N H L2 L3 Actor2 Actor3
    hL2 hL3 himage2 himage3 hindex2 hindex3
  obtain ⟨beta,hvalues,hpair⟩ := exists_virtual_on_diagonal_quotient N H hC htriv
    chi theta hchi hinv (preimageActor N H Actor2) (preimageActor N H Actor3)
    (normal_le_preimageActor N H Actor2) (normal_le_preimageActor N H Actor3)
    hd2 hd3 w2 w3 hw2 hw3 hp2 hp3
  exact ⟨theta,htheta.1,htheta.2,hfield,hinv,beta,hvalues,hpair⟩

end Feit.EvenDOriginalAlignedCommonVirtualR46
