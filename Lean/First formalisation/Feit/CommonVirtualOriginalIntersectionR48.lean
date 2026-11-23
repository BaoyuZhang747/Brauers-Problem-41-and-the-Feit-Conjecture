import Feit.CommonVirtualMatchedR43

/-! Retain the original normal/intersection coordinates from the existing
virtual-to-matched construction. Its literal lower character was already
returned by CommonVirtualMatchedR43; this bridge exports that identity and
the exact Levi intersection instead of retaining only the field equality.
This is an internal consumer of a constructed virtual, not a source axiom. -/
noncomputable section
set_option Elab.async false
namespace Feit.CommonVirtualOriginalIntersectionR48
open CentralCocycleExtension CoprimeMultiplicitySourceGeometryR2 CocycleCoverGeometryR2

theorem exists_original_intersection
    {A : Type} [Group A] [Finite A] (N H : Subgroup A) [N.Normal]
    (hcover : N ⊔ H=⊤) (hproper : N ⊓ H<N)
    (hC : Subgroup.centralizer (N : Set A)≤H)
    (chi : Irr N) (theta : Irr (N.subgroupOf H))
    (hinv : ∀ a : A, ∀ n : N, chi (conjugationAction N a n)=chi n)
    (hinvLower : ∀ h : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) h m)=theta m)
    (hfields : chi.field≤theta.field)
    (v : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC))
    (hvalues : ∀ q, VirtualCharacter.character v q∈theta.field)
    (hpair : characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character
        (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
          (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) v)
        (VirtualDiagonalCentralizer.normalProductInclusion N H x))
      (fun x => chi x.1 * star (theta x.2))=1)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ D : CyclotomicMatchedPairRealization N chi.realization (conjugationImage N),
      ∃ f : (N ⊓ H : Subgroup A) ≃* (D.normal ⊓ D.lower : Subgroup D.ambient),
        (∀ m, D.normalEquiv ⟨(f m).val,(f m).property.1⟩=⟨m.val,m.property.1⟩) ∧
        (∀ m, D.pair.alpha.character (f m)=theta.realization.character ((intersectionEquiv N H).symm m)) ∧
        D.pair.alpha.field=theta.field := by
  obtain ⟨Z,cZ,fZ,alpha,_,_,_,_,_,_,haction,P,hP,hfield⟩ :=
    CommonVirtualMatchedR43.exists_matched_from_virtual N H hcover hproper hC
      chi theta hinv hinvLower hfields v hvalues hpair hBrauer
  letI : CommGroup Z := cZ
  letI : Finite Z := fZ
  let D : CyclotomicMatchedPairRealization N chi.realization (conjugationImage N) := {
    ambient := Extension N alpha
    normal := normal N alpha
    lower := lower N alpha H
    normalEquiv := (normalEquiv N alpha).symm
    actionGroup := conjugationImage (normal N alpha)
    pair := P
    action_image := haction }
  refine ⟨D,(originalIntersectionEquiv N alpha H).symm,?_,?_,hfield⟩
  · intro m
    apply Subtype.ext
    exact normalEquiv_symm_base N alpha _
  · intro m
    change P.alpha.character ((originalIntersectionEquiv N alpha H).symm m)=_
    rw [hP]
    change theta.realization.character ((intersectionEquiv N H).symm
      (originalIntersectionEquiv N alpha H ((originalIntersectionEquiv N alpha H).symm m)))=_
    rw [MulEquiv.apply_symm_apply]

end Feit.CommonVirtualOriginalIntersectionR48
