import Feit.EvenDOriginalOrdinaryPreimageR48
import Feit.EvenDOriginalOneGraphLeviR48

/-! Connect the ordinary normal-comparison input to the SAME original Levi.
The raw source has no selected contraction, virtual, pairing or extension
field. R33 chooses theta, supplies its field/invariance and constructs the
signed Source; literal lower-normal coordinates recover beta on M.
The original D-group, rational Levi, graph lift, properness and full actor
remain explicit application obligations, not conclusions of this adapter. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.EvenDOriginalOneGraphOrdinaryLeviR48
open EvenDOriginalBranchEmbeddingR46 VirtualFiberProduct

variable {S B : Type} [Group S] [Group B] [Finite S] [Finite B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)
local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local notation "N" => EvenDOriginalAmbientFibreR44.normal a
local notation "L" => EvenDOriginalAmbientFibreR44.lower a M b hab
local notation "eM" => EvenDOriginalAmbientFibreR44.lowerNormalEquiv a M b hab

/-- Invariance on the literal lower normal subgroup gives invariance of the
same original M-character under the original B-action. -/
theorem original_lower_invariant
    (theta : Irr ((N).subgroupOf L))
    (hinv : ∀ h : L, ∀ m : (N).subgroupOf L,
      theta (conjugationAction ((N).subgroupOf L) h m)=theta m)
    (z : B) (m : M) :
    pullbackIrr eM theta (b z m)=pullbackIrr eM theta m := by
  let h : L := ⟨SemidirectProduct.inr z,M.one_mem⟩
  have he : conjugationAction ((N).subgroupOf L) h (eM m)=eM (b z m) := by
    apply Subtype.ext
    apply Subtype.ext
    change SemidirectProduct.inr z * SemidirectProduct.inl (m : S) *
      (SemidirectProduct.inr z)⁻¹=SemidirectProduct.inl (b z m : S)
    rw [hab,SemidirectProduct.inl_aut,map_inv]
  simpa only [pullbackIrr_apply,he] using hinv h (eM m)

include hab in
theorem original_one_graph_ordinary_Levi
    (D : EvenDOriginalOrdinaryPreimageR48.RawSource N L ⊤)
    (chi : Irr S)
    (R : ((N).subgroupOf L → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (N → cyclotomicClosure))
    (series : Set (Irr ((N).subgroupOf L))) (s d : ℕ)
    (hSigned : ∃! theta : Irr ((N).subgroupOf L), theta ∈ series ∧
      ∀ n, EvenDOriginalVirtualMatchedR44.upper a chi n=
        ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ))
    (hseries : ∀ (h : L) (theta : Irr ((N).subgroupOf L)), theta ∈ series →
      Irr.domainConjugate (conjugationAction ((N).subgroupOf L) h) theta ∈ series)
    (hCovariance : ∀ (h : L) (theta : Irr ((N).subgroupOf L)), theta ∈ series → ∀ n : N,
      R (Irr.domainConjugate (conjugationAction ((N).subgroupOf L) h) theta).closureValue n=
        R theta.closureValue (conjugationAction N h.val n))
    (hGalois : ∀ (theta : Irr ((N).subgroupOf L)), theta ∈ series →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : N),
        R (fun m => tau (theta.closureValue m)) n=tau (R theta.closureValue n))
    (hComparison : ∀ (theta : Irr ((N).subgroupOf L)), theta ∈ series →
      FiniteBimoduleContractionR8.contract D.normalTrace (theta : _ → ℂ)=
        fun n => (-1 : ℂ)^d * (R theta.closureValue n : ℂ))
    (hproper : M≠⊤) (hcentre : Subgroup.center S=⊥)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1)
    (hchi : ∀ z n, chi (a z n)=chi n)
    (hfull : ∀ f : fullAmbient chi, ∃ n : S, ∃ z : B,
      f.val=MulAut.conj n * a z)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ theta : Irr ((N).subgroupOf L), theta∈series ∧
      (∀ n, EvenDOriginalVirtualMatchedR44.upper a chi n=
        ((-1 : cyclotomicClosure)^s * R theta.closureValue n : ℂ)) ∧
      ∃ beta : Irr M,
        EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta=theta ∧
        chi.field≤beta.field ∧
        ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
          ∃ f : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀ m, P.normalEquiv ⟨(f m).val,(f m).property.1⟩=(m : S)) ∧
            (∀ m, P.pair.alpha.character (f m)=beta.realization.character m) ∧
            P.pair.alpha.field=beta.field := by
  obtain ⟨theta,ht,hs,hfield,hinv,⟨source⟩⟩ := D.exists_selected_source
    R series (EvenDOriginalVirtualMatchedR44.upper a chi) s d hSigned
    (EvenDOriginalVirtualMatchedR44.upper_invariant a chi hchi)
    hseries hCovariance hGalois hComparison
  let beta : Irr M := pullbackIrr eM theta
  have hback : EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta=theta := by
    apply Irr.ext
    intro m
    simp only [EvenDOriginalVirtualMatchedR44.lowerCharacter,beta,
      pullbackIrr_apply,MulEquiv.apply_symm_apply]
  have hfields : chi.field≤beta.field := by
    simpa only [EvenDOriginalVirtualMatchedR44.upper,beta,
      VirtualCentralizer.pullbackIrr_field] using hfield
  have hbeta (z : B) (m : M) : beta (b z m)=beta m :=
    original_lower_invariant a M b hab theta hinv z m
  have source' : EvenDOriginalPreimageSourceR48.Source N L ⊤
      (EvenDOriginalVirtualMatchedR44.upper a chi)
      (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta) := by
    rw [hback]
    exact source
  obtain ⟨P,f,hcoord,htrace,hPfield⟩ :=
    EvenDOriginalOneGraphLeviR48.original_one_graph_full_stabilizer_Levi
      a M b hab chi beta source' hproper hcentre houter hchi hbeta hfields hfull hBrauer
  exact ⟨theta,ht,hs,beta,hback,hfields,P,f,hcoord,htrace,hPfield⟩

#check original_lower_invariant
#check original_one_graph_ordinary_Levi
end Feit.EvenDOriginalOneGraphOrdinaryLeviR48
