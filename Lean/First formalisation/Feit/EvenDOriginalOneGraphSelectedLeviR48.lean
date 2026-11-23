import Feit.EvenDOriginalOneGraphLeviR48
import Feit.SignedGaloisOperatorFieldR7

/-! The original one-graph statement's SAME ordinary Levi selection.
Unique signed DL preimage and exact covariance derive beta invariance and
Q(chi)<=Q(beta). The actual nonsplit geometric source is then instantiated
at this selected beta, and the retained endpoint returns the original
Levi intersection. The raw source contains no virtual/pair/matched outcome.
Ordinary and geometric input applicability is still a cited obligation. -/
noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalOneGraphSelectedLeviR48
open EvenDOriginalBranchEmbeddingR46
variable {S B : Type} [Group S] [Group B] [Finite S] [Finite B]
  (a : B →* MulAut S) (M : Subgroup S) (b : B →* MulAut M)
  (hab : ∀ z m, (b z m : S)=a z m)
local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm
local notation "N" => EvenDOriginalAmbientFibreR44.normal a
local notation "L" => EvenDOriginalAmbientFibreR44.lower a M b hab

include hab in
theorem original_one_graph_selected_Levi
    (chi : Irr S)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (E : Set (Irr M)) (s : ℕ)
    (hUnique : ∃! beta : Irr M, beta∈E ∧
      ∀ n, chi n=((-1 : cyclotomicClosure)^s * R beta.closureValue n : ℂ))
    (hStable : ∀ z beta, beta∈E → Irr.domainConjugate (b z) beta∈E)
    (hCovariance : ∀ z beta, beta∈E → ∀ n,
      R (Irr.domainConjugate (b z) beta).closureValue n=R beta.closureValue (a z n))
    (hGalois : ∀ beta, beta∈E → ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) n,
      R (fun m => tau (beta.closureValue m)) n=tau (R beta.closureValue n))
    (geometry : ∀ beta : Irr M, beta∈E →
      (∀ n, chi n=((-1 : cyclotomicClosure)^s * R beta.closureValue n : ℂ)) →
      EvenDOriginalPreimageSourceR48.Source N L ⊤
        (EvenDOriginalVirtualMatchedR44.upper a chi)
        (EvenDOriginalVirtualMatchedR44.lowerCharacter a M b hab beta))
    (hproper : M≠⊤) (hcentre : Subgroup.center S=⊥)
    (houter : ∀ z, a z∈(MulAut.conj : S →* MulAut S).range → z=1)
    (hchi : ∀ z n, chi (a z n)=chi n)
    (hfull : ∀ f : fullAmbient chi, ∃ n : S, ∃ z : B,
      f.val=MulAut.conj n * a z)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    ∃ beta : Irr M, beta∈E ∧
      (∀ n, chi n=((-1 : cyclotomicClosure)^s * R beta.closureValue n : ℂ)) ∧
      chi.field≤beta.field ∧
      ∃ P : CyclotomicMatchedPairRealization S chi.realization (fullAmbient chi),
        ∃ f : M ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
          (∀ m, P.normalEquiv ⟨(f m).val,(f m).property.1⟩=(m : S)) ∧
          (∀ m, P.pair.alpha.character (f m)=beta.realization.character m) ∧
          P.pair.alpha.field=beta.field := by
  obtain ⟨beta,hbeta,hunique⟩ := hUnique
  have hfields : chi.field≤beta.field := SignedGaloisOperatorFieldR7.field_le
    R chi beta s hbeta.2 (hGalois beta hbeta.1)
  have hinv (z : B) (m : M) : beta (b z m)=beta m := by
    have he : Irr.domainConjugate (b z) beta=beta := by
      apply hunique _ ⟨hStable z beta hbeta.1,?_⟩
      intro n
      rw [hCovariance z beta hbeta.1 n,← hbeta.2 (a z n),hchi]
    simpa only [Irr.domainConjugate_apply] using
      congrArg (fun rho : Irr M => rho m) he
  obtain ⟨P,f,hcoord,htrace,hfield⟩ :=
    EvenDOriginalOneGraphLeviR48.original_one_graph_full_stabilizer_Levi
      a M b hab chi beta (geometry beta hbeta.1 hbeta.2)
      hproper hcentre houter hchi hinv hfields hfull hBrauer
  exact ⟨beta,hbeta.1,hbeta.2,hfields,P,f,hcoord,htrace,hfield⟩

#check original_one_graph_selected_Levi
end Feit.EvenDOriginalOneGraphSelectedLeviR48
