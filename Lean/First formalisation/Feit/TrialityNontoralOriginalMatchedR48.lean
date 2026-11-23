import Feit.TrialityNontoralFiniteLeviConclusionR48
import Feit.TrialityOriginalJoinedMatchedR48

/-! Original non-toral triality Step3 at the matched-pair endpoint. Both
local pairs and the full common return are constructed from the precise
compact-support sources inside this theorem. Original properness and
trivial centralizer are explicit geometric inputs; no extension or matched
pair outcome is a premise. The same lower character and field are retained. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityNontoralOriginalMatchedR48
open CharacterExtensions TrialityCoprimeOriginalComplementR45
open CoprimeMultiplicitySourceGeometryR2

variable {A : Type} [Group A] [Finite A]
  (N H : Subgroup A) [N.Normal] (hcover : N ⊔ H=⊤)
  (chi : Irr N) (theta : Irr (N.subgroupOf H))
  (Em E3 : Subgroup (A ⧸ N))

include hcover in
theorem original_nontoral_matched_from_compact_support
    [IsCyclic (A ⧸ N)] {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (u : actualUpper N Em) (huH : (u : A)∈H)
    (m : ℕ) (hperiod : u^m=1) (horder : orderOf (preimageMap N Em u)=m)
    (hgen : Subgroup.zpowers (preimageMap N Em u)=⊤)
    (Dm : TrialityFiniteLeviOriginalLocalR48.Source
      (N := N) (H := H) (E := Em) (u := u) (huH := huH)
      (k := k) (p := p) (chi := chi) (theta := theta))
    (D3 : TrialityPrimaryFiniteLeviLocalR48.Source N H E3 chi theta (k := k) (p := p))
    (hinvChi : ∀ a n, chi (conjugationAction N a n)=chi n)
    (hinvTheta : ∀ h t, theta (conjugationAction (N.subgroupOf H) h t)=theta t)
    (hcomp : Em.IsComplement' E3)
    (hproper : N ⊓ H<N) (hcentral : Subgroup.centralizer (N : Set A)=⊥) :
    ∃ P : CyclotomicMatchedPairData N H chi.realization (conjugationImage N),
      P.alpha=theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm ∧
      P.alpha.field=theta.field := by
  have hc := TrialityNontoralFiniteLeviConclusionR48.original_nontoral_conclusion_from_compact_support
    N H hcover chi theta Em E3 u huH m hperiod horder hgen Dm D3 hinvChi hinvTheta hcomp
  unfold TrialityNontoralFiniteLeviConclusionR48.Conclusion at hc
  obtain ⟨Xm,Ym,X3,Y3,X,Y,_,_,_,_,hr⟩ := hc
  obtain ⟨P,hP,hfield,_,_⟩ := TrialityOriginalJoinedMatchedR48.same_pair_to_matched
    N H hcover hproper hcentral chi theta X Y (Dm.brauer A) (Dm.brauer H) hr
  exact ⟨P,hP,hfield⟩

#check original_nontoral_matched_from_compact_support
end Feit.TrialityNontoralOriginalMatchedR48
