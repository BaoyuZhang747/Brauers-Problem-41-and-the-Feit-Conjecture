import Feit.TrialityA2OriginalOddMatchedR48
import Feit.TrialityOriginalFullRealizationR48

/-! Original T4 odd-f conclusion on S semidirect its full field/triality
complement. The complement intersection and quotient order are constructed
from the retained original ambient. Series degrees derive invariance; field
recognition derives full Aut(S)_chi, preserving the literal trivial lower. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OddFullOriginalR48
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48
open EvenDTrialityA2InvarianceR44 CoprimeMultiplicitySourceGeometryR2

variable {S : Type} [Group S] [Fintype S] [Nontrivial S]
  (phi : MulAut S) (f : ℕ)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
  (chi : Label → Irr S)
local notation "A" => CyclicAutomorphismAmbient.Ambient phi
local notation "N" => CyclicAutomorphismAmbient.normal phi
local notation "H" => G2OriginalScalarComplementR28.outer phi
local notation "chiN" => fun l => originalCharacter phi (chi l)

include recognition in
theorem original_odd_full_stabilizer
    (hf : Odd f) (q delta : ℤ) (hq : 2≤q) (hdelta : delta=1 ∨ delta= -1)
    (scale : ℚ) (hscale : scale≠0)
    (hdegree : ∀ l, ((chiN l).degree : ℚ)=scale*(degree q delta l : ℚ))
    (hBN : BrauerRealisationInput N)
    (hseriesGalois : ∀ tau l, Irr.galoisConjugate hBN tau (chiN l)∈Set.range chiN)
    (hseriesActor : ∀ a l, Irr.domainConjugate (conjugationAction N a) (chiN l)∈Set.range chiN)
    (hBA : BrauerRealisationInput A) (hBH : BrauerRealisationInput H) :
    ∀ l, ∃ Q : CyclotomicMatchedPairRealization S (chi l).realization (characterStabilizer (chi l)),
      Q.normal ⊓ Q.lower=⊥ ∧
      (∀ t : (Q.normal ⊓ Q.lower : Subgroup Q.ambient), Q.pair.alpha.character t=1) ∧
      Q.pair.alpha.field=⊥ := by
  have hcover : N ⊔ H=⊤ := by
    apply top_unique
    intro a _
    obtain ⟨n,h,rfl⟩ := G2OriginalScalarComplementR28.factor phi a
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left n.property) (Subgroup.mem_sup_right h.property)
  have hcard : Nat.card (A ⧸ N)=3*f := (quotient_card phi).trans recognition.order
  have hinv := full_actor_invariant q delta hq hdelta chiN scale hscale hdegree
    (conjugationAction N) hseriesActor
  intro l
  obtain ⟨P,hP,hfield⟩ := TrialityA2OriginalOddMatchedR48.original_odd_all_three_matched
    N H hcover (G2OriginalScalarComplementR28.normal_inf_outer phi)
    (G2OriginalScalarComplementR28.normal_ne_bot phi)
    (G2OriginalIsolatedOddR29.centralizer_eq_bot phi (3*f) recognition)
    f hf hcard q delta hq hdelta chiN scale hscale hdegree hBN hseriesGalois
    hseriesActor hBA hBH l
  have hphi := generator_invariant phi (chi l) (fun a n => hinv a l n)
  let Q := fullRealization phi (3*f) recognition (chi l) hphi H P
  refine ⟨Q,G2OriginalScalarComplementR28.normal_inf_outer phi,?_,hfield⟩
  intro t
  change P.alpha.character t=1
  rw [hP]
  change (EvenDTrialityA2FieldsR44.line (1 : Subgroup.subgroupOf N H →* ℂˣ)).realization.character
    ((intersectionEquiv N H).symm t)=1
  simp only [Irr.realization_character,EvenDTrialityA2FieldsR44.line_apply,
    MonoidHom.one_apply,Units.val_one]

#check original_odd_full_stabilizer
end Feit.TrialityA2OddFullOriginalR48
