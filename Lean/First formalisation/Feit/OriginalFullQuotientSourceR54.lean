import Feit.TypeAOriginalQuotientRealizationR48
import Feit.TypeASourceTransportR43
import Feit.E7CoverFullStabilizerR43

/-!
# The prescribed central quotient of an original full-stabilizer realization

The input is an already constructed realization for the literal inflation
of the prescribed quotient character. The old central-quotient construction
keeps its coefficient representations; universality supplies lifts of every
quotient automorphism, and the old action range supplies ambient preimages.
Thus its induced actor is the full character stabilizer. No family outcome,
extension, or full-actor equality is supplied as a published input here.

This is the final all-cover attachment needed by E6ALL-7--9. The E6 branch
producers and their precise source hypotheses remain separate obligations.
-/

noncomputable section
set_option Elab.async false
namespace Feit.OriginalFullQuotientSourceR54

open TypeAOriginalCentralQuotientR48 TypeAOriginalQuotientRealizationR48

variable {U S M : Type} [Group U] [Group S] [Group M]
  [Group.IsPerfect U] [IsCyclic (Subgroup.center U)]
  (C : UniversalPerfectCentralCover U S) (hS : Subgroup.center S = ⊥)
  (rho : OrdinaryIrreducibleCharacter U)
  (P : CyclotomicMatchedPairRealization U rho rho.automorphismStabilizer)
  (W : Subgroup U) (hW : W ≤ Subgroup.center U ⊓ rho.representation.ker)

include C hS in
/-- The induced actor on the literal quotient is exactly the full stabilizer.
The reverse inclusion uses the lift of this very quotient automorphism. -/
theorem quotientActor_eq_full :
    letI := sourceKernelNormal rho W hW
    quotientActor rho P W hW =
      (quotientCharacter rho P W hW).automorphismStabilizer := by
  letI := sourceKernelNormal rho W hW
  letI := ambientKernelNormal rho P W hW
  let Q := realization rho P W hW
  let Cq := C.overCentralQuotient hS (QuotientGroup.mk' W)
    (QuotientGroup.mk'_surjective W)
    (by simpa only [QuotientGroup.ker_mk'] using hW.trans inf_le_left)
  have hchar (u : U) : rho.character u =
      (quotientCharacter rho P W hW).character (Cq.projection u) :=
    (quotientCharacter_inflates rho P W hW u).symm
  apply le_antisymm
  · intro a ha t
    have harange : a ∈ Q.action.range := Q.action_range.symm ▸ ha
    obtain ⟨g, rfl⟩ := harange
    obtain ⟨n, rfl⟩ := Q.normalEquiv.surjective t
    rw [Q.action_on_normal]
    exact Q.pair.theta_invariant (Q.pair.action g) n
  · intro a ha
    have hlift : Cq.automorphismLift a ∈ rho.automorphismStabilizer :=
      (E7CoverFullStabilizerR43.lift_mem_stabilizer_iff Cq rho
        (quotientCharacter rho P W hW) hchar a).mpr ha
    have hrange : Cq.automorphismLift a ∈ P.action.range :=
      P.action_range.symm ▸ hlift
    obtain ⟨omega, homega⟩ := hrange
    have heq : Q.action (QuotientGroup.mk' (ambientKernel rho P W) omega) = a := by
      ext x
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective W x
      change (realization rho P W hW).action
        (QuotientGroup.mk' (ambientKernel rho P W) omega)
        (QuotientGroup.mk' W u) = a (QuotientGroup.mk' W u)
      rw [realization_action_projection, homega]
      exact Cq.automorphismLift_projection a u
    exact Q.action_range ▸ ⟨QuotientGroup.mk' (ambientKernel rho P W) omega, heq⟩

/-- Reindex only the actor of the retained quotient realization. -/
def fullQuotient :
    letI := sourceKernelNormal rho W hW
    CyclotomicMatchedPairRealization (U ⧸ W) (quotientCharacter rho P W hW)
      (quotientCharacter rho P W hW).automorphismStabilizer := by
  letI := sourceKernelNormal rho W hW
  exact (quotientActor_eq_full C hS rho P W hW) ▸ realization rho P W hW

variable (pi : U →* M) (hpi : Function.Surjective pi)
  (hc : pi.ker ≤ Subgroup.center U) (psi : OrdinaryIrreducibleCharacter M)

include hc in
/-- The actual inflated representation kills exactly what is needed for descent.
No trace-kernel recognition premise is added. -/
theorem inflation_kernel_le :
    pi.ker ≤ Subgroup.center U ⊓ (psi.pullback pi hpi).representation.ker := by
  intro u hu
  refine ⟨hc hu, ?_⟩
  change psi.representation (pi u) = 1
  rw [show pi u = 1 from hu, map_one]

/-- Full realization on the prescribed quotient group and prescribed character,
constructed from the SAME original realization of its literal inflation. -/
def prescribedQuotient
    (P : CyclotomicMatchedPairRealization U (psi.pullback pi hpi)
      (psi.pullback pi hpi).automorphismStabilizer) :
    CyclotomicMatchedPairRealization M psi psi.automorphismStabilizer := by
  let rho := psi.pullback pi hpi
  let W := pi.ker
  have hW : W ≤ Subgroup.center U ⊓ rho.representation.ker :=
    inflation_kernel_le pi hpi hc psi
  letI := sourceKernelNormal rho W hW
  let e : U ⧸ W ≃* M := QuotientGroup.quotientKerEquivOfSurjective pi hpi
  have htrace (x : U ⧸ W) :
      (quotientCharacter rho P W hW).character x = psi.character (e x) := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective W x
    exact quotientCharacter_inflates rho P W hW u
  exact TypeASourceTransportR43.onEquiv (fullQuotient C hS rho P W hW)
    psi e htrace psi.automorphismStabilizer
    (TypeASourceTransportR43.stabilizer_map_of_trace psi e htrace)

include C hS pi hpi hc in
/-- A constructed full-stabilizer family descends to every specified central
quotient. This is a composition rule, not an assumed E6 family producer. -/
theorem quotient_fullStabilizer
    (hfull : ∀ rho : OrdinaryIrreducibleCharacter U,
      Nonempty (CyclotomicMatchedPairRealization U rho rho.automorphismStabilizer)) :
    ∀ psi : OrdinaryIrreducibleCharacter M,
      Nonempty (CyclotomicMatchedPairRealization M psi psi.automorphismStabilizer) := by
  intro psi
  obtain ⟨P⟩ := hfull (psi.pullback pi hpi)
  exact ⟨prescribedQuotient C hS pi hpi hc psi P⟩

include C hS pi hpi hc in
/-- Restrict the constructed quotient witness to the exact prescribed outer
subgroup, using the existing R43 theorem without strengthening its inputs. -/
theorem sourceCondition_on_quotient
    (hfull : ∀ rho : OrdinaryIrreducibleCharacter U,
      Nonempty (CyclotomicMatchedPairRealization U rho rho.automorphismStabilizer)) :
    CyclotomicSourceCondition M :=
  TypeASourceTransportR43.sourceCondition_of_fullStabilizer
    (quotient_fullStabilizer C hS pi hpi hc hfull)

end Feit.OriginalFullQuotientSourceR54
