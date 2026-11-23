import Feit.OddDOriginalPacketIncidenceR54
import Feit.OddDOriginalProjectorSeparationR54

/-! The same-pair original odd-D attachment. Actual enriched incidence and
finite-subgroup projector separation derive the actor product and reverse
field inclusion before the retained graded selector is used. The actual
Spin geometry, incidence/counts/support, scalar/packet data, irreducibility
and properness are INTERNAL construction obligations, not published family
outcomes. No matched pair, actor product or reverse field inclusion is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalGradedMatchedR54
open SelectorStabilizerGeometryR2 OddDOriginalProjectorSeparationR54

variable {D E P N X V C : Type} [Group D] [Fintype E] [Fintype P]
  [Nonempty E] [MulAction D E] [MulAction D P]
  [Group N] [Finite N] [MulAction (MulAut N) X]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

/-- Preserve the actual packet character, projector and literal lower-group
intersection while composing the two original deductions with the retained
graded construction. Multiplicity one of theta in chi is not required. -/
theorem original_matched_selector
    (incidence : E → P → Prop) (hone : ∀ e, ∃! p, incidence e p)
    (hequiv : ∀ (d : D) (e : E) (p : P),
      incidence e p → incidence (d • e) (d • p))
    (htrans : ∀ p q : P, ∃ d : D, d • p = q)
    (hcard : Fintype.card E = Fintype.card P)
    (U : X → Subgroup N) (theta : ∀ x, Irr (U x)) (packet : P → Irr N)
    (represents : E → X → Prop)
    (horbit : ∀ (e : E) (x y : X), represents e x → represents e y →
      ∃ n : N, (MulAut.conj n) • x = y)
    (hcover : ∀ (p : P) (x : X),
      characterInnerProduct (theta x : U x → ℂ) (fun u => packet p u.val) ≠ 0 →
        ∃ e : E, incidence e p ∧ represents e x)
    (hmap : ∀ (a : MulAut N) (x : X) (n : N), a n ∈ U (a • x) ↔ n ∈ U x)
    (htheta : ∀ (a : MulAut N) (x : X) (u : U x),
      theta (a • x) (OddDOriginalPairActorR54.pairEquiv U hmap a x u) = theta x u)
    (p : P) (x : X)
    (hx : characterInnerProduct (theta x : U x → ℂ) (fun u => packet p u.val) ≠ 0)
    (R : Representation ℂ N V) [Representation.IsIrreducible R]
    [Representation.IsIrreducible (SourceSelectorCoverR2.betaRepresentation R (U x) (theta x))]
    (hchi : ∀ n, R.character n = packet p n)
    (hdegree : (theta x).degree = 1)
    (hproper : originalLower (U x) (theta x) < ⊤)
    (hN : BrauerRealisationInput N)
    (anchor : C → cyclotomicClosure) (atAnchor : C → originalLower (U x) (theta x))
    (hscalar : ∀ c,
      (GradedSelectorCharacterR2.beta R (U x) (theta x)).closureValue (atAnchor c) =
        ((GradedSelectorCharacterR2.beta R (U x) (theta x)).degree : cyclotomicClosure) * anchor c)
    (galoisPacket : Set (Irr N))
    (hpacket : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ u, sigma ((theta x).closureValue u) = (theta x).closureValue u) →
      (∀ c, sigma (anchor c) = anchor c) →
        Irr.galoisConjugate hN sigma (packet p) ∈ galoisPacket)
    (B : Subgroup (originalLower (U x) (theta x)))
    (hseparate : ∀ psi ∈ galoisPacket,
      (∀ b : B, projectorValue (U x) (theta x) psi b.val.val =
        projectorValue (U x) (theta x) (packet p) b.val.val) → psi = packet p)
    (hOmega : BrauerRealisationInput (ArbitrarySelectorCoverR33.Cover (packet p) R hchi))
    (hH : BrauerRealisationInput
      (ArbitrarySelectorCoverR33.lower (packet p) R hchi (U x) (theta x))) :
    ∃ Q : CyclotomicMatchedPairRealization N (packet p).realization (automorphisms (packet p)),
      ∃ e : originalLower (U x) (theta x) ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
        (∀ m, Q.normalEquiv ⟨(e m).val, (e m).property.1⟩ = m.val) ∧
        (∀ m, Q.pair.alpha.character (e m) = GradedSelectorCharacterR2.beta R (U x) (theta x) m) := by
  have hproduct := OddDOriginalPacketIncidenceR54.original_full_innerProduct
    incidence hone hequiv htrans hcard U theta packet represents horbit hcover hmap htheta p x hx
  have hfield := OddDOriginalProjectorSeparationR54.graded_field_le
    (U x) (theta x) (packet p) hN R hchi hdegree
    anchor atAnchor hscalar galoisPacket hpacket B hseparate
  exact ArbitraryGradedSelectorR52.matched_selector (packet p) R hchi (U x) (theta x)
    hdegree hproduct hproper hfield hOmega hH

end Feit.OddDOriginalGradedMatchedR54
