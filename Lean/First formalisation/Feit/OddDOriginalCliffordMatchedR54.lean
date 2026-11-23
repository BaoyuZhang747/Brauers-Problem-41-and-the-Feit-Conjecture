import Feit.OddDOriginalCliffordSaturationR54
import Feit.OddDOriginalGradedMatchedR54

/-! Same original odd-D packet to the graded matched selector. The actual
finite Clifford restriction and Taylor saturation derive irreducibility
of the canonical packet projector. No irreducibility of that projector,
matched pair, field equality or full actor outcome is an input. Original
incidence, geometry, field separation, properness and Taylor data remain
internal construction obligations. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
namespace Feit.OddDOriginalCliffordMatchedR54
open SelectorStabilizerGeometryR2 OddDOriginalProjectorSeparationR54
open OddDOriginalSupportSaturationR54

variable {D E P N X C A B Z : Type} [Group D] [Fintype E] [Fintype P]
  [Nonempty E] [MulAction D E] [MulAction D P]
  [Group N] [Finite N] [MulAction (MulAut N) X]
  [Fintype C] [Group B] [Finite B] [Group Z]
  (U : X → Subgroup N) (theta : ∀ x, Irr (U x)) (packet : P → Irr N)
  (point : C → X)
  (i : ∀ c, B →* originalLower (U (point c)) (theta (point c)))
  (z : Z →* Subgroup.center B) (lambda : C → Z →* ℂˣ)
  (hClifford : ∀ c p a,
    ((SourceSelectorCoverR2.betaRepresentation
      (packet p).realization.representation (U (point c)) (theta (point c))).comp (i c))
      (z a : B) = (lambda c a : ℂ) • (1 : Module.End ℂ
        (IsotypicStabilizerTraceR2.space
          (packet p).realization.representation (U (point c)) (theta (point c)))))
  (hcomm : ∀ u v : B, ⁅u, v⁆ ∈ Subgroup.center B)
  (hpair : ∀ c (u : B), u ∉ Subgroup.center B →
    ∃ v : B, ∃ a : Z, (z a : B) = ⁅u, v⁆ ∧ lambda c a ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center B).index = d ^ 2)
  (H : Subgroup D) [Fintype H] (c0 : C) (p0 : P)
  (hfree : Function.Injective (fun g : D => g • p0))
  (hpos : 0 < projectorDimension packet (fun c => U (point c))
    (fun c => theta (point c)) c0 p0)
  (hstable : ∀ (h : H) (p : P),
    0 < projectorDimension packet (fun c => U (point c)) (fun c => theta (point c)) c0 p →
    0 < projectorDimension packet (fun c => U (point c)) (fun c => theta (point c)) c0 ((h : D) • p))
  (htotal : (∑ q : C × P, projectorDimension packet (fun c => U (point c))
    (fun c => theta (point c)) q.1 q.2) ≤ Fintype.card H * d)

/-- The original canonical packet representation, its derived irreducible
projector and the same lower intersection furnish the matched realization.
Both positive projector dimension and nonzero original character pairing
refer to this same selected point; neither is a desired selector outcome. -/
theorem original_matched_selector
    (incidence : E → P → Prop) (hone : ∀ e, ∃! p, incidence e p)
    (hequiv : ∀ (d : D) (e : E) (p : P),
      incidence e p → incidence (d • e) (d • p))
    (htrans : ∀ p q : P, ∃ d : D, d • p = q)
    (hcard : Fintype.card E = Fintype.card P)
    (represents : E → X → Prop)
    (horbit : ∀ (e : E) (x y : X), represents e x → represents e y →
      ∃ n : N, (MulAut.conj n) • x = y)
    (hcover : ∀ (p : P) (x : X),
      characterInnerProduct (theta x : U x → ℂ) (fun u => packet p u.val) ≠ 0 →
        ∃ e : E, incidence e p ∧ represents e x)
    (hmap : ∀ (a : MulAut N) (x : X) (n : N), a n ∈ U (a • x) ↔ n ∈ U x)
    (htheta : ∀ (a : MulAut N) (x : X) (u : U x),
      theta (a • x) (OddDOriginalPairActorR54.pairEquiv U hmap a x u) = theta x u)
    (hx : characterInnerProduct (theta (point c0) : U (point c0) → ℂ) (fun u => packet p0 u.val) ≠ 0)
    (hdegree : (theta (point c0)).degree = 1)
    (hproper : originalLower (U (point c0)) (theta (point c0)) < ⊤)
    (hN : BrauerRealisationInput N) :
    letI : Nonempty (Fin (packet p0).realization.dimension) :=
      ⟨⟨0, (packet p0).realization.degree_pos⟩⟩
    letI : Representation.IsIrreducible (packet p0).realization.representation :=
      (packet p0).realization.irreducible
    letI : Representation.IsIrreducible
        (SourceSelectorCoverR2.betaRepresentation (packet p0).realization.representation
          (U (point c0)) (theta (point c0))) :=
      OddDOriginalCliffordSaturationR54.original_projector_irreducible
        packet (fun c => U (point c)) (fun c => theta (point c)) i z lambda
        hClifford hcomm hpair d hindex H c0 p0 hfree hpos hstable htotal c0 p0 hpos
    ∀ (anchor : A → cyclotomicClosure) (atAnchor : A → originalLower (U (point c0)) (theta (point c0)))
    (hanchor : ∀ c,
      (GradedSelectorCharacterR2.beta ((packet p0).realization.representation) (U (point c0)) (theta (point c0))).closureValue (atAnchor c) =
        ((GradedSelectorCharacterR2.beta ((packet p0).realization.representation) (U (point c0)) (theta (point c0))).degree : cyclotomicClosure) * anchor c)
    (galoisPacket : Set (Irr N))
    (hpacket : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ u, sigma ((theta (point c0)).closureValue u) = (theta (point c0)).closureValue u) →
      (∀ c, sigma (anchor c) = anchor c) →
        Irr.galoisConjugate hN sigma (packet p0) ∈ galoisPacket)
    (separationGroup : Subgroup (originalLower (U (point c0)) (theta (point c0))))
    (hseparate : ∀ psi ∈ galoisPacket,
      (∀ b : separationGroup, projectorValue (U (point c0)) (theta (point c0)) psi b.val.val =
        projectorValue (U (point c0)) (theta (point c0)) (packet p0) b.val.val) → psi = packet p0)
    (hOmega : BrauerRealisationInput (ArbitrarySelectorCoverR33.Cover (packet p0) ((packet p0).realization.representation) (fun n => congrFun (Irr.realization_character (packet p0)) n)))
    (hH : BrauerRealisationInput
      (ArbitrarySelectorCoverR33.lower (packet p0) ((packet p0).realization.representation) (fun n => congrFun (Irr.realization_character (packet p0)) n) (U (point c0)) (theta (point c0)))),
    ∃ Q : CyclotomicMatchedPairRealization N (packet p0).realization (automorphisms (packet p0)),
      ∃ e : originalLower (U (point c0)) (theta (point c0)) ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
        (∀ m, Q.normalEquiv ⟨(e m).val, (e m).property.1⟩ = m.val) ∧
        (∀ m, Q.pair.alpha.character (e m) = GradedSelectorCharacterR2.beta ((packet p0).realization.representation) (U (point c0)) (theta (point c0)) m) := by
  letI : Nonempty (Fin (packet p0).realization.dimension) :=
    ⟨⟨0, (packet p0).realization.degree_pos⟩⟩
  letI : Representation.IsIrreducible (packet p0).realization.representation :=
    (packet p0).realization.irreducible
  letI : Representation.IsIrreducible
      (SourceSelectorCoverR2.betaRepresentation (packet p0).realization.representation
        (U (point c0)) (theta (point c0))) :=
    OddDOriginalCliffordSaturationR54.original_projector_irreducible
      packet (fun c => U (point c)) (fun c => theta (point c)) i z lambda
      hClifford hcomm hpair d hindex H c0 p0 hfree hpos hstable htotal c0 p0 hpos
  intro anchor atAnchor hanchor galoisPacket hpacket separationGroup hseparate hOmega hH
  exact OddDOriginalGradedMatchedR54.original_matched_selector
    incidence hone hequiv htrans hcard U theta packet represents horbit hcover hmap htheta
    p0 (point c0) hx (packet p0).realization.representation
    (fun n => congrFun (Irr.realization_character (packet p0)) n)
    hdegree hproper hN anchor atAnchor hanchor galoisPacket hpacket
    separationGroup hseparate hOmega hH

end Feit.OddDOriginalCliffordMatchedR54
