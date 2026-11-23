import Feit.OrdinaryParabolicPacketSelectorR6
import Feit.PacketSelectorChosenFactorR6
import Feit.SelfNormalizingSourceSelectorR6

/-! The literal matched parabolic constituent supplies both the selected
character and its multiplicity-one uniqueness. A chosen actual lift factor
then supplies the full stabilizer, and actual coefficient returns supply the
field equality. The marked HC, return and lift/covariance obligations remain
visible; this module does not register any of them as literature inputs. -/

noncomputable section
open scoped Classical
namespace Feit.OrdinaryParabolicFullSelectorR6
open OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6
open OrdinaryParabolicPacketMatchingR6 OrdinaryIntersectionPacketCovarianceR6
open OrdinaryParabolicPacketSelectorR6 SelectorStabilizerGeometryR2

variable {G L : Type} [Group G] [Fintype G] [Group L] [Finite L]
  (P N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  [IsCyclic (P ⧸ N.subgroupOf P)]
  (D : Subgroup L) [D.Normal] [IsCyclic (L ⧸ D)]
  (f : P →* L) (hf : Function.Surjective f)
  (fC : N.subgroupOf P →* D) (hfC : Function.Surjective fC)
  (hsquare : ∀ c : N.subgroupOf P, (fC c : L) = f c.val)
  (rho : Irr G) (psi : Irr L) [Fintype (G ⧸ N →* ℂˣ)]
  (cover : ∀ g : G, ∃ n : N, ∃ p : P, g = (n : G) * (p : G))
  (hself : Nat.card {ell : G ⧸ N →* ℂˣ //
    rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} =
    Nat.card {ell : L ⧸ D →* ℂˣ // psi.twist (ell.comp (QuotientGroup.mk' D)) = psi})
  (htwist : ∀ ell : G ⧸ N →* ℂˣ,
    characterInnerProduct (rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ)
      (inducedCharacterFunction P (fun p => psi (f p))) =
      if rho.twist (ell.comp (QuotientGroup.mk' N)) = rho then 1 else 0)
  (chi : Packet N rho)

theorem selected_full_innerProduct
    (hfactor : ∀ a : automorphisms chi.val, ∃ n : N,
      ∃ b : BKNT.subgroupAutomorphisms (P.subgroupOf N), a.val=MulAut.conj n*b.val ∧
        Irr.automorphism (restrictionHom (P.subgroupOf N) b)
          (selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi) ∈
            packetSet P N D fC hfC psi) :
    SelectorAutomorphismGeometryR2.InnerProduct (automorphisms chi.val)
      (lowerAutomorphisms chi.val (P.subgroupOf N)
        (selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi)) :=
  PacketSelectorChosenFactorR6.full_innerProduct (P.subgroupOf N) chi.val _ _
    (selected_pairing_one P N D f hf fC hfC hsquare rho psi cover hself htwist chi)
    (unique_in_packet P N D f hf fC hfC hsquare rho psi cover hself htwist chi)
    hfactor

variable (hG : BrauerRealisationInput G) (hP : BrauerRealisationInput P)
  (hN : BrauerRealisationInput N) (hC : BrauerRealisationInput (N.subgroupOf P))
  (hL : BrauerRealisationInput L)
  (hreturns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
    (∃ ell : G ⧸ N →* ℂˣ, Irr.galoisConjugate hG sigma rho =
      rho.twist (ell.comp (QuotientGroup.mk' N))) ↔
    (∃ ell : L ⧸ D →* ℂˣ, Irr.galoisConjugate hL sigma psi =
      psi.twist (ell.comp (QuotientGroup.mk' D))))

include hP hN hC hreturns in
theorem selected_field_eq :
    chi.val.field =
      (selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi).field := by
  have he := matching_field_eq P N D f hf fC hfC hsquare rho psi cover hself htwist
    hG hP hN hC hL hreturns chi
  apply he.trans
  symm
  let beta := (matching P N D f hf fC hfC hsquare rho psi cover hself htwist chi).val
  change characterField
    (selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi : P.subgroupOf N → ℂ) =
      characterField (beta : D → ℂ)
  have hv : (selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi :
      P.subgroupOf N → ℂ) = (beta : D → ℂ) ∘ (fun u => fC (intersectionEquiv P N u)) := by
    funext u
    exact (VirtualFiberProduct.pullbackIrr_apply _ _ u).trans
      (OrdinarySurjectiveInflationR6.inflate_apply _ _ _ _)
  rw [hv]
  exact characterField_comp_eq_of_surjective _ _ (hfC.comp (intersectionEquiv P N).surjective)

variable [Group.IsPerfect N] {V : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (R : Representation ℂ N V) [Representation.IsIrreducible R]
  (hchi : ∀ n, R.character n=chi.val n)

include hP hN hC hreturns in
theorem source_selector
    (hnorm : Subgroup.normalizer (P.subgroupOf N : Set N)=P.subgroupOf N)
    (hproper : P.subgroupOf N<⊤)
    (hfactor : ∀ a : automorphisms chi.val, ∃ n : N,
      ∃ b : BKNT.subgroupAutomorphisms (P.subgroupOf N), a.val=MulAut.conj n*b.val ∧
        Irr.automorphism (restrictionHom (P.subgroupOf N) b)
          (selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi) ∈
            packetSet P N D fC hfC psi)
    (hOmega : BrauerRealisationInput (SourceSelectorCoverR2.Cover chi.val R hchi))
    (hLower : BrauerRealisationInput (SourceSelectorCoverR2.lower chi.val R hchi
      (P.subgroupOf N) (selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi))) :
    ∃ Q : CyclotomicMatchedPairRealization N chi.val.realization (automorphisms chi.val),
      ∃ e : P.subgroupOf N ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient),
        (∀ u, Q.normalEquiv ⟨(e u).val,(e u).property.1⟩=u.val) ∧
        (∀ u, Q.pair.alpha.character (e u)=
          selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi u) := by
  apply SelfNormalizingSourceSelectorR6.source_selector chi.val R hchi (P.subgroupOf N)
    (selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi) hnorm
  · have he : R.character ∘ (P.subgroupOf N).subtype =
        (fun u : P.subgroupOf N => chi.val u.val) := funext (fun u => hchi u.val)
    rw [he]
    exact selected_pairing_one P N D f hf fC hfC hsquare rho psi cover hself htwist chi
  · exact selected_full_innerProduct P N D f hf fC hfC hsquare rho psi cover hself htwist
      chi hfactor
  · exact hproper
  · exact le_of_eq (selected_field_eq P N D f hf fC hfC hsquare rho psi cover hself htwist
      chi hG hP hN hC hL hreturns)
  · exact hOmega
  · exact hLower

end Feit.OrdinaryParabolicFullSelectorR6
