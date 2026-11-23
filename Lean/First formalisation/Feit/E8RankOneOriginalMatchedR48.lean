import Feit.E8RankOneOriginalPairR48
import Feit.E6TwistedTwoHeckeDegreesR46
import Feit.TrialityOriginalJoinedMatchedR48

/-! E8 e7a1: original parabolic pair from its literal two-term induction.
The published degree ratio q yields unequal degrees. We construct the lower
extension once and both upper extensions before all coefficient automorphisms;
their shared return then constructs a matched pair with the literal lower
character and its field. Neither extensions nor return conclusions are inputs.
Identifying this carrier's conjugation image with the original full automorphism
stabilizer remains an explicit caller step. This module does not assert that
the finite E7*A1 centralizer is a direct product or that its Jordan map is the
canonical map of GM4.7.1; the precise original source uses GM4.7.6.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8RankOneOriginalMatchedR48
open E6TwistedTwoCommonReturnR45 MultiplicityOneTheoremR6
open CoprimeMultiplicitySourceGeometryR2

private theorem ordinary_closure {G : Type} [Group G] [Finite G]
    (X : OrdinaryIrreducibleCharacter G) (g : G) :
    (Irr.ofOrdinary X).closureValue g = X.closureCharacter g := by
  apply Subtype.ext
  simp only [Irr.closureValue_coe, OrdinaryIrreducibleCharacter.closureCharacter_coe,
    Irr.coe_ofOrdinary]

theorem original_rank_one_matched
    {A : Type} [Group A] [Finite A] (N H : Subgroup A)
    [N.Normal] [IsCyclic (A ⧸ N)]
    (hcover : N ⊔ H = ⊤) (hproper : N ⊓ H < N)
    (hcentral : Subgroup.centralizer (N : Set A) = ⊥)
    (theta : Irr (N.subgroupOf H))
    (htheta : ∀ a : H, ∀ m : N.subgroupOf H,
      theta (conjugationAction (N.subgroupOf H) a m) = theta m)
    (chi psi : Irr N) (q : ℕ) (hq : 1 < q)
    (hGM : psi.degree = q * chi.degree)
    (hdecomp : inducedCharacterFunction (H.subgroupOf N)
      (intersectionCharacter N H theta) = fun n => chi n + psi n)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hH : BrauerRealisationInput H) :
    ∃ (Y : OrdinaryIrreducibleCharacter H)
      (Xs : Bool → OrdinaryIrreducibleCharacter A),
      (∀ m : N.subgroupOf H, Y.character (m : H) = theta m) ∧
      (∀ b (n : N), (Xs b).character (n : A) = branch chi psi b n) ∧
      ∀ b, ∃ P : CyclotomicMatchedPairData N H
        (branch chi psi b).realization (conjugationImage N),
        P.alpha = theta.realization.pullbackOfEquiv (intersectionEquiv N H).symm ∧
        P.alpha.field = theta.field ∧
        (∀ a : A, (P.upper.character a : ℂ) = (Xs b).character a) ∧
        (∀ h : H, (P.lower.character h : ℂ) = Y.character h) := by
  classical
  have hdegree : chi.degree ≠ psi.degree :=
    E6TwistedTwoHeckeDegreesR46.degree_ne chi psi q 1 hq (by decide)
      (Or.inl (by simpa only [pow_one] using hGM))
  obtain ⟨Y, Xs, hY, hXs, hreturn⟩ :=
    E8RankOneOriginalPairR48.exists_original_pair_over_lower_field
      N H hcover theta htheta chi psi hdegree hdecomp hN hH
  refine ⟨Y, Xs, hY, hXs, ?_⟩
  intro b
  let XX : CharacterExtensions N (branch chi psi b) :=
    ⟨Irr.ofOrdinary (Xs b), fun n => by simpa only [Irr.coe_ofOrdinary] using hXs b n⟩
  let YY : CharacterExtensions (N.subgroupOf H) theta :=
    ⟨Irr.ofOrdinary Y, fun m => by simpa only [Irr.coe_ofOrdinary] using hY m⟩
  obtain ⟨P, hp, hf, hx, hy⟩ := TrialityOriginalJoinedMatchedR48.same_pair_to_matched
    N H hcover hproper hcentral (branch chi psi b) theta XX YY hA hH (by
      intro sigma hfix
      obtain ⟨delta, hdY, hdX⟩ := hreturn sigma hfix
      let line : A ⧸ N →* ℂˣ :=
        (Units.map cyclotomicClosure.subtype.toMonoidHom).comp delta
      refine ⟨line, ?_, ?_⟩
      · intro a
        change (sigma ((Irr.ofOrdinary (Xs b)).closureValue a) : ℂ) = _
        rw [ordinary_closure, hdX b a]
        rfl
      · intro h
        change (sigma ((Irr.ofOrdinary Y).closureValue h) : ℂ) = _
        rw [ordinary_closure, hdY h]
        rfl)
  exact ⟨P, hp, hf, hx, hy⟩

#check original_rank_one_matched
end Feit.E8RankOneOriginalMatchedR48
