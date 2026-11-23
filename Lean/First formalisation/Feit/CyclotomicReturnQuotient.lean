import Feit.CyclotomicMatchedPairs
import Feit.ComponentQuotientDescent
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Common coefficient returns through an actual normal quotient

For `W ≤ N`, Noether's third isomorphism identifies the old outer quotient
with the new one. Pulling the original return character through this actual
equivalence gives the return character downstairs. Surjective representation
descent supplies both representations and preserves the two original matrices.
-/

noncomputable section
namespace Feit.CyclotomicCommonReturn

variable {Ω : Type*} [Group Ω] (N W : Subgroup Ω) [N.Normal] [W.Normal]

/-- The actual third-isomorphism equivalence in the direction used by returns. -/
def normalQuotientEquiv (hWN : W ≤ N) :
    Ω ⧸ N ≃* (Ω ⧸ W) ⧸ N.map (QuotientGroup.mk' W) :=
  (QuotientGroup.quotientQuotientEquivQuotient W N hWN).symm

/-- Its inverse sends the class of an actual representative to its old class. -/
@[simp] theorem normalQuotientEquiv_symm_mk (hWN : W ≤ N) (g : Ω) :
    (normalQuotientEquiv N W hWN).symm
      (QuotientGroup.mk' (N.map (QuotientGroup.mk' W)) (QuotientGroup.mk' W g)) =
      QuotientGroup.mk' N g := rfl

/-- The forward equivalence is the actual double quotient map. -/
@[simp] theorem normalQuotientEquiv_mk (hWN : W ≤ N) (g : Ω) :
    normalQuotientEquiv N W hWN (QuotientGroup.mk' N g) =
      QuotientGroup.mk' (N.map (QuotientGroup.mk' W)) (QuotientGroup.mk' W g) := by
  apply (normalQuotientEquiv N W hWN).symm.injective
  rw [MulEquiv.symm_apply_apply, normalQuotientEquiv_symm_mk]

variable {N W} {H : Subgroup Ω} {r s : ℕ}
  {R : Representation cyclotomicClosure Ω (Fin r → cyclotomicClosure)}
  {S : Representation cyclotomicClosure H (Fin s → cyclotomicClosure)}
  {σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure}

/-- The old return character transported along the actual third isomorphism. -/
def descendedReturnCharacter (P : CyclotomicCommonReturn N H R S σ)
    (W : Subgroup Ω) [W.Normal] (hWN : W ≤ N) :
    (Ω ⧸ W) ⧸ N.map (QuotientGroup.mk' W) →* cyclotomicClosureˣ :=
  P.returnCharacter.comp (normalQuotientEquiv N W hWN).symm.toMonoidHom

@[simp] theorem descendedReturnCharacter_mk (P : CyclotomicCommonReturn N H R S σ)
    (W : Subgroup Ω) [W.Normal] (hWN : W ≤ N) (g : Ω) :
    descendedReturnCharacter P W hWN
      (QuotientGroup.mk' (N.map (QuotientGroup.mk' W)) (QuotientGroup.mk' W g)) =
      P.returnCharacter (QuotientGroup.mk' N g) := rfl

/-- Both quotient representations have the same actual common return, with
unchanged matrices and the transported quotient character. The upper and lower
kernel containments are solely the requirements of representation descent. -/
def descendQuotient (P : CyclotomicCommonReturn N H R S σ)
    (W : Subgroup Ω) [W.Normal] (hWN : W ≤ N)
    (hR : (QuotientGroup.mk' W).ker ≤ R.ker)
    (hS : ((QuotientGroup.mk' W).subgroupMap H).ker ≤ S.ker) :
    CyclotomicCommonReturn (N.map (QuotientGroup.mk' W))
      (H.map (QuotientGroup.mk' W))
      (RepresentationSurjectiveDescent.descend (QuotientGroup.mk' W)
        (QuotientGroup.mk'_surjective W) R hR)
      (RepresentationSurjectiveDescent.descend ((QuotientGroup.mk' W).subgroupMap H)
        ((QuotientGroup.mk' W).subgroupMap_surjective H) S hS) σ where
  returnCharacter := descendedReturnCharacter P W hWN
  upperConjugator := P.upperConjugator
  lowerConjugator := P.lowerConjugator
  upper_return q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W q
    simpa only [cyclotomicRepresentationMatrix,
      RepresentationSurjectiveDescent.descend_apply, descendedReturnCharacter_mk] using
        P.upper_return g
  lower_return q := by
    obtain ⟨h, rfl⟩ := (QuotientGroup.mk' W).subgroupMap_surjective H q
    change (P.lowerConjugator : Matrix (Fin s) (Fin s) cyclotomicClosure) *
        (cyclotomicRepresentationMatrix
          (RepresentationSurjectiveDescent.descend ((QuotientGroup.mk' W).subgroupMap H)
            ((QuotientGroup.mk' W).subgroupMap_surjective H) S hS)
          ((QuotientGroup.mk' W).subgroupMap H h)).map σ =
      (descendedReturnCharacter P W hWN
        (QuotientGroup.mk' (N.map (QuotientGroup.mk' W))
          (QuotientGroup.mk' W (h : Ω))) : cyclotomicClosure) •
        cyclotomicRepresentationMatrix
          (RepresentationSurjectiveDescent.descend ((QuotientGroup.mk' W).subgroupMap H)
            ((QuotientGroup.mk' W).subgroupMap_surjective H) S hS)
          ((QuotientGroup.mk' W).subgroupMap H h) *
        (P.lowerConjugator : Matrix (Fin s) (Fin s) cyclotomicClosure)
    simpa only [cyclotomicRepresentationMatrix,
      RepresentationSurjectiveDescent.descend_apply, descendedReturnCharacter_mk] using
        P.lower_return h

@[simp] theorem descendQuotient_upperConjugator (P : CyclotomicCommonReturn N H R S σ)
    (W : Subgroup Ω) [W.Normal] (hWN : W ≤ N)
    (hR : (QuotientGroup.mk' W).ker ≤ R.ker)
    (hS : ((QuotientGroup.mk' W).subgroupMap H).ker ≤ S.ker) :
    (descendQuotient P W hWN hR hS).upperConjugator = P.upperConjugator := rfl

@[simp] theorem descendQuotient_lowerConjugator (P : CyclotomicCommonReturn N H R S σ)
    (W : Subgroup Ω) [W.Normal] (hWN : W ≤ N)
    (hR : (QuotientGroup.mk' W).ker ≤ R.ker)
    (hS : ((QuotientGroup.mk' W).subgroupMap H).ker ≤ S.ker) :
    (descendQuotient P W hWN hR hS).lowerConjugator = P.lowerConjugator := rfl

end Feit.CyclotomicCommonReturn
