import Feit.TitsLocalTwoCoreR37
import Feit.LinearCharacters

/-! Inflate one actual faithful C4 line through the original local quotient.
The already-derived restriction surjection gives the same complete value field
on the index-two subgroup, without a new lower character choice. -/
noncomputable section
namespace Feit.TitsLocalQuotientLineR37

theorem exists_same_quotient_line
    {H N K : Type*} [Group H] [Finite H] [CommGroup N] [Finite N]
    [Group K] [Finite K] [IsCyclic K]
    (L Q : Subgroup H) [Q.Normal]
    (phi : K →* MulAut N) (e : H ⧸ Q ≃* SemidirectProduct N K phi)
    (hphi : Function.Injective phi) (hNcard : Nat.card N = 5)
    (hKcard : Nat.card K = 4)
    (hindex : L.index = 2) (hQ : IsPGroup 2 Q) (hQcard : Nat.card Q = 1024)
    (fL : L →* SemidirectProduct N K phi) (hfL : Function.Surjective fL)
    (hker : IsPGroup 2 fL.ker) (hkercard : Nat.card fL.ker = 512) :
    ¬ Q ≤ L ∧ L ⊔ Q = ⊤ ∧ ∃ Y : H →* ℂˣ,
      characterField (fun h => (Y h : ℂ)) = cyclotomicField 4 ∧
      characterField (fun l : L => (Y l.val : ℂ)) = cyclotomicField 4 ∧
      (OrdinaryIrreducibleCharacter.ofLinearCharacter (Y.comp L.subtype)).field =
        cyclotomicField 4 := by
  obtain ⟨_, hnot, hsup, hrest⟩ := TitsLocalTwoCoreR37.actual_local_quotient_surjective
    L Q hindex hQ hQcard phi hphi hNcard fL hfL hker hkercard
  refine ⟨hnot, hsup, ?_⟩
  obtain ⟨theta, htheta⟩ := exists_faithful_linearCharacter (G := K)
  have htcard : Nat.card theta.range = 4 := by
    have hi : Function.Injective theta.rangeRestrict := by
      intro a b hab
      exact htheta (congrArg Subtype.val hab)
    rw [← Nat.card_congr (Equiv.ofBijective theta.rangeRestrict
      ⟨hi, theta.rangeRestrict_surjective⟩), hKcard]
  have htfield : characterField (fun k => (theta k : ℂ)) = cyclotomicField 4 := by
    rw [linearCharacter_field_eq_cyclotomic, htcard]
  let f : H →* K := SemidirectProduct.rightHom.comp
    (e.toMonoidHom.comp (QuotientGroup.mk' Q))
  have hf : Function.Surjective f :=
    SemidirectProduct.rightHom_surjective.comp (e.surjective.comp (QuotientGroup.mk'_surjective Q))
  have hfl : Function.Surjective (f.comp L.subtype) :=
    SemidirectProduct.rightHom_surjective.comp (e.surjective.comp hrest)
  let Y := theta.comp f
  have hY : characterField (fun h => (Y h : ℂ)) = cyclotomicField 4 :=
    (characterField_comp_eq_of_surjective (fun k => (theta k : ℂ)) f hf).trans htfield
  have hL : characterField (fun l : L => (Y l.val : ℂ)) = cyclotomicField 4 :=
    (characterField_comp_eq_of_surjective (fun k => (theta k : ℂ)) (f.comp L.subtype) hfl).trans htfield
  refine ⟨Y, hY, hL, ?_⟩
  have heq : (OrdinaryIrreducibleCharacter.ofLinearCharacter (Y.comp L.subtype)).character =
      fun l : L => ((Y.comp L.subtype) l : ℂ) :=
    funext (OrdinaryIrreducibleCharacter.ofLinearCharacter_character (Y.comp L.subtype))
  rw [OrdinaryIrreducibleCharacter.field, heq]
  exact hL

end Feit.TitsLocalQuotientLineR37
