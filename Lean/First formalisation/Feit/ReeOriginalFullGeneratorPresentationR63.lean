import Feit.ReeOriginalFullGeneratorPowersR63
import Feit.ReeOriginalRationalInnerFixedActionR63
import Feit.ReeInnerCharacterStabilizerTransportR63

/-! A same-object presentation bridge for the original pointwise Ree caller.
The full source generator is recognized at its EXACT return exponent r.
The rational conjugator and corrected selected scheme map are original inputs;
target recognition, stabilizer cardinality and selected-power presentation are
constructed. The original Levi point and geometric/series data are untouched. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ReeOriginalFullGeneratorPresentationR63
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeImageNormalizerR8 FiniteModelFixedActionR12
open CyclicCharacterStabilizerR12

/-- The original corrected D.psi has the canonical selected-power presentation
for the same character and the conjugated FULL generator. This is a pointwise
transport certificate; it does not supply the original norm/Lang witness. -/
theorem original_presentation
    {K k : Type} [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
    (D : EvenDTrialityVaryingImagesR55.Data k)
    (gamma F sigmaPrime : End D.G) (r m d wordLength : ℕ)
    (hm : 0 < m) (hd : 0 < d) (hmr : m ∣ r) (hdm : d ∣ m)
    (hReturn : gamma ^ r = F)
    (hDomain : FiniteModelSteinbergR11.Domain K k D.G gamma)
    (a : base k ⟶ D.G.X) (hfa : pointEnd k F a = a)
    (hSeries : (innerHom k D.G a).conj (gamma ^ (r / m)) = sigmaPrime)
    (hSelected : D.psi = sigmaPrime ^ (m / d))
    (chi : Irr (fixedPoints k F)) (hWord : wordLength + 1 = d) :
    let phi0 := fixedAut k D.G K gamma F
      (commute_of_power k D.G gamma F r hReturn) hDomain
    ∀ (A0 : G2OriginalIsolatedOddR29.FieldRecognition phi0 r)
      (hCard : Nat.card (stabilizer phi0 chi) = d),
    let gammaPrime := (innerHom k D.G a).conj gamma
    let newCommute := commute_of_power k D.G gammaPrime F r
      (ReeOriginalRationalInnerFixedActionR63.inner_conj_return
        k D.G gamma F r hReturn a hfa)
    let newDomain := FiniteModelSteinbergConjugateR11.domain_conjugate
      K k D.G gamma hDomain (innerHom k D.G a)
    let phiPrime := fixedAut k D.G K gammaPrime F newCommute newDomain
    Nonempty (G2OriginalIsolatedOddR29.FieldRecognition phiPrime r) ∧
      orderOf phiPrime = r ∧ Nat.card (stabilizer phiPrime chi) = d ∧
      D.psi = gammaPrime ^ (orderOf phiPrime / Nat.card (stabilizer phiPrime chi)) ∧
      wordLength + 1 = Nat.card (stabilizer phiPrime chi) := by
  dsimp only
  intro A0 hCard
  let phi0 := fixedAut k D.G K gamma F
    (commute_of_power k D.G gamma F r hReturn) hDomain
  let gammaPrime := (innerHom k D.G a).conj gamma
  let newCommute := commute_of_power k D.G gammaPrime F r
    (ReeOriginalRationalInnerFixedActionR63.inner_conj_return
      k D.G gamma F r hReturn a hfa)
  let newDomain := FiniteModelSteinbergConjugateR11.domain_conjugate
    K k D.G gamma hDomain (innerHom k D.G a)
  let phiPrime := fixedAut k D.G K gammaPrime F newCommute newDomain
  let e := rationalInner k D.G F a hfa
  change Nonempty (G2OriginalIsolatedOddR29.FieldRecognition phiPrime r) ∧
    orderOf phiPrime = r ∧ Nat.card (stabilizer phiPrime chi) = d ∧
    D.psi = gammaPrime ^ (orderOf phiPrime / Nat.card (stabilizer phiPrime chi)) ∧
    wordLength + 1 = Nat.card (stabilizer phiPrime chi)
  have hPhi : phiPrime = MulAut.congr e phi0 :=
    ReeOriginalRationalInnerFixedActionR63.original_fixedAut
      k D.G K gamma F r hReturn hDomain a hfa
  have Aconj : G2OriginalIsolatedOddR29.FieldRecognition (MulAut.congr e phi0) r :=
    ReeFullGeneratorFieldRecognitionTransportR63.conjugateRecognition e phi0 r A0
  have A : G2OriginalIsolatedOddR29.FieldRecognition phiPrime r := hPhi.symm ▸ Aconj
  have hCardPrime : Nat.card (stabilizer phiPrime chi) = d := by
    calc
      Nat.card (stabilizer phiPrime chi) =
          Nat.card (stabilizer (MulAut.congr e phi0) chi) :=
        congrArg (fun z : MulAut (fixedPoints k F) => Nat.card (stabilizer z chi)) hPhi
      _ = Nat.card (stabilizer phi0 chi) :=
        (ReeInnerCharacterStabilizerTransportR63.stabilizer_card
          (⟨a, hfa⟩ : fixedPoints k F) phi0 chi).symm
      _ = d := hCard
  have hp := ReeOriginalFullGeneratorPowersR63.original_selected_power
    D gamma F sigmaPrime (innerHom k D.G a) r m d hm hd hmr hdm hReturn
    (ReeOriginalRationalInnerFixedActionR63.inner_conj_fixed k D.G F a hfa)
    hSeries hSelected
  have hSelectedPrime : gammaPrime ^ (r / d) = D.psi := hp.2.2.2
  refine ⟨⟨A⟩, A.order, hCardPrime, ?_, hWord.trans hCardPrime.symm⟩
  simpa only [A.order, hCardPrime] using hSelectedPrime.symm

end Feit.ReeOriginalFullGeneratorPresentationR63
