import Feit.G2OriginalEvenMatchedPairR28
import Feit.G2OriginalRationalTwoMatchedPairR28

/-! The original principal-series conclusion for all six G2 labels. The
accepted scalar/rational and nonrational branches retain the prescribed
character and full actual inertia. The label is recovered from the original
principal-series dictionary; no matched-pair existence is a premise. -/
set_option Elab.async false
noncomputable section
namespace Feit.G2OriginalPrincipalMatchedR28
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient G2OriginalScalarComplementR28

private theorem point_label_realization {X : Type*} [Group X] (sigma : X →* X)
    (recognition : fixed sigma 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
    (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma (2 * f))]
    (D : FlagGeometry sigma f (Nat.mul_pos (by decide) hf)) (hq : 1 < (3 : ℚ) ^ f)
    (A : AutomorphismRecognition sigma f (Nat.mul_pos (by decide) hf))
    (R : PrimitiveRecognition sigma f (Nat.mul_pos (by decide) hf) D hq)
    (hcard : Nat.card (fixed sigma (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hBA : BrauerRealisationInput (Ambient (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))))
    (hBH : ∀ H : Subgroup (Ambient (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))),
      BrauerRealisationInput H)
    (hBAfield : BrauerRealisationInput (Ambient ((automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) ^ 2)))
    (hBHfield : BrauerRealisationInput (outer ((automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)) ^ 2)))
    (hoddcase : Odd f → Nonempty (CyclotomicMatchedPairRealization (fixed sigma (2 * f))
      (R.character (.inr true)).realization ⊤))
    (l : G2PrincipalSimpleExhaustionR27.Label) :
    Nonempty (CyclotomicMatchedPairRealization (fixed sigma (2 * f)) (R.character l).realization
      (characterStabilizer (R.character l))) := by
  have hBo : BrauerRealisationInput
      (outer (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))) :=
    hBH (outer (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf)))
  rcases l with ⟨a, b⟩ | b
  · by_cases hab : a = b
    · have heq : Nonempty (CyclotomicMatchedPairRealization (fixed sigma (2 * f))
          (R.character (.inl (a, a))).realization
          (characterStabilizer (R.character (.inl (a, a))))) :=
        ⟨G2OriginalScalarMatchedPairR28.equal_realization
          sigma f (Nat.mul_pos (by decide) hf) D hq R A a (hBA := hBA) (hBH := hBo)⟩
      simpa only [hab] using heq
    · exact ⟨G2OriginalScalarMatchedPairR28.mixed_realization
        sigma f (Nat.mul_pos (by decide) hf) D hq R A a b hab hBAfield hBHfield⟩
  · cases b with
    | false =>
      rcases Nat.even_or_odd f with heven | hodd
      · rw [G2OriginalRationalTwoMatchedPairR28.two_inertia sigma f (Nat.mul_pos (by decide) hf) D hq R A false]
        let H : Subgroup (Ambient (automorphism sigma (2 * f) (Nat.mul_pos (by decide) hf))) :=
          CyclicNormCarrier.carrier
            (G2OriginalTrivialLowerR28.lower sigma recognition f hf)
            (G2OriginalTrivialLowerR28.element sigma recognition f hf)
        have hBc : BrauerRealisationInput H := hBH H
        exact G2OriginalEvenMatchedPairR28.exists_original_even_matched
          sigma recognition f hf D hq A heven R hcard (hBA := hBA) (hBH := hBc)
      · exact ⟨G2OriginalRationalTwoMatchedPairR28.odd_false_realization
          sigma f (Nat.mul_pos (by decide) hf) D hq R A hodd (hBA := hBA) (hBH := hBo)⟩
    | true =>
      rcases Nat.even_or_odd f with heven | hodd
      · exact ⟨G2OriginalRationalTwoMatchedPairR28.even_true_realization
          sigma f (Nat.mul_pos (by decide) hf) D hq R A heven (hBA := hBA) (hBH := hBo)⟩
      · rw [G2OriginalRationalTwoMatchedPairR28.two_inertia sigma f (Nat.mul_pos (by decide) hf) D hq R A true]
        exact hoddcase hodd

theorem label_realization
    (F L : Type) [instF : Field F] [instFinF : Fintype F]
    [instL : Field L] [instAlg : Algebra F L] [instClosed : IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hFinite : FiniteModelSteinbergGeneralR11.FiniteFixedStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (recognition : fixed (pointEnd L sigma) 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
    (f : ℕ) (hf : 0 < f)
    [instFinS : Fintype (fixed (pointEnd L sigma) (2 * f))]
    (D : FlagGeometry (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (hq : 1 < (3 : ℚ) ^ f)
    (A : AutomorphismRecognition (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (R : PrimitiveRecognition (pointEnd L sigma) f (Nat.mul_pos (by decide) hf) D hq)
    (hcard : Nat.card (fixed (pointEnd L sigma) (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))), BrauerRealisationInput H)
    (hBAfield : BrauerRealisationInput (Ambient ((automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf)) ^ 2)))
    (hBHfield : BrauerRealisationInput (outer ((automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf)) ^ 2)))
    (l : G2PrincipalSimpleExhaustionR27.Label) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) (2 * f))
      (R.character l).realization (characterStabilizer (R.character l))) := by
  have hoddcase (hodd : Odd f) :=
    @G2OriginalOddMatchedPairR28.exists_original_odd_matched
      F L instF instFinF instL instAlg instClosed G sigma hLang hFinite hDomain recognition
      f hf hodd instFinS D hq A R hcard hBA hBH
  exact point_label_realization (pointEnd L sigma) recognition f hf D hq A R hcard hBA hBH
    hBAfield hBHfield hoddcase l

theorem principal_realization
    (F L : Type) [instF : Field F] [instFinF : Fintype F]
    [instL : Field L] [instAlg : Algebra F L] [instClosed : IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hFinite : FiniteModelSteinbergGeneralR11.FiniteFixedStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (recognition : fixed (pointEnd L sigma) 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
    (f : ℕ) (hf : 0 < f)
    [instFinS : Fintype (fixed (pointEnd L sigma) (2 * f))]
    (D : FlagGeometry (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (hq : 1 < (3 : ℚ) ^ f)
    (A : AutomorphismRecognition (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (R : PrimitiveRecognition (pointEnd L sigma) f (Nat.mul_pos (by decide) hf) D hq)
    (hcard : Nat.card (fixed (pointEnd L sigma) (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf))), BrauerRealisationInput H)
    (hBAfield : BrauerRealisationInput (Ambient ((automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf)) ^ 2)))
    (hBHfield : BrauerRealisationInput (outer ((automorphism (pointEnd L sigma)
      (2 * f) (Nat.mul_pos (by decide) hf)) ^ 2)))
    (chi : Irr (fixed (pointEnd L sigma) (2 * f)))
    (hc : Principal (pointEnd L sigma) f (Nat.mul_pos (by decide) hf) D chi) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) (2 * f))
      chi.realization (characterStabilizer chi)) := by
  have hlabel : ∃ l : G2PrincipalSimpleExhaustionR27.Label, R.character l = chi :=
    (R.principal_iff chi).mp hc
  obtain ⟨l, hl⟩ := hlabel
  rw [← hl]
  exact @label_realization F L instF instFinF instL instAlg instClosed G sigma
    hLang hFinite hDomain recognition f hf instFinS D hq A R hcard hBA hBH hBAfield hBHfield l

end Feit.G2OriginalPrincipalMatchedR28
