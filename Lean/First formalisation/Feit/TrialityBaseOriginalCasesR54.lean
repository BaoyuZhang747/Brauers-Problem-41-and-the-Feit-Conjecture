import Feit.TrialityUnipotentRawContextR54
import Feit.TrialitySeriesRawContextsR54
import Feit.TrialityA2OddStabilizerApplicationR54
import Feit.IrrSourceConditionAssemblyR54

/-! First immutable stage of the original triality case dispatcher.
The four constructors retain the SAME fixed-point group and original chi.
They store raw antecedents only. This stage does not exhaust triality:
no-primary, toral, nontoral-primary and A2-even remain later constructors.
Inhabiting these raw cases and identifying the actual universal cover are
internal original application obligations, not published source outcomes. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityBaseOriginalCasesR54
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open CyclicAutomorphismAmbient
open TrialityPositiveOriginalRawR44 TrialityNegativeOriginalRawR44
open EvenDTrialityA2InvarianceR44 TrialityA2OriginalSeriesR49
open TrialityA2StabilizerIncidenceR54 TrialityOriginalFullRealizationR48

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (F : End G)
  [Fintype (fixedPoints k F)]

inductive RawCase (chi : Irr (fixedPoints k F)) : Type 1 where
  | unipotentOdd
      {W Q K : Type}
      (sigma gamma : End G) (f : ℕ)
      (P L U : Subgroup (fixedPoints k F)) [(U.subgroupOf P).Normal]
      (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
      (D : TrialityUnipotentRawContextR54.Context (W := W) (Q := Q) (K := K)
        (pointEnd k F) (pointEnd k sigma) (pointEnd k gamma) f P L U C chi)
      (p : ℕ) (F0 k0 L0 : Type)
      [Field F0] [Fintype F0] [Field k0] [Finite k0]
      [Algebra F0 k0] [Algebra.IsAlgebraic F0 k0]
      [Field L0] [Algebra F0 L0] [Algebra.IsAlgebraic F0 L0] [IsAlgClosed L0]
      (positive : PositiveOddRaw
        (CommutingFixedRestrictionR12.automorphism (pointEnd k F) (pointEnd k sigma) D.hcomm D.hbij)
        f C D.hC D.hI (D.labels (Sum.inr 0)).val p F0 k0)
      (negative : NegativeOddRaw
        (CommutingFixedRestrictionR12.automorphism (pointEnd k F) (pointEnd k sigma) D.hcomm D.hbij)
        f C D.hC D.hI (D.labels (Sum.inr 1)).val p F0 k0 L0) : RawCase chi
  | unipotentTwo
      {W Q K : Type}
      (sigma gamma : End G) (f : ℕ)
      (P L U : Subgroup (fixedPoints k F)) [(U.subgroupOf P).Normal]
      (C : IntermediateField ℚ ℂ) [FiniteDimensional ℚ C]
      (D : TrialityUnipotentRawContextR54.Context (W := W) (Q := Q) (K := K)
        (pointEnd k F) (pointEnd k sigma) (pointEnd k gamma) f P L U C chi)
      (F0 k0 : Type) [Field F0] [Fintype F0] [Field k0] [Finite k0]
      [Algebra F0 k0] [CharP k0 2]
      (positive : PositiveEvenRaw
        (CommutingFixedRestrictionR12.automorphism (pointEnd k F) (pointEnd k sigma) D.hcomm D.hbij)
        f C D.hC D.hI (D.labels (Sum.inr 0)).val 2 F0 k0)
      (negative : NegativeEvenRaw
        (CommutingFixedRestrictionR12.automorphism (pointEnd k F) (pointEnd k sigma) D.hcomm D.hbij)
        f C D.hC D.hI (D.labels (Sum.inr 1)).val F0 k0) : RawCase chi
  | isolated {Ddual : Type} [Group Ddual]
      (D : TrialitySeriesRawContextsR54.Isolated Ddual chi) : RawCase chi
  | a2Odd {T Ddual Z N : Type} [Group T] [Group Ddual] [Group Z] [Group N]
      [Nontrivial (fixedPoints k F)]
      (phi : MulAut (fixedPoints k F)) (f : ℕ)
      (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3 * f))
      (labels : Label → Irr (fixedPoints k F)) (selected : Label)
      (hsame : labels selected = chi) (hf : Odd f)
      (hthree : 3 ∣ Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
      (q : ℕ) (delta : ℤ) (hq : 2 ≤ q) (hdelta : delta = 1 ∨ delta = -1)
      (t : T) (hne : t ≠ 1) (hperiod : t ^ ((q : ℤ)^2 + delta * q + 1) = 1)
      (B : NormalizerData Ddual Z N) (j : T →* Z) (hj : Function.Injective j)
      (ht : j t ∈ B.regular) (htq : j (t ^ q) ∈ B.regular)
      (series : Ddual → Set (Irr (fixedPoints k F)))
      (hcov : ∀ u : T, ∀ psi ∈ series (B.embedding (j u)),
        Irr.automorphism (phi ^ f) psi ∈ series (B.embedding (j (u ^ q))))
      (hdisjoint : ∀ u v : Ddual, ∀ psi : Irr (fixedPoints k F),
        psi ∈ series u → psi ∈ series v → ∃ g : Ddual, g * u * g⁻¹ = v)
      (hchi : chi ∈ series (B.embedding (j t)))
      (D : SeriesInput (conjugationAction (normal phi))
        (fun l => originalCharacter phi (labels l)) t)
      (scale : ℚ) (hscale : scale ≠ 0)
      (hdegree : ∀ l, ((originalCharacter phi (labels l)).degree : ℚ) =
        scale * (degree (q : ℤ) delta l : ℚ))
      (hBA : BrauerRealisationInput (Ambient phi))
      (hBH : BrauerRealisationInput (G2OriginalScalarComplementR28.outer phi)) : RawCase chi

/-- Construct the matched pair on the original character's full stabilizer.
No character or fixed-point carrier is replaced in this elimination. -/
theorem full_stabilizer (chi : Irr (fixedPoints k F)) (D : RawCase k G F chi) :
    Nonempty (CyclotomicMatchedPairRealization (fixedPoints k F)
      chi.realization (characterStabilizer chi)) := by
  cases D with
  | unipotentOdd sigma gamma f P L U C D p F0 k0 L0 positive negative =>
      exact TrialityUnipotentRawContextR54.odd_matched
        (pointEnd k F) (pointEnd k sigma) (pointEnd k gamma) f P L U C chi
        D p F0 k0 L0 positive negative
  | unipotentTwo sigma gamma f P L U C D F0 k0 positive negative =>
      exact TrialityUnipotentRawContextR54.even_matched
        (pointEnd k F) (pointEnd k sigma) (pointEnd k gamma) f P L U C chi
        D F0 k0 positive negative
  | isolated D =>
      obtain ⟨P, _⟩ := TrialitySeriesRawContextsR54.Isolated.matched D
      exact ⟨P⟩
  | a2Odd phi f recognition labels selected hsame hf hthree q delta hq hdelta
      t hne hperiod B j hj ht htq series hcov hdisjoint hchi D scale hscale hdegree hBA hBH =>
      obtain ⟨P, _⟩ := TrialityA2OddStabilizerApplicationR54.original_odd_from_stabilizer_incidence
        phi f recognition labels selected chi hsame hf hthree q delta hq hdelta
        t hne hperiod B j hj ht htq series hcov hdisjoint hchi D scale hscale hdegree hBA hBH
      exact ⟨P⟩

end Feit.TrialityBaseOriginalCasesR54
