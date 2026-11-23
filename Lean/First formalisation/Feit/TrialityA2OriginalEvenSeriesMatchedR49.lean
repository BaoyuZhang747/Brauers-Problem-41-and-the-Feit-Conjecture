import Feit.TrialityA2OriginalSeriesR49
import Feit.TrialityA2EvenFullOriginalR48

/-! The same original T4 even-f conclusion with order-three and upper
series stability constructed from the literal parameter and power sources.
The exact eta/rho/theta and both compact-support branches are unchanged. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OriginalEvenSeriesMatchedR49
open CharacterExtensions EvenDTrialityA2InvarianceR44
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 CoprimeMultiplicitySourceGeometryR2
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48

theorem original_even_from_parameter_series
    {S T : Type} [Group S] [Fintype S] [Group T]
  (phi : MulAut S) (f : ℕ)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
  (chi : Label → Irr S)
    (H : Subgroup (CyclicAutomorphismAmbient.Ambient phi)) (hcover : (CyclicAutomorphismAmbient.normal phi) ⊔ H=⊤)
  (theta : Label → Irr (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal phi) H)) (Em E3 : Subgroup ((CyclicAutomorphismAmbient.Ambient phi) ⧸ (CyclicAutomorphismAmbient.normal phi)))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (t : T)
    (D : TrialityA2OriginalSeriesR49.RawEvenSource (CyclicAutomorphismAmbient.normal phi) H (fun l => originalCharacter phi (chi l)) theta t)
    (um : actualUpper (CyclicAutomorphismAmbient.normal phi) Em) (hum : (um : (CyclicAutomorphismAmbient.Ambient phi))∈H)
    (m : ℕ) (hperiodm : um^m=1) (horderm : orderOf (preimageMap (CyclicAutomorphismAmbient.normal phi) Em um)=m)
    (hgenm : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal phi) Em um)=⊤)
    (Dm : ∀ l, TrialityFiniteLeviOriginalLocalR48.Source
      («N» := (CyclicAutomorphismAmbient.normal phi)) (H := H) (E := Em) (u := um) (huH := hum)
      (k := k) (p := p) (chi := (fun l => originalCharacter phi (chi l)) l) (theta := theta l))
    (u3 : actualUpper (CyclicAutomorphismAmbient.normal phi) E3) (hu3 : (u3 : (CyclicAutomorphismAmbient.Ambient phi))∈H)
    (n3 : ℕ) (hperiod3 : u3^n3=1) (horder3 : orderOf (preimageMap (CyclicAutomorphismAmbient.normal phi) E3 u3)=n3)
    (hgen3 : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal phi) E3 u3)=⊤)
    (hEta : ∀ c t, D.eta (torusOriginal (CyclicAutomorphismAmbient.normal phi) H E3 (lowerAction (CyclicAutomorphismAmbient.normal phi) H E3 u3 hu3 c t))=
      D.eta (torusOriginal (CyclicAutomorphismAmbient.normal phi) H E3 t))
    (hodd : Odd (Nat.card E3)) (hcomp : Em.IsComplement' E3)
    (hproper : (CyclicAutomorphismAmbient.normal phi) ⊓ H<(CyclicAutomorphismAmbient.normal phi)) :
    ∀ l, ∃ Q : CyclotomicMatchedPairRealization S (chi l).realization (characterStabilizer (chi l)),
      Q.pair.alpha.field=(theta l).field ∧ Q.pair.alpha.field=cyclotomicField 3 := by
  let D0 := TrialityA2OriginalSeriesR49.RawEvenSource.toSource
    (CyclicAutomorphismAmbient.normal phi) H (fun l => originalCharacter phi (chi l)) theta t D
  exact TrialityA2EvenFullOriginalR48.original_even_full_stabilizer
    phi f recognition chi H hcover theta Em E3 D0 um hum m hperiodm horderm hgenm Dm
    u3 hu3 n3 hperiod3 horder3 hgen3 hEta hodd hcomp hproper

#check original_even_from_parameter_series
end Feit.TrialityA2OriginalEvenSeriesMatchedR49
