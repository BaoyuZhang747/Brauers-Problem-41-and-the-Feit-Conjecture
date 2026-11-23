import Feit.TrialityA2OriginalEvenMatchedR48
import Feit.TrialityOriginalFullRealizationR48

/-! Original T4 even-f matched conclusion at the full original stabilizer.
Same ordinary eta/rho/theta and compact-support sources construct all pairs
internally. Existing original field recognition derives the faithful full
action; degree/series sources derive each original character's invariance.
The exact original-S relation and source-built theta field Q(zeta3) are returned.
The unused stronger coordinate display remains retained separately as WORK. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2EvenFullOriginalR48
open CharacterExtensions EvenDTrialityA2InvarianceR44
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 CoprimeMultiplicitySourceGeometryR2
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48

theorem original_even_full_stabilizer
    {S : Type} [Group S] [Fintype S]
  (phi : MulAut S) (f : ℕ)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
  (chi : Label → Irr S)
    (H : Subgroup (CyclicAutomorphismAmbient.Ambient phi)) (hcover : (CyclicAutomorphismAmbient.normal phi) ⊔ H=⊤)
  (theta : Label → Irr (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal phi) H)) (Em E3 : Subgroup ((CyclicAutomorphismAmbient.Ambient phi) ⧸ (CyclicAutomorphismAmbient.normal phi)))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (D : TrialityA2EvenSourceR48.Source (CyclicAutomorphismAmbient.normal phi) H (fun l => originalCharacter phi (chi l)) theta)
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
  intro l
  obtain ⟨P,hP,hfield⟩ := TrialityA2OriginalEvenMatchedR48.original_even_all_three_matched
    (CyclicAutomorphismAmbient.normal phi) H hcover (fun l => originalCharacter phi (chi l)) theta Em E3 D um hum m hperiodm horderm hgenm Dm
    u3 hu3 n3 hperiod3 horder3 hgen3 hEta hodd hcomp hproper
    (G2OriginalIsolatedOddR29.centralizer_eq_bot phi (3*f) recognition) l
  have hphi := generator_invariant phi (chi l)
    (fun a n => TrialityA2EvenSourceR48.Source.upper_invariant (CyclicAutomorphismAmbient.normal phi) H (fun l => originalCharacter phi (chi l)) theta D a l n)
  let Q := fullRealization phi (3*f) recognition (chi l) hphi H P
  have htheta := TrialityA2EvenSourceR48.Source.lower_third_field (CyclicAutomorphismAmbient.normal phi) H (fun l => originalCharacter phi (chi l)) theta D l
  exact ⟨Q,hfield.trans htheta.symm,hfield⟩

#check original_even_full_stabilizer
end Feit.TrialityA2EvenFullOriginalR48
