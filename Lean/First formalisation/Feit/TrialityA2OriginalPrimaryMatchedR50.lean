import Feit.TrialityA2OriginalPrimaryDataR50
import Feit.TrialityA2OriginalEvenSeriesMatchedR49

/-! Original even-f T4 consumer with the literal phi^m primary lift.
The primary order/period/generator, odd cardinal, complementary subgroups
and eta invariance are constructed from the SAME factorization and parameter
covariance. The retained compact-support T2 source still uses its own
corrected root. Actual original Levi preservation/pure-lift membership and
the ordinary parameter/series dictionaries remain explicit applications. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OriginalPrimaryMatchedR50
open CharacterExtensions EvenDTrialityA2InvarianceR44
open CyclicAutomorphismAmbient G2PlusEvenFixedSubgroupR30
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 TrialityOriginalFullRealizationR48
open TrialityA2OriginalPrimaryDataR50

theorem original_even_from_literal_primary
    {S T : Type} [Group S] [Fintype S] [Group T]
    (phi : MulAut S) (f a m : ℕ) (hf : Even f) (hm : 0 < m)
    (hfactor : 3*f=3^a*m) (hcoprime : m.Coprime 3)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
    (chi : Label → Irr S)
    (H : Subgroup (Ambient phi)) (hcover : normal phi ⊔ H=⊤)
    (theta : Label → Irr ((normal phi).subgroupOf H))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (hp : p.Coprime 3) (t : T)
    (D : TrialityA2OriginalSeriesR49.RawEvenSource (normal phi) H
      (fun l => originalCharacter phi (chi l)) theta t)
    (um : actualUpper (normal phi) (outerSubgroup phi (3^a)))
    (hum : (um : Ambient phi)∈H)
    (hperiodm : um^m=1)
    (horderm : orderOf (preimageMap (normal phi) (outerSubgroup phi (3^a)) um)=m)
    (hgenm : Subgroup.zpowers (preimageMap (normal phi) (outerSubgroup phi (3^a)) um)=⊤)
    (Dm : ∀ l, TrialityFiniteLeviOriginalLocalR48.Source
      («N» := normal phi) (H := H) (E := outerSubgroup phi (3^a)) (u := um) (huH := hum)
      (k := k) (p := p) (chi := originalCharacter phi (chi l)) (theta := theta l))
    (hu3 : (outerLift phi m : Ambient phi)∈H)
    (hpower : ∀ n, D.eta (torusOriginal (normal phi) H (outerSubgroup phi m)
      (lowerAction (normal phi) H (outerSubgroup phi m) (outerLift phi m) hu3
        ⟨outerLift phi m,Subgroup.mem_zpowers _⟩ n))=
      D.parameterLine (t^(p^m)) (torusOriginal (normal phi) H (outerSubgroup phi m) n))
    (hproper : normal phi ⊓ H<normal phi) :
    ∀ l, ∃ Q : CyclotomicMatchedPairRealization S (chi l).realization (characterStabilizer (chi l)),
      Q.pair.alpha.field=(theta l).field ∧ Q.pair.alpha.field=cyclotomicField 3 := by
  obtain ⟨hperiod3,horder3,hgen3,_,hodd⟩ :=
    original_primary_data phi f a m hm hfactor recognition.order
  have heven := original_cofactor_even f a m hf hfactor
  have hparameter := TrialityA2OriginalSeriesR49.RawEvenSource.parameter_order
    (normal phi) H (fun l => originalCharacter phi (chi l)) theta t D
  have hEta := original_primary_eta_invariant phi H m hu3 D.eta D.parameterLine
    t D.eta_eq hparameter p hp heven hpower
  have hcomp := original_factors_complement phi f a m hm hfactor recognition.order hcoprime
  exact TrialityA2OriginalEvenSeriesMatchedR49.original_even_from_parameter_series
    phi f recognition chi H hcover theta (outerSubgroup phi (3^a)) (outerSubgroup phi m)
    t D um hum m hperiodm horderm hgenm Dm (outerLift phi m) hu3 (3^a)
    hperiod3 horder3 hgen3 hEta hodd hcomp hproper

#check original_even_from_literal_primary
end Feit.TrialityA2OriginalPrimaryMatchedR50
