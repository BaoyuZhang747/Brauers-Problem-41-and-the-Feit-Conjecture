import Feit.TrialityA2EvenStabilizerApplicationR54
import Feit.TrialityA2OriginalPrimaryDataR50

/-! Original even-f T4 with its actual literal primary factor.
Stabilizer incidence derives the parameter class, primitive finite-Levi geometry
constructs the coprime source, and retained original primary arithmetic derives
period, order, generation, oddness, complementarity and eta invariance.
The corrected coprime root and actual pure-lift membership remain explicit.
-/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2LiteralPrimaryApplicationR54
open CharacterExtensions EvenDTrialityA2InvarianceR44 TrialityA2OriginalSeriesR49
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 CoprimeMultiplicitySourceGeometryR2
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48
open TrialityA2StabilizerIncidenceR54 CyclicCharacterStabilizerR12
open TrialityA2EvenStabilizerApplicationR54 G2PlusEvenFixedSubgroupR30

theorem original_even_from_literal_primary_incidence
    {S T Ddual Z N : Type} [Group S] [Fintype S] [Group T]
    [Group Ddual] [Group Z] [Group N]
  (phi : MulAut S) (f a m : ℕ) (hf : Even f) (hm : 0 < m)
    (hfactor : 3*f=3^a*m) (hcoprime : m.Coprime 3)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
  (chi : Label → Irr S)
    (H : Subgroup (CyclicAutomorphismAmbient.Ambient phi)) (hcover : (CyclicAutomorphismAmbient.normal phi) ⊔ H=⊤)
  (theta : Label → Irr (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal phi) H))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (hp : p.Coprime 3) (t : T)
    (D0 : OrdinaryEvenData (normal phi) H (fun l => originalCharacter phi (chi l)) theta t)
    (selected : Label) (hthree : 3 ∣ Nat.card (stabilizer phi (chi selected)))
    (q : ℕ) (hq : D0.q = (q : ℤ))
    (B : NormalizerData Ddual Z N) (j : T →* Z) (hj : Function.Injective j)
    (ht : j t ∈ B.regular) (htq : j (t ^ q) ∈ B.regular)
    (series : Ddual → Set (Irr S))
    (hcov : ∀ u : T, ∀ psi ∈ series (B.embedding (j u)),
      Irr.automorphism (phi ^ f) psi ∈ series (B.embedding (j (u ^ q))))
    (hdisjoint : ∀ u v : Ddual, ∀ psi : Irr S, psi ∈ series u → psi ∈ series v →
      ∃ g : Ddual, g * u * g⁻¹ = v)
    (hchi : chi selected ∈ series (B.embedding (j t)))
    (um : actualUpper (CyclicAutomorphismAmbient.normal phi) (outerSubgroup phi (3^a))) (hum : (um : (CyclicAutomorphismAmbient.Ambient phi))∈H)
    (hperiodm : um^m=1) (horderm : orderOf (preimageMap (CyclicAutomorphismAmbient.normal phi) (outerSubgroup phi (3^a)) um)=m)
    (hgenm : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal phi) (outerSubgroup phi (3^a)) um)=⊤)
    (raw : ∀ l, TrialityCoprimePrimitiveContextR54.Context
      phi H (outerSubgroup phi (3^a)) um hum (MulEquiv.refl ((normal phi).subgroupOf H))
      (k := k) (p := p) phi (chi l)
      (TrialityA2EvenPrimitiveApplicationR54.selected_eq phi chi H theta t (from_incidence phi f recognition chi selected hthree H theta t D0 q hq B j hj ht htq series hcov hdisjoint hchi) l) (theta l))
    (hu3 : (outerLift phi m : Ambient phi)∈H)
    (hpower : ∀ n, D0.eta (torusOriginal (normal phi) H (outerSubgroup phi m)
      (lowerAction (normal phi) H (outerSubgroup phi m) (outerLift phi m) hu3
        ⟨outerLift phi m,Subgroup.mem_zpowers _⟩ n))=
      D0.parameterLine (t^(p^m)) (torusOriginal (normal phi) H (outerSubgroup phi m) n))
    (hproper : (CyclicAutomorphismAmbient.normal phi) ⊓ H<(CyclicAutomorphismAmbient.normal phi)) :
    ∀ l, ∃ Q : CyclotomicMatchedPairRealization S (chi l).realization (characterStabilizer (chi l)),
      Q.pair.alpha.field=(theta l).field ∧ Q.pair.alpha.field=cyclotomicField 3 := by
  obtain ⟨hperiod3,horder3,hgen3,_,hodd⟩ :=
    TrialityA2OriginalPrimaryDataR50.original_primary_data phi f a m hm hfactor recognition.order
  have heven := TrialityA2OriginalPrimaryDataR50.original_cofactor_even f a m hf hfactor
  have hparameter := TrialityA2OriginalSeriesR49.RawEvenSource.parameter_order
    (normal phi) H (fun l => originalCharacter phi (chi l)) theta t
    (from_incidence phi f recognition chi selected hthree H theta t D0 q hq B j hj ht htq series hcov hdisjoint hchi)
  have hEta := TrialityA2OriginalPrimaryDataR50.original_primary_eta_invariant
    phi H m hu3 D0.eta D0.parameterLine t D0.eta_eq hparameter p hp heven hpower
  have hcomp := TrialityA2OriginalPrimaryDataR50.original_factors_complement
    phi f a m hm hfactor recognition.order hcoprime
  exact TrialityA2EvenStabilizerApplicationR54.original_even_from_stabilizer_incidence
    phi f recognition chi H hcover theta (outerSubgroup phi (3^a)) (outerSubgroup phi m)
    t D0 selected hthree q hq B j hj ht htq series hcov hdisjoint hchi
    um hum m hperiodm horderm hgenm raw (outerLift phi m) hu3 (3^a)
    hperiod3 horder3 hgen3 hEta hodd hcomp hproper

end Feit.TrialityA2LiteralPrimaryApplicationR54
