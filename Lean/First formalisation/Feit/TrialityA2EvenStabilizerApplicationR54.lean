import Feit.TrialityA2StabilizerIncidenceR54
import Feit.TrialityA2EvenPrimitiveApplicationR54

/-! The original even-f A2 endpoint with no parameter-class input.
Only ordinary series, degree and central-duality data are packaged here.
The actual three-part stabilizer of the prescribed character supplies the
missing parameter class. The retained primitive-context caller then produces
the original full-stabilizer matched pairs. Actual dictionaries remain internal.
-/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2EvenStabilizerApplicationR54
open CharacterExtensions EvenDTrialityA2InvarianceR44 TrialityA2OriginalSeriesR49
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 CoprimeMultiplicitySourceGeometryR2
open CyclicAutomorphismAmbient TrialityOriginalFullRealizationR48
open TrialityA2StabilizerIncidenceR54 CyclicCharacterStabilizerR12

structure OrdinaryEvenData {T A : Type} [Group T] [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal]
    (chi : Label → Irr N) (theta : Label → Irr (N.subgroupOf H)) (t : T) where
  q : ℤ
  q_ge_two : 2≤q
  parameter_ne_one : t≠1
  parameter_period : t^(q^2+(1 : ℤ)*q+1)=1
  scale : ℚ
  scale_ne_zero : scale≠0
  upperDegrees : ∀ l, ((chi l).degree : ℚ)=scale*(degree q 1 l : ℚ)
  lowerDegrees : ∀ l, ((theta l).degree : ℚ)=(1 : ℚ)*(degree q 1 l : ℚ)
  upperSeries : SeriesInput (conjugationAction N) chi t
  lowerBrauer : BrauerRealisationInput (N.subgroupOf H)
  lowerActorSeries : ∀ h l,
    Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) (theta l)∈Set.range theta
  eta : N.subgroupOf H →* ℂˣ
  parameterLine : T →* (N.subgroupOf H →* ℂˣ)
  parameterLine_injective : Function.Injective parameterLine
  eta_eq : eta=parameterLine t
  centralSeries : (N.subgroupOf H →* ℂˣ) → Set (Irr (N.subgroupOf H))
  originalSeries : centralSeries eta=Set.range theta
  disjointSeries : ∀ eta eta' beta, beta∈centralSeries eta → beta∈centralSeries eta' → eta=eta'
  lowerGaloisSeries : ∀ tau l, Irr.galoisConjugate lowerBrauer tau (theta l)∈
    centralSeries (LinearCharacterGalois.coefficient tau eta)
  rho : Label → Irr (N.subgroupOf H)
  theta_twist : ∀ l, theta l=(rho l).twist eta
  rho_rational : ∀ l, (rho l).field=⊥
  rhoDegrees : ∀ l, ((rho l).degree : ℚ)=(1 : ℚ)*(degree q 1 l : ℚ)
  rhoActorSeries : ∀ h l,
    Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) (rho l)∈Set.range rho

def OrdinaryEvenData.with_class {T A : Type} [Group T] [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal]
    (chi : Label → Irr N) (theta : Label → Irr (N.subgroupOf H)) (t : T)
    (D : OrdinaryEvenData N H chi theta t)
    (hc : t^D.q=t ∨ t^D.q=t⁻¹) : RawEvenSource N H chi theta t where
  q := D.q
  q_ge_two := D.q_ge_two
  parameter_ne_one := D.parameter_ne_one
  parameter_period := D.parameter_period
  scale := D.scale
  scale_ne_zero := D.scale_ne_zero
  upperDegrees := D.upperDegrees
  lowerDegrees := D.lowerDegrees
  upperSeries := D.upperSeries
  lowerBrauer := D.lowerBrauer
  lowerActorSeries := D.lowerActorSeries
  eta := D.eta
  parameterLine := D.parameterLine
  parameterLine_injective := D.parameterLine_injective
  eta_eq := D.eta_eq
  centralSeries := D.centralSeries
  originalSeries := D.originalSeries
  disjointSeries := D.disjointSeries
  lowerGaloisSeries := D.lowerGaloisSeries
  rho := D.rho
  theta_twist := D.theta_twist
  rho_rational := D.rho_rational
  rhoDegrees := D.rhoDegrees
  rhoActorSeries := D.rhoActorSeries
  parameter_class := hc

def from_incidence {S T Ddual Z N : Type} [Group S] [Fintype S]
    [Group T] [Group Ddual] [Group Z] [Group N]
    (phi : MulAut S) (f : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
    (chi : Label → Irr S) (selected : Label)
    (hthree : 3 ∣ Nat.card (stabilizer phi (chi selected)))
    (H : Subgroup (Ambient phi)) (theta : Label → Irr ((normal phi).subgroupOf H))
    (t : T) (D : OrdinaryEvenData (normal phi) H
      (fun l => originalCharacter phi (chi l)) theta t)
    (q : ℕ) (hq : D.q = (q : ℤ))
    (B : NormalizerData Ddual Z N) (j : T →* Z) (hj : Function.Injective j)
    (ht : j t ∈ B.regular) (htq : j (t ^ q) ∈ B.regular)
    (series : Ddual → Set (Irr S))
    (hcov : ∀ u : T, ∀ psi ∈ series (B.embedding (j u)),
      Irr.automorphism (phi ^ f) psi ∈ series (B.embedding (j (u ^ q))))
    (hdisjoint : ∀ u v : Ddual, ∀ psi : Irr S, psi ∈ series u → psi ∈ series v →
      ∃ g : Ddual, g * u * g⁻¹ = v)
    (hchi : chi selected ∈ series (B.embedding (j t))) :
    RawEvenSource (normal phi) H (fun l => originalCharacter phi (chi l)) theta t :=
  D.with_class (normal phi) H (fun l => originalCharacter phi (chi l)) theta t
    (by
      simpa only [hq, zpow_natCast] using
        parameter_class_from_actual_stabilizer phi (chi selected) f q recognition.order
          hthree B j hj t ht htq series hcov hdisjoint hchi)

theorem original_even_from_stabilizer_incidence
    {S T Ddual Z N : Type} [Group S] [Fintype S] [Group T]
    [Group Ddual] [Group Z] [Group N]
  (phi : MulAut S) (f : ℕ)
  (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
  (chi : Label → Irr S)
    (H : Subgroup (CyclicAutomorphismAmbient.Ambient phi)) (hcover : (CyclicAutomorphismAmbient.normal phi) ⊔ H=⊤)
  (theta : Label → Irr (Subgroup.subgroupOf (CyclicAutomorphismAmbient.normal phi) H)) (Em E3 : Subgroup ((CyclicAutomorphismAmbient.Ambient phi) ⧸ (CyclicAutomorphismAmbient.normal phi)))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (t : T)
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
    (um : actualUpper (CyclicAutomorphismAmbient.normal phi) Em) (hum : (um : (CyclicAutomorphismAmbient.Ambient phi))∈H)
    (m : ℕ) (hperiodm : um^m=1) (horderm : orderOf (preimageMap (CyclicAutomorphismAmbient.normal phi) Em um)=m)
    (hgenm : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal phi) Em um)=⊤)
    (raw : ∀ l, TrialityCoprimePrimitiveContextR54.Context
      phi H Em um hum (MulEquiv.refl ((normal phi).subgroupOf H))
      (k := k) (p := p) phi (chi l)
      (TrialityA2EvenPrimitiveApplicationR54.selected_eq phi chi H theta t (from_incidence phi f recognition chi selected hthree H theta t D0 q hq B j hj ht htq series hcov hdisjoint hchi) l) (theta l))
    (u3 : actualUpper (CyclicAutomorphismAmbient.normal phi) E3) (hu3 : (u3 : (CyclicAutomorphismAmbient.Ambient phi))∈H)
    (n3 : ℕ) (hperiod3 : u3^n3=1) (horder3 : orderOf (preimageMap (CyclicAutomorphismAmbient.normal phi) E3 u3)=n3)
    (hgen3 : Subgroup.zpowers (preimageMap (CyclicAutomorphismAmbient.normal phi) E3 u3)=⊤)
    (hEta : ∀ c t, D0.eta (torusOriginal (CyclicAutomorphismAmbient.normal phi) H E3 (lowerAction (CyclicAutomorphismAmbient.normal phi) H E3 u3 hu3 c t))=
      D0.eta (torusOriginal (CyclicAutomorphismAmbient.normal phi) H E3 t))
    (hodd : Odd (Nat.card E3)) (hcomp : Em.IsComplement' E3)
    (hproper : (CyclicAutomorphismAmbient.normal phi) ⊓ H<(CyclicAutomorphismAmbient.normal phi)) :
    ∀ l, ∃ Q : CyclotomicMatchedPairRealization S (chi l).realization (characterStabilizer (chi l)),
      Q.pair.alpha.field=(theta l).field ∧ Q.pair.alpha.field=cyclotomicField 3 := by
  exact TrialityA2EvenPrimitiveApplicationR54.original_even_from_primitive_geometry
    phi f recognition chi H hcover theta Em E3 t
    (from_incidence phi f recognition chi selected hthree H theta t D0 q hq B j hj ht htq series hcov hdisjoint hchi)
    um hum m hperiodm horderm hgenm raw u3 hu3 n3 hperiod3 horder3 hgen3
    hEta hodd hcomp hproper

end Feit.TrialityA2EvenStabilizerApplicationR54
