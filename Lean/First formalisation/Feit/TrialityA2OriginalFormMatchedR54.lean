import Feit.TrialityA2OriginalFieldMatchedR54

/-! Original T4 form selection on the SAME ordinary data.
The torus period and degree dictionaries initially carry either sign.
Actual even field-size and character-stabilizer incidence select sign one,
then transport these same dictionaries into the retained matched endpoint.
This does not construct the original root datum or ordinary source models. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OriginalFormMatchedR54
open CharacterExtensions EvenDTrialityA2InvarianceR44 TrialityA2OriginalSeriesR49
open CyclicAutomorphismAmbient G2PlusEvenFixedSubgroupR30
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 TrialityOriginalFullRealizationR48
open TrialityA2EvenStabilizerApplicationR54 TrialityA2StabilizerIncidenceR54
open CyclicCharacterStabilizerR12

structure OrdinaryFormData {T A : Type} [Group T] [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal]
    (chi : Label → Irr N) (theta : Label → Irr (N.subgroupOf H)) (t : T) (sign : ℤ) where
  q : ℤ
  q_ge_two : 2≤q
  parameter_ne_one : t≠1
  parameter_period : t^(q^2+sign*q+1)=1
  scale : ℚ
  scale_ne_zero : scale≠0
  upperDegrees : ∀ l, ((chi l).degree : ℚ)=scale*(degree q sign l : ℚ)
  lowerDegrees : ∀ l, ((theta l).degree : ℚ)=(1 : ℚ)*(degree q sign l : ℚ)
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
  rhoDegrees : ∀ l, ((rho l).degree : ℚ)=(1 : ℚ)*(degree q sign l : ℚ)
  rhoActorSeries : ∀ h l,
    Irr.domainConjugate (conjugationAction (N.subgroupOf H) h) (rho l)∈Set.range rho

def OrdinaryFormData.toEven {T A : Type} [Group T] [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal]
    (chi : Label → Irr N) (theta : Label → Irr (N.subgroupOf H)) (t : T) (sign : ℤ)
    (D : OrdinaryFormData N H chi theta t sign) (h : sign = 1) :
    OrdinaryEvenData N H chi theta t where
  q := D.q
  q_ge_two := D.q_ge_two
  parameter_ne_one := D.parameter_ne_one
  parameter_period := by simpa only [h] using D.parameter_period
  scale := D.scale
  scale_ne_zero := D.scale_ne_zero
  upperDegrees := by simpa only [h] using D.upperDegrees
  lowerDegrees := by simpa only [h] using D.lowerDegrees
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
  rhoDegrees := by simpa only [h] using D.rhoDegrees
  rhoActorSeries := D.rhoActorSeries

def from_original_even
    {S T Ddual Z N : Type} [Group S] [Fintype S] [Group T]
    [Group Ddual] [Group Z] [Group N]
    (phi : MulAut S) (f a m : ℕ) (hf : Even f) (hm : 0 < m)
    (hfactor : 3*f=3^a*m) (hcoprime : m.Coprime 3)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
    (chi : Label → Irr S)
    (H : Subgroup (Ambient phi)) (hcover : normal phi ⊔ H=⊤)
    (theta : Label → Irr ((normal phi).subgroupOf H))
    (p : ℕ)
    (t : T) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (DS : OrdinaryFormData (normal phi) H (fun l => originalCharacter phi (chi l)) theta t sign)
    (selected : Label) (hthree : 3 ∣ Nat.card (stabilizer phi (chi selected)))
    (q : ℕ) (hq : DS.q = (q : ℤ)) (hfield : q = p ^ f)
    (B : NormalizerData Ddual Z N) (j : T →* Z) (hj : Function.Injective j)
    (ht : j t ∈ B.regular) (htq : j (t ^ q) ∈ B.regular)
    (series : Ddual → Set (Irr S))
    (hcov : ∀ u : T, ∀ psi ∈ series (B.embedding (j u)),
      Irr.automorphism (phi ^ f) psi ∈ series (B.embedding (j (u ^ q))))
    (hdisjoint : ∀ u v : Ddual, ∀ psi : Irr S, psi ∈ series u → psi ∈ series v →
      ∃ g : Ddual, g * u * g⁻¹ = v)
    (hchi : chi selected ∈ series (B.embedding (j t)))
 :
    OrdinaryEvenData (normal phi) H (fun l => originalCharacter phi (chi l)) theta t := by
  have hfpos : 0 < f := by
    have hpos : 0 < 3 ^ a * m := Nat.mul_pos (pow_pos (by decide) a) hm
    rw [← hfactor] at hpos
    omega
  have hperiod : t ^ ((q : ℤ)^2 + sign*q + 1) = 1 := by
    simpa only [hq] using DS.parameter_period
  have hsplit := (TrialityA2OriginalCharacteristicR54.characteristic_and_form_from_actual_stabilizer
    phi (chi selected) f p q hfpos hfield recognition.order hthree B j hj t ht htq
    series hcov hdisjoint hchi sign hsign DS.parameter_ne_one hperiod).2 hf
  exact DS.toEven (normal phi) H (fun l => originalCharacter phi (chi l)) theta t sign hsplit

theorem original_even_from_signed_field
    {S T Ddual Z N : Type} [Group S] [Fintype S] [Group T]
    [Group Ddual] [Group Z] [Group N]
    (phi : MulAut S) (f a m : ℕ) (hf : Even f) (hm : 0 < m)
    (hfactor : 3*f=3^a*m) (hcoprime : m.Coprime 3)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
    (chi : Label → Irr S)
    (H : Subgroup (Ambient phi)) (hcover : normal phi ⊔ H=⊤)
    (theta : Label → Irr ((normal phi).subgroupOf H))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (t : T) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (DS : OrdinaryFormData (normal phi) H (fun l => originalCharacter phi (chi l)) theta t sign)
    (selected : Label) (hthree : 3 ∣ Nat.card (stabilizer phi (chi selected)))
    (q : ℕ) (hq : DS.q = (q : ℤ)) (hfield : q = p ^ f)
    (B : NormalizerData Ddual Z N) (j : T →* Z) (hj : Function.Injective j)
    (ht : j t ∈ B.regular) (htq : j (t ^ q) ∈ B.regular)
    (series : Ddual → Set (Irr S))
    (hcov : ∀ u : T, ∀ psi ∈ series (B.embedding (j u)),
      Irr.automorphism (phi ^ f) psi ∈ series (B.embedding (j (u ^ q))))
    (hdisjoint : ∀ u v : Ddual, ∀ psi : Irr S, psi ∈ series u → psi ∈ series v →
      ∃ g : Ddual, g * u * g⁻¹ = v)
    (hchi : chi selected ∈ series (B.embedding (j t)))
 :
    let D0 := from_original_even phi f a m hf hm hfactor hcoprime recognition chi H hcover theta p t sign hsign DS selected hthree q hq hfield B j hj ht htq series hcov hdisjoint hchi
    ∀ (um : actualUpper (normal phi) (outerSubgroup phi (3^a)))
    (hum : (um : Ambient phi)∈H)
    (hperiodm : um^m=1)
    (horderm : orderOf (preimageMap (normal phi) (outerSubgroup phi (3^a)) um)=m)
    (hgenm : Subgroup.zpowers (preimageMap (normal phi) (outerSubgroup phi (3^a)) um)=⊤)
    (raw : ∀ l, TrialityCoprimePrimitiveContextR54.Context
      phi H (outerSubgroup phi (3^a)) um hum (MulEquiv.refl ((normal phi).subgroupOf H))
      (k := k) (p := p) phi (chi l)
      (TrialityA2EvenPrimitiveApplicationR54.selected_eq phi chi H theta t (from_incidence phi f recognition chi selected hthree H theta t D0 q hq B j hj ht htq series hcov hdisjoint hchi) l) (theta l))
    (K : Subgroup (Ambient phi))
    (act : K →* MulAut ((normal phi).subgroupOf H))
    (hstable : (outerLift phi m : Ambient phi)∈K)
    (l0 : Label)
    (hH : H=((SelectorStabilizerGeometryR2.automorphisms (theta l0)).comap act).map K.subtype)
    (haction : ∀ (b : K) (n : (normal phi).subgroupOf H),
      ((act b n : H) : Ambient phi)=(b : Ambient phi)*(n : H)*(b : Ambient phi)⁻¹)
    (hpower : ∀ n, D0.eta (act ⟨outerLift phi m,hstable⟩ n)=D0.parameterLine (t^(p^m)) n)
    (hseries : ∀ l, Irr.domainConjugate (act ⟨outerLift phi m,hstable⟩) (D0.rho l)∈Set.range D0.rho)
    (hproper : normal phi ⊓ H<normal phi),
    ∀ l, ∃ Q : CyclotomicMatchedPairRealization S (chi l).realization (characterStabilizer (chi l)),
      Q.pair.alpha.field=(theta l).field ∧ Q.pair.alpha.field=cyclotomicField 3 := by
  intro D0 um hum hperiodm horderm hgenm raw K act hstable l0 hH haction hpower hseries hproper
  exact TrialityA2OriginalFieldMatchedR54.original_even_from_field_and_incidence
    phi f a m hf hm hfactor hcoprime recognition chi H hcover theta t D0 selected hthree
    q hq hfield B j hj ht htq series hcov hdisjoint hchi um hum hperiodm horderm hgenm raw
    K act hstable l0 hH haction hpower hseries hproper

end Feit.TrialityA2OriginalFormMatchedR54
