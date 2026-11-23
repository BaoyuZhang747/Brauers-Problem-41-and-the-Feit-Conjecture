import Feit.TrialityA2OriginalIncidenceMatchedR54
import Feit.TrialityA2OriginalCharacteristicR54

/-! Original even-f A2 application at the actual field size q=p^f.
The characteristic coprimality assumption is removed using actual stabilizer
incidence and the original torus period. Existing normalizer and primitive
constructors supply the same full-stabilizer matched pair.
Actual split-Levi/series/normalizer/primitive population remains internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OriginalFieldMatchedR54
open CharacterExtensions EvenDTrialityA2InvarianceR44
open CyclicAutomorphismAmbient G2PlusEvenFixedSubgroupR30
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 TrialityOriginalFullRealizationR48
open TrialityA2EvenStabilizerApplicationR54 TrialityA2StabilizerIncidenceR54
open CyclicCharacterStabilizerR12

theorem original_even_from_field_and_incidence
    {S T Ddual Z N : Type} [Group S] [Fintype S] [Group T]
    [Group Ddual] [Group Z] [Group N]
    (phi : MulAut S) (f a m : ℕ) (hf : Even f) (hm : 0 < m)
    (hfactor : 3*f=3^a*m) (hcoprime : m.Coprime 3)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
    (chi : Label → Irr S)
    (H : Subgroup (Ambient phi)) (hcover : normal phi ⊔ H=⊤)
    (theta : Label → Irr ((normal phi).subgroupOf H))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    (t : T)
    (D0 : OrdinaryEvenData (normal phi) H (fun l => originalCharacter phi (chi l)) theta t)
    (selected : Label) (hthree : 3 ∣ Nat.card (stabilizer phi (chi selected)))
    (q : ℕ) (hq : D0.q = (q : ℤ)) (hfield : q = p ^ f)
    (B : NormalizerData Ddual Z N) (j : T →* Z) (hj : Function.Injective j)
    (ht : j t ∈ B.regular) (htq : j (t ^ q) ∈ B.regular)
    (series : Ddual → Set (Irr S))
    (hcov : ∀ u : T, ∀ psi ∈ series (B.embedding (j u)),
      Irr.automorphism (phi ^ f) psi ∈ series (B.embedding (j (u ^ q))))
    (hdisjoint : ∀ u v : Ddual, ∀ psi : Irr S, psi ∈ series u → psi ∈ series v →
      ∃ g : Ddual, g * u * g⁻¹ = v)
    (hchi : chi selected ∈ series (B.embedding (j t)))
    (um : actualUpper (normal phi) (outerSubgroup phi (3^a)))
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
    (hproper : normal phi ⊓ H<normal phi) :
    ∀ l, ∃ Q : CyclotomicMatchedPairRealization S (chi l).realization (characterStabilizer (chi l)),
      Q.pair.alpha.field=(theta l).field ∧ Q.pair.alpha.field=cyclotomicField 3 := by
  have hfpos : 0 < f := by
    have hpos : 0 < 3 ^ a * m := Nat.mul_pos (pow_pos (by decide) a) hm
    rw [← hfactor] at hpos
    omega
  have hperiod : t ^ ((q : ℤ)^2 + (1 : ℤ)*q + 1) = 1 := by
    simpa only [hq] using D0.parameter_period
  have hp := (TrialityA2OriginalCharacteristicR54.characteristic_and_form_from_actual_stabilizer
    phi (chi selected) f p q hfpos hfield recognition.order hthree B j hj t ht htq
    series hcov hdisjoint hchi 1 (Or.inl rfl) D0.parameter_ne_one hperiod).1
  exact TrialityA2OriginalIncidenceMatchedR54.original_even_from_incidence_and_normalizer
    phi f a m hf hm hfactor hcoprime recognition chi H hcover theta hp t D0 selected hthree
    q hq B j hj ht htq series hcov hdisjoint hchi um hum hperiodm horderm hgenm raw
    K act hstable l0 hH haction hpower hseries hproper

end Feit.TrialityA2OriginalFieldMatchedR54
