import Feit.TrialityA2EvenPrimitiveApplicationR54
import Feit.TrialityA2OriginalPrimaryNormalizerR50

/-! Same original even-f A2 pair from actual normalizer geometry and primitive
finite-Levi source data. The retained constructor derives primary membership,
eta invariance, exact period and complementary factors. Dm is constructed
internally for the same original three-label series. Geometric population and
ordinary dictionaries remain internal, not asserted globally here. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2NormalizerPrimitiveApplicationR54
open CharacterExtensions EvenDTrialityA2InvarianceR44
open CyclicAutomorphismAmbient G2PlusEvenFixedSubgroupR30
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 TrialityOriginalFullRealizationR48

theorem original_even_from_primitive_normalizer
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
    (raw : ∀ l, TrialityCoprimePrimitiveContextR54.Context
      phi H (outerSubgroup phi (3^a)) um hum (MulEquiv.refl ((normal phi).subgroupOf H))
      (k := k) (p := p) phi (chi l)
      (TrialityA2EvenPrimitiveApplicationR54.selected_eq phi chi H theta t D l) (theta l))
    (K : Subgroup (Ambient phi))
    (act : K →* MulAut ((normal phi).subgroupOf H))
    (hstable : (outerLift phi m : Ambient phi)∈K)
    (l0 : Label)
    (hH : H=((SelectorStabilizerGeometryR2.automorphisms (theta l0)).comap act).map K.subtype)
    (haction : ∀ (b : K) (n : (normal phi).subgroupOf H),
      ((act b n : H) : Ambient phi)=(b : Ambient phi)*(n : H)*(b : Ambient phi)⁻¹)
    (hpower : ∀ n, D.eta (act ⟨outerLift phi m,hstable⟩ n)=D.parameterLine (t^(p^m)) n)
    (hseries : ∀ l, Irr.domainConjugate (act ⟨outerLift phi m,hstable⟩) (D.rho l)∈Set.range D.rho)
    (hproper : normal phi ⊓ H<normal phi) :
    ∀ l, ∃ Q : CyclotomicMatchedPairRealization S (chi l).realization (characterStabilizer (chi l)),
      Q.pair.alpha.field=(theta l).field ∧ Q.pair.alpha.field=cyclotomicField 3 := by
  have Dm : ∀ l, TrialityFiniteLeviOriginalLocalR48.Source
      («N» := normal phi) (H := H) (E := outerSubgroup phi (3^a)) (u := um) (huH := hum)
      (k := k) (p := p) (chi := originalCharacter phi (chi l)) (theta := theta l) := by
    intro l
    have heq : VirtualFiberProduct.pullbackIrr
        (MulEquiv.refl ((normal phi).subgroupOf H)) (theta l) = theta l := by
      apply Irr.ext
      intro n
      exact VirtualFiberProduct.pullbackIrr_apply _ _ n
    simpa only [heq] using
      (TrialityCoprimePrimitiveContextR54.Context.source phi H (outerSubgroup phi (3^a)) um hum
        (MulEquiv.refl ((normal phi).subgroupOf H)) (raw l))
  exact TrialityA2OriginalPrimaryNormalizerR50.original_even_from_normalizer_geometry
    phi f a m hf hm hfactor hcoprime recognition chi H hcover theta hp t D
    um hum hperiodm horderm hgenm Dm K act hstable l0 hH haction hpower hseries hproper

end Feit.TrialityA2NormalizerPrimitiveApplicationR54
