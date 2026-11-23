import Feit.TrialityA2OriginalPrimaryMatchedR50
import Feit.SelectorStabilizerGeometryR2

/-! Original T4 normalizer membership, manuscript lines331--335. The SAME
literal primary lift acts on the actual finite Levi intersection through its
geometric stabilizer. Parameter covariance and the three distinct unipotent
degrees force fixation of the chosen theta, hence membership in its actual
normalizer. The literal conjugation square then feeds the already checked
primary consumer. No theta-fixity, primary membership or extension outcome is
an input. Original Levi preservation and the two ordinary covariance
applications remain precise source dictionaries. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2OriginalPrimaryNormalizerR50
open CharacterExtensions EvenDTrialityA2InvarianceR44
open CyclicAutomorphismAmbient G2PlusEvenFixedSubgroupR30
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 TrialityOriginalFullRealizationR48
open TrialityA2OriginalPrimaryDataR50

theorem original_primary_mem_normalizer
    {S T : Type} [Group S] [Fintype S] [Group T]
    (phi : MulAut S) (f a m : ℕ) (hf : Even f) (hfactor : 3*f=3^a*m)
    (chi : Label → Irr (normal phi))
    (H : Subgroup (Ambient phi)) (theta : Label → Irr ((normal phi).subgroupOf H))
    (t : T) (D : TrialityA2OriginalSeriesR49.RawEvenSource (normal phi) H chi theta t)
    (p : ℕ) (hp : p.Coprime 3)
    (K : Subgroup (Ambient phi))
    (act : K →* MulAut ((normal phi).subgroupOf H))
    (hstable : (outerLift phi m : Ambient phi)∈K)
    (l0 : Label)
    (hH : H=((SelectorStabilizerGeometryR2.automorphisms (theta l0)).comap act).map K.subtype)
    (hpower : ∀ n, D.eta (act ⟨outerLift phi m,hstable⟩ n)=D.parameterLine (t^(p^m)) n)
    (hseries : ∀ l, Irr.domainConjugate (act ⟨outerLift phi m,hstable⟩) (D.rho l)∈Set.range D.rho) :
    (outerLift phi m : Ambient phi)∈H := by
  let a3 : K := ⟨outerLift phi m,hstable⟩
  have ht := TrialityA2OriginalSeriesR49.RawEvenSource.parameter_order
    (normal phi) H chi theta t D
  have hEta : ∀ n, D.eta (act a3 n)=D.eta n := by
    intro n
    rw [hpower,original_parameter_primary_fixed t ht p m hp
      (original_cofactor_even f a m hf hfactor),← D.eta_eq]
  have hRho : ∀ n, D.rho l0 (act a3 n)=D.rho l0 n := by
    have he := domain_fixed D.q 1 D.q_ge_two (Or.inl rfl) D.rho
      (1 : ℚ) one_ne_zero D.rhoDegrees (act a3) hseries l0
    intro n
    simpa only [Irr.domainConjugate_apply] using congrArg (fun r : Irr ((normal phi).subgroupOf H) => r n) he
  rw [hH]
  refine ⟨a3,?_,rfl⟩
  change Irr.automorphism (act a3) (theta l0)=theta l0
  apply (Irr.automorphism_eq_self_iff (act a3) (theta l0)).mpr
  intro n
  rw [D.theta_twist,Irr.twist_apply,Irr.twist_apply,hEta,hRho]

theorem original_even_from_normalizer_geometry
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
  have hu3 := original_primary_mem_normalizer phi f a m hf hfactor
    (fun l => originalCharacter phi (chi l)) H theta t D p hp K act hstable l0 hH hpower hseries
  have hpower3 : ∀ n, D.eta (torusOriginal (normal phi) H (outerSubgroup phi m)
      (lowerAction (normal phi) H (outerSubgroup phi m) (outerLift phi m) hu3
        ⟨outerLift phi m,Subgroup.mem_zpowers _⟩ n))=
      D.parameterLine (t^(p^m)) (torusOriginal (normal phi) H (outerSubgroup phi m) n) := by
    intro n
    have he : torusOriginal (normal phi) H (outerSubgroup phi m)
        (lowerAction (normal phi) H (outerSubgroup phi m) (outerLift phi m) hu3
          ⟨outerLift phi m,Subgroup.mem_zpowers _⟩ n)=
        act ⟨outerLift phi m,hstable⟩ (torusOriginal (normal phi) H (outerSubgroup phi m) n) := by
      apply Subtype.ext
      apply Subtype.ext
      exact (haction ⟨outerLift phi m,hstable⟩
        (torusOriginal (normal phi) H (outerSubgroup phi m) n)).symm
    rw [he]
    exact hpower _
  exact TrialityA2OriginalPrimaryMatchedR50.original_even_from_literal_primary
    phi f a m hf hm hfactor hcoprime recognition chi H hcover theta hp t D
    um hum hperiodm horderm hgenm Dm hu3 hpower3 hproper

#check original_primary_mem_normalizer
#check original_even_from_normalizer_geometry
end Feit.TrialityA2OriginalPrimaryNormalizerR50
