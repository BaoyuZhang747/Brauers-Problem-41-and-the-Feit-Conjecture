import Feit.TrialityNoPrimaryOriginalCasesR54
import Feit.TrialityA2OriginalFormMatchedR54

/-! Eighth raw alternative on the same fixed-point carrier and external character.
The A2-even constructor contains the original signed ordinary dictionaries and
primitive context; the retained theorem selects the form and constructs the
matched pair. Population of all original characters and actual cover identity
remain INTERNAL obligations, not inputs disguised as literature results. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityAllOriginalCasesR55
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open CharacterExtensions EvenDTrialityA2InvarianceR44 TrialityA2OriginalSeriesR49
open CyclicAutomorphismAmbient G2PlusEvenFixedSubgroupR30
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalTransportR45
open TrialityCoprimeOriginalLowerR47 TrialityOriginalFullRealizationR48
open TrialityA2EvenStabilizerApplicationR54 TrialityA2StabilizerIncidenceR54
open CyclicCharacterStabilizerR12 TrialityA2OriginalFormMatchedR54

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (F : End G)
  [Fintype (fixedPoints k F)]

inductive RawCase (chi : Irr (fixedPoints k F)) : Prop where
  | previous (D : TrialityNoPrimaryOriginalCasesR54.RawCase k G F chi) : RawCase chi
  | a2Even
    {T Ddual Z N : Type} [Group T]
    [Group Ddual] [Group Z] [Group N]
    (phi : MulAut (fixedPoints k F)) (f a m : ℕ) (hf : Even f) (hm : 0 < m)
    (hfactor : 3*f=3^a*m) (hcoprime : m.Coprime 3)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi (3*f))
    (labels : Label → Irr (fixedPoints k F))
    (H : Subgroup (Ambient phi)) (hcover : normal phi ⊔ H=⊤)
    (theta : Label → Irr ((normal phi).subgroupOf H))
    [IsAlgClosed k] {p : ℕ} [CharP k p]
    (t : T) (sign : ℤ) (hsign : sign = 1 ∨ sign = -1)
    (DS : OrdinaryFormData (normal phi) H (fun l => originalCharacter phi (labels l)) theta t sign)
    (selected : Label) (hthree : 3 ∣ Nat.card (stabilizer phi (labels selected)))
    (q : ℕ) (hq : DS.q = (q : ℤ)) (hfield : q = p ^ f)
    (B : NormalizerData Ddual Z N) (j : T →* Z) (hj : Function.Injective j)
    (ht : j t ∈ B.regular) (htq : j (t ^ q) ∈ B.regular)
    (series : Ddual → Set (Irr (fixedPoints k F)))
    (hcov : ∀ u : T, ∀ psi ∈ series (B.embedding (j u)),
      Irr.automorphism (phi ^ f) psi ∈ series (B.embedding (j (u ^ q))))
    (hdisjoint : ∀ u v : Ddual, ∀ psi : Irr (fixedPoints k F), psi ∈ series u → psi ∈ series v →
      ∃ g : Ddual, g * u * g⁻¹ = v)
    (hchi : labels selected ∈ series (B.embedding (j t))) :
    ∀ (um : actualUpper (normal phi) (outerSubgroup phi (3^a)))
    (hum : (um : Ambient phi)∈H)
    (hperiodm : um^m=1)
    (horderm : orderOf (preimageMap (normal phi) (outerSubgroup phi (3^a)) um)=m)
    (hgenm : Subgroup.zpowers (preimageMap (normal phi) (outerSubgroup phi (3^a)) um)=⊤)
    (raw : ∀ l, TrialityCoprimePrimitiveContextR54.Context
      phi H (outerSubgroup phi (3^a)) um hum (MulEquiv.refl ((normal phi).subgroupOf H))
      (k := k) (p := p) phi (labels l)
      (TrialityA2EvenPrimitiveApplicationR54.selected_eq phi labels H theta t (from_incidence phi f recognition labels selected hthree H theta t (from_original_even phi f a m hf hm hfactor hcoprime recognition labels H hcover theta p t sign hsign DS selected hthree q hq hfield B j hj ht htq series hcov hdisjoint hchi) q hq B j hj ht htq series hcov hdisjoint hchi) l) (theta l))
    (K : Subgroup (Ambient phi))
    (act : K →* MulAut ((normal phi).subgroupOf H))
    (hstable : (outerLift phi m : Ambient phi)∈K)
    (l0 : Label)
    (hH : H=((SelectorStabilizerGeometryR2.automorphisms (theta l0)).comap act).map K.subtype)
    (haction : ∀ (b : K) (n : (normal phi).subgroupOf H),
      ((act b n : H) : Ambient phi)=(b : Ambient phi)*(n : H)*(b : Ambient phi)⁻¹)
    (hpower : ∀ n, (from_original_even phi f a m hf hm hfactor hcoprime recognition labels H hcover theta p t sign hsign DS selected hthree q hq hfield B j hj ht htq series hcov hdisjoint hchi).eta (act ⟨outerLift phi m,hstable⟩ n)=(from_original_even phi f a m hf hm hfactor hcoprime recognition labels H hcover theta p t sign hsign DS selected hthree q hq hfield B j hj ht htq series hcov hdisjoint hchi).parameterLine (t^(p^m)) n)
    (hseries : ∀ l, Irr.domainConjugate (act ⟨outerLift phi m,hstable⟩) ((from_original_even phi f a m hf hm hfactor hcoprime recognition labels H hcover theta p t sign hsign DS selected hthree q hq hfield B j hj ht htq series hcov hdisjoint hchi).rho l)∈Set.range (from_original_even phi f a m hf hm hfactor hcoprime recognition labels H hcover theta p t sign hsign DS selected hthree q hq hfield B j hj ht htq series hcov hdisjoint hchi).rho)
    (hproper : normal phi ⊓ H<normal phi)
    (l : Label) (hselected : labels l=chi),
    RawCase chi

theorem full_stabilizer (chi : Irr (fixedPoints k F)) (D : RawCase k G F chi) :
    Nonempty (CyclotomicMatchedPairRealization (fixedPoints k F)
      chi.realization (characterStabilizer chi)) := by
  cases D with
  | previous D => exact TrialityNoPrimaryOriginalCasesR54.full_stabilizer k G F chi D
  | a2Even phi f a m hf hm hfactor hcoprime recognition labels H hcover theta t sign hsign DS selected hthree q hq hfield B j hj ht htq series hcov hdisjoint hchi um hum hperiodm horderm hgenm raw K act hstable l0 hH haction hpower hseries hproper l hselected =>
      obtain ⟨Q, _, _⟩ := TrialityA2OriginalFormMatchedR54.original_even_from_signed_field
        phi f a m hf hm hfactor hcoprime recognition labels H hcover theta t sign hsign DS selected hthree q hq hfield B j hj ht htq series hcov hdisjoint hchi um hum hperiodm horderm hgenm raw K act hstable l0 hH haction hpower hseries hproper l
      rw [← hselected]
      exact ⟨Q⟩

end Feit.TrialityAllOriginalCasesR55
