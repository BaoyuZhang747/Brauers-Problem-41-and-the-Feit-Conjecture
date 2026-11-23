import Feit.CarterOriginalFixedPairR26
import Feit.CyclicLiftCharacterReturnR15
import Feit.CyclotomicComplexCharacterCompatibilityR25

/-! The matched-pair tail for the actual cyclic lift n*phi. The prescribed
source Xi and the already constructed upper E remain fixed. Its universal
source-response law is an intermediate theorem supplied by the original
opposite construction, not a new cited input or a matched-pair assumption.
The exact normal intersection, source field, quotient line and Brauer models
are retained. This helper alone receives no original manuscript coverage. -/
noncomputable section
namespace Feit.CyclicLiftOppositeMatchedPairR28
open CyclicAutomorphismAmbient
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom)
open OriginalCoefficientQuotientReturnR15 (coordinate)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {G : Type*} [Group G] [Fintype G]
  (phi : MulAut G) (L : Subgroup G) (n : G)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set G))
  (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)

local notation "H0" => carrier phi L n
local notation "N0" => normal phi
local notation "M0" => (normal phi ⊓ carrier phi L n : Subgroup (Ambient phi))

def normalLeviEquiv : M0 ≃* L :=
  (MulEquiv.subgroupCongr ((inf_comm _ _).trans
    (CyclicLiftQuotientR14.intersection phi L n hL hn r horder hfix hpow))).trans
      (CyclicLiftGeometryR14.lowerEquiv phi L).symm

theorem normalLeviEquiv_value (x : M0) :
    (SemidirectProduct.inl
      ((normalLeviEquiv phi L n hL hn r horder hfix hpow x : L) : G) : Ambient phi) = x := by
  change ((CyclicLiftGeometryR14.lowerEquiv phi L)
    (normalLeviEquiv phi L n hL hn r horder hfix hpow x) : Ambient phi) = x
  exact congrArg (fun y : CyclicLiftGeometryR14.lower phi L => (y : Ambient phi))
    ((CyclicLiftGeometryR14.lowerEquiv phi L).apply_symm_apply _)

variable (lam : OrdinaryIrreducibleCharacter L)

def normalCharacter : OrdinaryIrreducibleCharacter M0 :=
  lam.pullbackOfEquiv (normalLeviEquiv phi L n hL hn r horder hfix hpow)

theorem normalCharacter_field :
    (normalCharacter phi L n hL hn r horder hfix hpow lam).field = lam.field :=
  OrdinaryIrreducibleCharacter.pullback_field lam
    (normalLeviEquiv phi L n hL hn r horder hfix hpow).toMonoidHom
    (normalLeviEquiv phi L n hL hn r horder hfix hpow).surjective

variable (Xi : Representation ℂ (carrier phi L n) (Fin lam.dimension → ℂ))
  (hext : ∀ l : L, Xi (lowerHom phi L n l) = lam.representation l)

def lowerCharacter : Irr H0 := Irr.ofOrdinary
  (CyclicLiftFiniteCyclotomicModelR16.ordinary phi L n lam.representation Xi hext lam.irreducible)

theorem lowerCharacter_normal (x : M0) :
    lowerCharacter phi L n lam Xi hext (Subgroup.inclusion inf_le_right x) =
      (normalCharacter phi L n hL hn r horder hfix hpow lam).character x := by
  have hx : lowerHom phi L n (normalLeviEquiv phi L n hL hn r horder hfix hpow x) =
      Subgroup.inclusion inf_le_right x :=
    Subtype.ext (normalLeviEquiv_value phi L n hL hn r horder hfix hpow x)
  change LinearMap.trace ℂ _ (Xi (Subgroup.inclusion inf_le_right x)) =
    LinearMap.trace ℂ _ (lam.representation
      (normalLeviEquiv phi L n hL hn r horder hfix hpow x))
  rw [← hx, hext]

include hext in
private theorem source_return (gamma : ℂ ≃+* ℂ)
    (hval : ∀ l : L, gamma (lam.character l) = lam.character l) :
    letI := lowerNormal phi L n hL hn
    ∃ nu : H0 ⧸ (CyclicLiftGeometryR14.lower phi L).subgroupOf H0 →* ℂˣ,
      ∃ A : (Fin lam.dimension → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin lam.dimension → ℂ),
        ∀ h x, A (Xi h x) = (nu (QuotientGroup.mk'
          ((CyclicLiftGeometryR14.lower phi L).subgroupOf H0) h) : ℂ) • Xi h (A x) := by
  letI : Representation.IsIrreducible lam.representation := lam.irreducible
  letI : Nontrivial lam.representation.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ L) lam.representation.asModule
  letI : Nontrivial (Fin lam.dimension → ℂ) :=
    lam.representation.asModuleEquiv.symm.toEquiv.nontrivial
  have hd : 0 < lam.dimension := by
    simpa only [Module.finrank_fin_fun] using
      (Module.finrank_pos : 0 < Module.finrank ℂ (Fin lam.dimension → ℂ))
  letI : Nonempty (Fin lam.dimension) := ⟨⟨0, hd⟩⟩
  have he : coordinate (LinearEquiv.refl ℂ (Fin lam.dimension → ℂ))
      lam.representation = lam.representation := by
    apply MonoidHom.ext
    intro l
    apply LinearMap.ext
    intro x
    rfl
  have hs : coordinateScalarExtension (RingHom.id ℂ) lam.representation =
      lam.representation := by
    apply MonoidHom.ext
    intro l
    change Matrix.toLin' (LinearMap.toMatrix' (lam.representation l)) = lam.representation l
    exact Matrix.toLin'_toMatrix' (lam.representation l)
  letI : Representation.IsIrreducible
      (coordinateScalarExtension (RingHom.id ℂ)
        (coordinate (LinearEquiv.refl ℂ (Fin lam.dimension → ℂ)) lam.representation)) := by
    rw [he, hs]
    exact lam.irreducible
  letI := lowerNormal phi L n hL hn
  obtain ⟨nu, A, _, hA⟩ := CyclicLiftCharacterReturnR15.exists_source_return
    phi L n hL hn Xi lam.representation hext
    (LinearEquiv.refl ℂ (Fin lam.dimension → ℂ)) (RingHom.id ℂ) gamma hval
  exact ⟨nu, A, hA⟩

variable (chi : OrdinaryIrreducibleCharacter G)
  (E : Representation ℂ (Ambient phi) (Fin chi.dimension → ℂ))
  (hEirr : Representation.IsIrreducible E)
  (hEinl : ∀ g : G, E (SemidirectProduct.inl g) = chi.representation g)

def upperCharacter : Irr (Ambient phi) := Irr.ofOrdinary
  { dimension := chi.dimension, representation := E, irreducible := hEirr }

local notation "ell" => transportedLine phi L n hL hn r horder hfix hpow

variable
  (hresponse : letI := lowerNormal phi L n hL hn
    ∀ (gamma : ℂ ≃+* ℂ)
      (A : (Fin lam.dimension → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin lam.dimension → ℂ))
      (nu : carrier phi L n ⧸ (CyclicLiftGeometryR14.lower phi L).subgroupOf
        (carrier phi L n) →* ℂˣ),
      (∀ h x, A (Xi h x) = (nu (QuotientGroup.mk'
        ((CyclicLiftGeometryR14.lower phi L).subgroupOf (carrier phi L n)) h) : ℂ) • Xi h (A x)) →
      (∀ g, gamma (chi.character g) = chi.character g) →
      ∀ a, gamma (E.character a) =
        (transportedLine phi L n hL hn r horder hfix hpow nu
          (QuotientGroup.mk' (normal phi) a) : ℂ) * E.character a)
  (hBA : BrauerRealisationInput (Ambient phi))
  (hBH : BrauerRealisationInput (carrier phi L n))

include hresponse in
theorem exists_galois_returns (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hLam : FixesFieldInCyclotomicClosure lam.field tau)
    (hChi : FixesFieldInCyclotomicClosure chi.field tau) :
    letI := lowerNormal phi L n hL hn
    ∃ nu : H0 ⧸ (CyclicLiftGeometryR14.lower phi L).subgroupOf H0 →* ℂˣ,
      Irr.galoisConjugate hBA tau (upperCharacter phi chi E hEirr) =
        (upperCharacter phi chi E hEirr).twist (((ell) nu).comp (QuotientGroup.mk' N0)) ∧
      Irr.galoisConjugate hBH tau (lowerCharacter phi L n lam Xi hext) =
        (lowerCharacter phi L n lam Xi hext).twist
          (((ell) nu).comp ((QuotientGroup.mk' N0).comp (carrier phi L n).subtype)) := by
  letI := lowerNormal phi L n hL hn
  obtain ⟨gamma, hgamma⟩ := CyclotomicComplexAutomorphismR25.exists_extension tau
  have hLval : ∀ l : L, gamma (lam.character l) = lam.character l :=
    CyclotomicComplexCharacterCompatibilityR25.fixes_character
      tau gamma hgamma (Irr.ofOrdinary lam) hLam
  have hCval : ∀ g : G, gamma (chi.character g) = chi.character g :=
    CyclotomicComplexCharacterCompatibilityR25.fixes_character
      tau gamma hgamma (Irr.ofOrdinary chi) hChi
  obtain ⟨nu, A, hA⟩ := source_return phi L n hL hn lam Xi hext gamma hLval
  refine ⟨nu, ?_, ?_⟩
  · apply (CyclotomicComplexCharacterCompatibilityR25.galois_twist_iff
      tau gamma hgamma hBA (upperCharacter phi chi E hEirr) _).mpr
    intro a
    exact hresponse gamma A nu hA hCval a
  · apply (CyclotomicComplexCharacterCompatibilityR25.galois_twist_iff
      tau gamma hgamma hBH (lowerCharacter phi L n lam Xi hext) _).mpr
    intro h
    change gamma (Xi.character h) =
      ((ell) nu (QuotientGroup.mk' N0 h.val) : ℂ) * Xi.character h
    rw [CyclicLiftQuotientR14.transportedLine_mk]
    exact CyclicComplexCharacterReturnR20.character_return Xi gamma A
      (fun h => (nu (QuotientGroup.mk'
        ((CyclicLiftGeometryR14.lower phi L).subgroupOf H0) h) : ℂ)) hA h

variable
  (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
  (hcenter : Subgroup.center G = ⊥) (hproper : L < ⊤) (hfield : chi.field ≤ lam.field)

def pair : CyclotomicMatchedPairData N0 H0
    (chi.pullbackOfEquiv (normalEquiv phi).symm) (conjugationImage N0) := by
  let Xhat := upperCharacter phi chi E hEirr
  let Yhat := lowerCharacter phi L n lam Xi hext
  let upper := (hBA.realise Xhat.realization).representation
  let lowerRep := (hBH.realise Yhat.realization).representation
  let geo := CyclicOuterFaithfulGeometryR24.geometry phi houter hcenter L n hL hn
    r horder hfix hpow hproper
  refine cyclotomicMatchedPairOfRepresentations N0 H0
    (chi.pullbackOfEquiv (normalEquiv phi).symm)
    (normalCharacter phi L n hL hn r horder hfix hpow lam) geo upper lowerRep ?_ ?_
    (1 : Subgroup.centralizer (N0 : Set (Ambient phi)) →* cyclotomicClosureˣ) ?_ ?_ ?_
  · intro x
    have hx : (SemidirectProduct.inl ((normalEquiv phi).symm x) : Ambient phi) = x.val :=
      congrArg Subtype.val ((normalEquiv phi).apply_symm_apply x)
    refine ((hBA.realise Xhat.realization).affords x.val).trans
      ((congrFun Xhat.realization_character x.val).trans ?_)
    change E.character x.val = chi.character ((normalEquiv phi).symm x)
    rw [← hx]
    exact congrArg (LinearMap.trace ℂ _) (hEinl ((normalEquiv phi).symm x))
  · intro x
    exact ((hBH.realise Yhat.realization).affords _).trans
      ((congrFun Yhat.realization_character _).trans
        (lowerCharacter_normal phi L n hL hn r horder hfix hpow lam Xi hext x))
  · intro d v
    have hd : d.val = 1 := CyclicOuterFaithfulGeometryR24.centralizer_eq_one
      phi houter hcenter d d.property
    change upper d.val v = (1 : cyclotomicClosure) • v
    rw [hd, map_one]
    simp only [Module.End.one_apply, one_smul]
  · intro d v
    have hd : d.val = 1 := CyclicOuterFaithfulGeometryR24.centralizer_eq_one
      phi houter hcenter d d.property
    have hd' : (⟨d.val, geo.centralizer_le d.property⟩ : H0) = 1 := Subtype.ext hd
    change lowerRep ⟨d.val, geo.centralizer_le d.property⟩ v = (1 : cyclotomicClosure) • v
    rw [hd', map_one]
    simp only [Module.End.one_apply, one_smul]
  · intro tau hAlpha
    have hLam : FixesFieldInCyclotomicClosure lam.field tau := by
      rw [← normalCharacter_field phi L n hL hn r horder hfix hpow lam]
      exact hAlpha
    have hChi : FixesFieldInCyclotomicClosure chi.field tau := fun z hz => hLam z (hfield hz)
    obtain ⟨nu, hX, hY⟩ := exists_galois_returns phi L n hL hn r horder hfix hpow
      lam Xi hext chi E hEirr hresponse hBA hBH tau hLam hChi
    obtain ⟨Q, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
      N0 H0 Xhat Yhat hBA hBH tau ((ell) nu) hX hY
    exact ⟨Q⟩

theorem pair_alpha :
    (pair phi L n hL hn r horder hfix hpow lam Xi hext chi E hEirr hEinl
      hresponse hBA hBH houter hcenter hproper hfield).alpha =
        normalCharacter phi L n hL hn r horder hfix hpow lam := rfl

theorem pair_lower_field :
    (pair phi L n hL hn r horder hfix hpow lam Xi hext chi E hEirr hEinl
      hresponse hBA hBH houter hcenter hproper hfield).alpha.field = lam.field :=
  normalCharacter_field phi L n hL hn r horder hfix hpow lam

theorem pair_upper_character (a : Ambient phi) :
    ((pair phi L n hL hn r horder hfix hpow lam Xi hext chi E hEirr hEinl
      hresponse hBA hBH houter hcenter hproper hfield).upper.character a : ℂ) = E.character a :=
  ((hBA.realise (upperCharacter phi chi E hEirr).realization).affords a).trans
    (congrFun (upperCharacter phi chi E hEirr).realization_character a)

theorem pair_lower_character (h : H0) :
    ((pair phi L n hL hn r horder hfix hpow lam Xi hext chi E hEirr hEinl
      hresponse hBA hBH houter hcenter hproper hfield).lower.character h : ℂ) = Xi.character h :=
  ((hBH.realise (lowerCharacter phi L n lam Xi hext).realization).affords h).trans
    (congrFun (lowerCharacter phi L n lam Xi hext).realization_character h)

end Feit.CyclicLiftOppositeMatchedPairR28
