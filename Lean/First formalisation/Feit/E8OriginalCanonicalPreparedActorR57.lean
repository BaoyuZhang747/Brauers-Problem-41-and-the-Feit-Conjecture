import Feit.E8FiveOriginalPrincipalPreparedActorR55
import Feit.E8OriginalCanonicalGeneratorR57
import Feit.CyclicPairSwapActionR20

/-! Original split-principal equal-label application to the GIVEN character.
Canonical Jordan/cover/product/partition and HC source inputs construct the
family and occurrence. The actual paired positive generator law gives the
full ambient covariance using intrinsic class invariance. ONE retained
prepared actor call selects Xi before W and the same W is specialized.
Original model/Carter/torus/positive-generator/full-actor applicability remains
explicit; this theorem does not assert those dictionaries for arbitrary data.
The actual A4 labeling of the same W remains an explicit output continuation.
No new classification, source inhabitant or whole-family credit is asserted. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct Classical
namespace Feit.E8OriginalCanonicalPreparedActorR57

private def covarianceSubgroup {G A Lbl : Type} [Group G] [Group A]
    (act : A →* MulAut G) (labels : A →* Equiv.Perm Lbl)
    (family : Lbl → Irr G) : Subgroup A where
  carrier := {a | ∀ i, Irr.automorphism (act a) (family i) = family (labels a i)}
  one_mem' := by
    intro i
    rw [map_one, map_one, Irr.automorphism_one]
    rfl
  mul_mem' := by
    intro a b ha hb i
    rw [map_mul, Irr.automorphism_mul, hb, ha, map_mul]
    rfl
  inv_mem' := by
    intro a ha i
    have he : labels a (labels a⁻¹ i) = i := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have hh := ha (labels a⁻¹ i)
    rw [he] at hh
    have ht := congrArg (Irr.automorphism (act a⁻¹)) hh
    rw [← Irr.automorphism_mul, ← map_mul, inv_mul_cancel, map_one,
      Irr.automorphism_one] at ht
    exact ht.symm

private theorem ambient_family_covariance {G Lbl : Type} [Group G] [Fintype G]
    (phi : MulAut G) (htwo : 2 ∣ orderOf phi)
    (family : (Lbl × Lbl) → Irr G)
    (hgen : ∀ pair, Irr.automorphism phi (family pair) = family pair.swap) :
    ∀ (a : CyclicAutomorphismAmbient.Ambient phi) (pair : Lbl × Lbl) (g : G),
      family pair (a.left * (a.right : MulAut G) g * a.left⁻¹) =
        family (CyclicPairSwapActionR20.action Lbl phi htwo a pair) g := by
  let act := CyclicLiftSourceTransportR14.action phi
  let labels := CyclicPairSwapActionR20.action Lbl phi htwo
  let S := covarianceSubgroup act labels family
  have hn : ∀ g : G, (SemidirectProduct.inl g : CyclicAutomorphismAmbient.Ambient phi) ∈ S := by
    intro g pair
    change Irr.automorphism (CyclicLiftSourceTransportR14.action phi
      (SemidirectProduct.inl g)) (family pair) =
      family (CyclicPairSwapActionR20.action Lbl phi htwo (SemidirectProduct.inl g) pair)
    rw [CyclicLiftSourceTransportR14.action_inl, CyclicPairSwapActionR20.action_inl]
    apply (Irr.automorphism_eq_self_iff (MulAut.conj g) (family pair)).mpr
    intro x
    exact Irr.apply_conj (family pair) x g
  have hg : CyclicAutomorphismRepresentationR14.generatorElement phi ∈ S := by
    intro pair
    change Irr.automorphism (act (CyclicAutomorphismRepresentationR14.generatorElement phi))
      (family pair) = family (CyclicPairSwapActionR20.action Lbl phi htwo
        (CyclicAutomorphismRepresentationR14.generatorElement phi) pair)
    rw [CyclicPairSwapActionR20.action_generator]
    have he : act (CyclicAutomorphismRepresentationR14.generatorElement phi) = phi := by
      ext x
      change CyclicLiftSourceTransportR14.action phi
        (CyclicAutomorphismRepresentationR14.generatorElement phi) x = phi x
      rw [CyclicLiftSourceTransportR14.action_apply]
      change (1 : G) * phi x * (1 : G)⁻¹ = phi x
      simp only [one_mul, inv_one, mul_one]
    rw [he]
    exact hgen pair
  have hall : ∀ a : CyclicAutomorphismAmbient.Ambient phi, a ∈ S := by
    intro a
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp a.right.property
    have hr : a.right = CyclicAutomorphismAmbient.generatorAut phi ^ z := by
      apply Subtype.ext
      exact hz.symm
    have hm : (SemidirectProduct.inr a.right : CyclicAutomorphismAmbient.Ambient phi) ∈ S := by
      rw [hr, map_zpow]
      exact S.zpow_mem hg z
    rw [← SemidirectProduct.inl_left_mul_inr_right a]
    exact S.mul_mem (hn a.left) hm
  intro a pair g
  have hinv : labels a⁻¹ = labels a := by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp a.right.property
    have hr : a.right = CyclicAutomorphismAmbient.generatorAut phi ^ z := by
      apply Subtype.ext
      exact hz.symm
    have hl : labels a = (Equiv.prodComm Lbl Lbl : Equiv.Perm (Lbl × Lbl)) ^ z := by
      rw [← SemidirectProduct.inl_left_mul_inr_right a, map_mul]
      change CyclicPairSwapActionR20.action Lbl phi htwo (SemidirectProduct.inl a.left) * _ = _
      rw [CyclicPairSwapActionR20.action_inl, one_mul, hr, map_zpow, map_zpow]
      change (CyclicPairSwapActionR20.action Lbl phi htwo
        (CyclicAutomorphismRepresentationR14.generatorElement phi)) ^ z = _
      rw [CyclicPairSwapActionR20.action_generator]
    have hm := CyclicPairStabilizerR20.zpow_mod_two (Equiv.prodComm Lbl Lbl)
      (CyclicPairSwapActionR20.swap_square Lbl) z
    rw [map_inv, hl, ← hm]
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · rw [hz, zpow_zero, inv_one]
    · rw [hz, zpow_one]
      rfl
  have he : labels a (labels a⁻¹ pair) = pair := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hh := hall a (labels a⁻¹ pair)
  rw [he] at hh
  have hv := congrArg (fun chi : Irr G => chi (act a g)) hh
  rw [Irr.automorphism_apply, MulEquiv.symm_apply_apply, hinv] at hv
  simpa only [act, CyclicLiftSourceTransportR14.action_apply] using hv.symm

universe uA uB uM uD uE uJ

private theorem map_selected_tail
    {A : Sort uA} {B : A → Sort uB}
    {P Q : (a : A) → B a → Prop}
    {M : Sort uM} {D : M → Sort uD} {N : (m : M) → D m → Prop}
    {E : (a : A) → B a → (m : M) → D m → Sort uE}
    {J : (a : A) → (b : B a) → (m : M) → (d : D m) → E a b m d → Sort uJ}
    {R S : (a : A) → (b : B a) → (m : M) → (d : D m) →
      (e : E a b m d) → J a b m d e → Prop}
    (h : ∃ a b, P a b ∧ Q a b ∧ ∃ m d, N m d ∧ ∃ e j, R a b m d e j)
    (hmap : ∀ a b m d e j, R a b m d e j → S a b m d e j) :
    ∃ a b, P a b ∧ Q a b ∧ ∃ m d, N m d ∧ ∃ e j, S a b m d e j := by
  obtain ⟨a, b, hp, hq, m, d, hn, e, j, hr⟩ := h
  exact ⟨a, b, hp, hq, m, d, hn, e, j, hmap a b m d e j hr⟩


open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open CarterOriginalPositiveConjugateR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (lowerHom)
open CarterGammaInvariantFormR17 CarterGammaReflectionGenerationR17
open CarterGammaWordMinimumR17 CarterGammaCoxeterPresentationR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [hSimple : IsSimpleGroup G]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)
  (u : D.W) (hu : C.imageSimple u (∅ : Finset I) = ∅)
  (lam : C.levi (∅ : Finset I) →* ℂˣ)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi (∅ : Finset I),
    Xi (lowerHom F.phi (C.levi (∅ : Finset I)) (C.representative u) l) = (linearCharacterRepresentation lam) l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)))
  (hpositive : Set.MapsTo (relativeEquiv C (∅ : Finset I) u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam))
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam)))

  (hwhole : ∀ w : D.W, pairStabilizes C (∅ : Finset I) (linearCharacterRepresentation lam) w ↔
    w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
      C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam))


local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) (∅ : Finset I) u hu
local notation "FM" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) (∅ : Finset I) (Finset.empty_subset _) (rhoK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b (∅ : Finset I)))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b (∅ : Finset I) (Finset.empty_subset _))))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi (∅ : Finset I) (linearCharacterRepresentation lam)
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ


variable (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})


variable {H SC A : Type} [Group H] [Group SC] [Group A] [Fintype A]
  (E : Set (Irr G)) (UH : Set (Irr H)) (UC : Set (Irr SC)) (UA : Set (Irr A))
  (Jcanon : E ≃ UH) (cover : UH ≃ UC) (product : UC ≃ UA × UA)
  (partitions : UA ≃ PartitionJordanStringsR3.PartitionOf 5)
  (q : SC →* H) (e : SC ≃* A × A)
  (hcover : ∀ (v : UH) (c : SC), (cover v).val c = v.val (q c))
  (hproductTrace : ∀ (v : UC) (c : SC), v.val c =
    (product v).1.val (e c).1 * (product v).2.val (e c).2)
  (beta : MulAut H) (gamma : MulAut SC) (a1 a2 : MulAut A)
  (hstable : ∀ v : E, Irr.automorphism F.phi v.val ∈ E)
  (hJ : ∀ (v : E) (h : H),
    (Jcanon ⟨Irr.automorphism F.phi v.val, hstable v⟩).val (beta h) = (Jcanon v).val h)
  (hq : ∀ c : SC, q (gamma c) = beta (q c))
  (hchart : ∀ c : SC, e (gamma c) = (a1 (e c).2, a2 (e c).1))
  (hfix1 : ∀ (v : UA) (x : A), v.val (a1 x) = v.val x)
  (hfix2 : ∀ (v : UA) (x : A), v.val (a2 x) = v.val x)
  (B : Subgroup A)
  (hprincipal : ∀ v : UA, characterInnerProduct (v.val : A → ℂ)
    (inducedCharacterFunction B (fun _ => (1 : ℂ))) ≠ 0)
  (hfull : Function.Surjective (CyclicLiftSourceTransportR14.action F.phi))
  (chi : Irr G)

local notation "familyIrr" => E8OriginalCanonicalPrincipalFamilyR57.characters
  E UH UC UA Jcanon cover product partitions
local notation "familyCharacter" => (fun pair => (familyIrr pair : G → ℂ))

variable
  (hHC : ∀ v : E,
    characterInnerProduct (v.val : G → ℂ)
      (inducedCharacterFunction (C.parabolic b (∅ : Finset I))
        (Representation.character (MonoidHom.comp (linearCharacterRepresentation lam)
  (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset _)))))) =
    characterInnerProduct (fun x : A × A => (cover (Jcanon v)).val (e.symm x))
      (fun x : A × A => inducedCharacterFunction B (fun _ => (1 : ℂ)) x.1 *
        inducedCharacterFunction B (fun _ => (1 : ℂ)) x.2))

/-- Prepared same-family output, with actual parameter and period obligations discharged. -/
def OriginalCanonicalPreparedActorResult
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1) : Prop :=
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi (∅ : Finset I)) (C.representative u)
      (F.levi_map (∅ : Finset I)) (hn)
    ∃ W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F (∅ : Finset I) (Finset.empty_subset _) u hu (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl,
    ∃ T : Finset (X ⧸ C.rootSpan (∅ : Finset I)),
    ∃ hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam),
    ∃ hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan (∅ : Finset I))),
    ∃ hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam)) q,
    let rayIndex : T → Ray := fun i => ⟨i.val, hTall i i.property, hrays i i.property⟩
    let M := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin
    ∃ param : T → ℚ,
    ∃ Ψ : CoxeterHeckePresentationR2.Algebra K M (fun i => (param i : K)) ≃ₐ[K]
        Representation.IntertwiningMap (RK) (RK),
      (∀ i : T, 1 < param i) ∧
      (∀ i : T, (Ψ (CoxeterHeckePresentationR2.generator K M
        (fun j => (param j : K)) i)).toLinearMap =
          (W.normalizations.data (rayIndex i)).2.2.2) ∧
      (∀ i, param i = (Fintype.card k : ℚ)) ∧
      ∃ tau : Equiv.Perm ↥T,
        (∀ i : T, ∃ c : ℚ, 0 < c ∧
          relativeEquiv C (∅ : Finset I) u hu (i : X ⧸ C.rootSpan (∅ : Finset I)) =
            c • (tau i : X ⧸ C.rootSpan (∅ : Finset I))) ∧
        (∀ i j, M (tau i) (tau j) = M i j) ∧
        (∀ i, param (tau i) = param i) ∧
      let E := W.extension.E
      let U := Representation.asGroupHom E
        (CyclicAutomorphismRepresentationR14.generatorElement F.phi)
      let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K M param (RK) Ψ
      let line := CyclicLiftQuotientR14.transportedLine (Z := Kˣ) F.phi
        (C.levi (∅ : Finset I)) (C.representative u) (F.levi_map (∅ : Finset I)) (hn) r horder
        (F.fixes_representatives u)
        (CarterRepresentativeDefectR15.power_mem_levi C (∅ : Finset I) u r hweyl)
      ∀ (ell : (Fin 4 ⊕ Fin 4) ≃ ↥T),
        (∀ i j : Fin 4,
          M (ell (Sum.inl i)) (ell (Sum.inl j)) = CoxeterMatrix.A 4 i j) →
        (∀ i j : Fin 4,
          M (ell (Sum.inr i)) (ell (Sum.inr j)) = CoxeterMatrix.A 4 i j) →
        (∀ i j : Fin 4, M (ell (Sum.inl i)) (ell (Sum.inr j)) = 2) →
        (∀ i : Fin 4, tau (ell (Sum.inr i)) = ell (Sum.inl i)) →
        (∀ i : Fin 4, tau (ell (Sum.inl i)) = ell (Sum.inr i.rev)) →
      let s := W.extension.z
      ∃ hs : s ≠ 0,
      ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
          (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
            CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)),
      (∀ i, param i = s ^ 2) ∧
      let alphaT :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      RationalA4TensorActionR19.Holds s hs (RK) alphaT U ∧
      ∃ (m : ℕ) (d₀ : Fin m → ℕ), (∀ i, NeZero (d₀ i)) ∧
      ∃ eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
        ∀ i, Matrix (Fin (d₀ i)) (Fin (d₀ i)) ℚ,
      ∃ j0 : ∀ i : Fin m × Fin m, Fin (d₀ i.1) × Fin (d₀ i.2),
      Nonempty (CarterCyclotomicCommonReturnR22.Witness
          C hstruct hroot hlevi F (∅ : Finset I) (Finset.empty_subset _) u hu (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam) Xi hext hB
          r horder hweyl W (fun i => Fin (d₀ i)) M param Ψ s eH eA j0 chi) ∧
      Nonempty (CyclotomicMatchedPairRealization G chi.realization
          (CyclicAutomorphismAmbient.characterStabilizer chi))

private theorem specialize_same_family
    (characters : (PartitionJordanStringsR3.PartitionOf 5 ×
      PartitionJordanStringsR3.PartitionOf 5) → G → ℂ)
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (fEta : Representation.IntertwiningMap chi.realization.representation
      (Representation.coind (C.parabolic b (∅ : Finset I)).subtype (MonoidHom.comp (linearCharacterRepresentation lam)
  (LeviSplit.projection (LeviGeometry.full (hg) b (∅ : Finset I) (Finset.empty_subset _))))))
    (hfEta : fEta ≠ 0) (i : PartitionJordanStringsR3.PartitionOf 5)
    (hEta : ∀ g, chi g = characters (i,i) g)
    (hresult : E8FiveOriginalPrincipalPreparedActorR55.OriginalPrincipalPreparedActorResult
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (u := u) (hu := hu) (lam := lam) (Xi := Xi) (hext := hext)
      (hB := hB) (characters := characters) r horder hweyl) :
    OriginalCanonicalPreparedActorResult
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (u := u) (hu := hu) (lam := lam) (Xi := Xi) (hext := hext)
      (hB := hB) (chi := chi) r horder hweyl := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi (∅ : Finset I))
    (C.representative u) (F.levi_map ∅) (hn)
  obtain ⟨W, T, hTall, hlin, hrays, param, Psi, hpos, hPsi, hcard,
    tau, htau, hM, hparam, htail⟩ := hresult
  refine ⟨W, T, hTall, hlin, hrays, param, Psi, hpos, hPsi, hcard,
    tau, htau, hM, hparam, ?_⟩
  intro E U alphaH line ell hleft hright hcross hswap hturn
  exact map_selected_tail (htail ell hleft hright hcross hswap hturn)
    (fun hs eH m d0 eA j0 hchars => hchars chi fEta hfEta i hEta)

variable
  (pi : Multiplicative TypeA4PairGlueLatticeR20.glued →* C.levi (∅ : Finset I))
  (hpi : Function.Surjective pi)
  {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ 5)
  (hline : ∀ x : TypeA4PairGlueLatticeR20.glued,
    lam (pi (Multiplicative.ofAdd x)) = (TypeA4PairOrderFivePointR20.point hζ x).toMul)
  (hp : p % 5 = 2 ∨ p % 5 = 3)
  (hPhi : ∀ x : TypeA4PairGlueLatticeR20.glued,
    F.phiLevi ∅ (pi (Multiplicative.ofAdd x)) = pi (Multiplicative.ofAdd (p • x)))
  (hN : ∀ x : TypeA4PairGlueLatticeR20.glued,
    CarterMovingLeviEquivR15.leviEquiv C
      (And.left (And.right (And.right (And.right (And.right hstruct)))))
      (hroot hstruct) u ∅ ∅ hu (pi (Multiplicative.ofAdd x)) =
    pi (Multiplicative.ofAdd
      ((TypeA4PairPositiveLiftR20.gluedPositiveLift.toEquiv ^
        E8FiveOriginalTorusLowerR55.positiveExponent p) x)))

include hSimple hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2
  hpositive hwhole hfull hpi hline hp hPhi hN hcover hproductTrace hJ hq hchart
  hfix1 hfix2 hprincipal hHC in
/-- The GIVEN positive-field-fixed character uses its derived canonical label
and HC map in ONE Xi/W factory. The original Carter root/torus, actual paired
positive action, full actor, and A4 simple-family dictionaries remain explicit.
No family, label action, Xi, selected constituent, fEta or hEta is an input. -/
theorem exists_original_canonical_prepared_realization
    (hchi : chi ∈ E) (hchiFixed : ∀ g : G, chi (F.phi g) = chi g)
    (aRoot : I) (f : ℕ) (hFrob : ∀ t : k, F.sigma t = t ^ p)
    (hcard : Fintype.card k = p ^ f)
    (weylAction : D.W →* Equiv.Perm TypeA4PairGlueLatticeR20.glued)
    (hfaithful : Function.Injective weylAction)
    (hactual : weylAction u = TypeA4PairPositiveLiftR20.gluedPositiveLift.toEquiv ^
      E8FiveOriginalTorusLowerR55.positiveExponent p)
    (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : C.levi (∅ : Finset I) < ⊤) :
    let pair := E8OriginalCanonicalPrincipalFamilyR57.labelEquiv
      E UH UC UA Jcanon cover product partitions ⟨chi, hchi⟩
    familyIrr pair = chi ∧ pair.1 = pair.2 ∧
    (∀ c : SC, (Jcanon ⟨chi, hchi⟩).val (q c) =
      (partitions.symm pair.1).val (e c).1 * (partitions.symm pair.2).val (e c).2) ∧
    ∃ horder : orderOf F.phi = f, ∃ hweyl : u ^ f = 1,
    ∃ Xi' : Representation ℂ
      (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I))
        (C.representative u)) (Fin 1 → ℂ),
    ∃ hext' : ∀ l : C.levi (∅ : Finset I),
      Xi' (lowerHom F.phi (C.levi (∅ : Finset I)) (C.representative u) l) =
        linearCharacterRepresentation lam l,
    OriginalCanonicalPreparedActorResult
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (u := u) (hu := hu) (lam := lam) (Xi := Xi') (hext := hext')
      (hB := hB) (chi := chi) f horder hweyl := by
  let pair := E8OriginalCanonicalPrincipalFamilyR57.labelEquiv
    E UH UC UA Jcanon cover product partitions ⟨chi, hchi⟩
  have hlabel : familyIrr pair = chi := congrArg Subtype.val
    ((E8OriginalCanonicalPrincipalFamilyR57.labelEquiv
      E UH UC UA Jcanon cover product partitions).symm_apply_apply ⟨chi, hchi⟩)
  obtain ⟨pair', hlabel', htrace, fEta, hfEta⟩ :=
    E8OriginalCanonicalPrincipalFamilyR57.original_given_principal
      E UH UC UA Jcanon cover product partitions q e hcover hproductTrace
      B hprincipal (C.parabolic b (∅ : Finset I)) (MonoidHom.comp (linearCharacterRepresentation lam)
  (LeviSplit.projection (LeviGeometry.full (hg) b (∅ : Finset I) (Finset.empty_subset _)))) hHC chi hchi
  have hepair : pair' = pair :=
    (E8OriginalCanonicalPrincipalFamilyR57.original_family
      E UH UC UA Jcanon cover product partitions).2.1 (hlabel'.trans hlabel.symm)
  subst pair'
  have hdiag : pair.1 = pair.2 :=
    (E8OriginalCanonicalGeneratorR57.original_generator_fixed_iff
      E UH UC UA Jcanon cover product partitions q e hcover hproductTrace
      F.phi beta gamma a1 a2 hstable hJ hq hchart hfix1 hfix2 pair).mp
        (by intro g; rw [hlabel]; exact hchiFixed g)
  have hEta : ∀ g, chi g = familyCharacter (pair.1, pair.1) g := by
    intro g
    rw [← hlabel]
    exact congrArg (fun z => familyIrr z g) (Prod.ext rfl hdiag.symm)
  obtain ⟨_, _, _, _, _, hfour⟩ :=
    E8FiveOriginalPrincipalPeriodR55.original_principal_period_data
      C (hBN) (hroot hstruct) (hproduct hstruct) F aRoot f hFrob hcard
      u hu pi hpi lam hζ hline hp hPhi hN weylAction hfaithful hactual
  have htwoOrder : 2 ∣ orderOf F.phi := dvd_trans (by decide : 2 ∣ 4) hfour
  let labels := CyclicPairSwapActionR20.action
    (PartitionJordanStringsR3.PartitionOf 5) F.phi htwoOrder
  have hequivariant := ambient_family_covariance F.phi htwoOrder (familyIrr)
    (E8OriginalCanonicalGeneratorR57.original_generator_swap
      E UH UC UA Jcanon cover product partitions q e hcover hproductTrace
      F.phi beta gamma a1 a2 hstable hJ hq hchart hfix1 hfix2)
  obtain ⟨horder, hweyl, Xi', hext', hresult⟩ :=
    E8FiveOriginalPrincipalPreparedActorR55.exists_original_principal_prepared_realization
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F u hu lam hB hpositive hwhole hBasis hAbsolute hfull labels
      (CyclicPairSwapActionR20.action_inl _ F.phi htwoOrder)
      (CyclicPairSwapActionR20.action_generator _ F.phi htwoOrder)
      (familyCharacter) hequivariant pi hpi hζ hline hp hPhi hN
      aRoot f hFrob hcard weylAction hfaithful hactual houter hcenter hproper
  refine ⟨hlabel, hdiag, htrace, horder, hweyl, Xi', hext', ?_⟩
  exact specialize_same_family
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (F := F) (u := u) (hu := hu) (lam := lam) (Xi := Xi') (hext := hext')
    (hB := hB) (chi := chi) (familyCharacter)
    f horder hweyl fEta hfEta pair.1 hEta hresult

end Feit.E8OriginalCanonicalPreparedActorR57
