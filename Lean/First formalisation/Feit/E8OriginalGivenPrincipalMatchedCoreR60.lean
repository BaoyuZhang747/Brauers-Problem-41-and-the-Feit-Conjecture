import Feit.E8OriginalCanonicalPreparedActorR57
import Feit.E8OriginalPrincipalSelectedBaseR57
import Feit.E8OriginalPrincipalSelectedCoxeterActionR58
import Feit.CarterOriginalCoefficientRealizationR18
import Feit.CarterTensorInnerExtensionFamilyR23
import Feit.E8FiveSplitDiagonalMatchedR55

/-! Direct original split/equal application for the GIVEN character.
The lower extension is selected once, followed by ONE existing full R18
producer. Its generation proof identifies the SAME selected T inside this
proof; no large ReturnBase/Carrier/tensor result is exported or required.
The fixed-data constructors retain W, its normalization, parameter, Psi,
positive action and actual constituent through the matched realization.

The raw root/Borel/rank-one, restricted coordinate/pairing and positive-lift
squares are precise original structural inputs. Canonical Jordan/cover/HC
and paired-isogeny domains remain explicit. No selected-base, matrix-law,
parameter-anchor, arbitrary character map or matched outcome is an input.
Only the split positive-generator-fixed branch is covered. This is an
unadmitted draft pending independent source/own and actual compiler gates. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalGivenPrincipalMatchedR58

-- Diagnostic wrapper: preserve the command state and print its existing messages
-- before the next top-level command resets that per-command message log.
open Lean Elab Command in
elab "feit_given_message_flush " label:str " in " body:command : command => do
  try
    elabCommand body
  finally
    let messages := (← get).messages.reportedPlusUnreported.toList
    liftM (m := IO) do
      IO.eprintln ("FEIT_GIVEN_MESSAGES_BEGIN " ++ label.getString)
      (← IO.getStderr).flush
      for message in messages do
        IO.eprintln (← message.toString)
        (← IO.getStderr).flush
      IO.eprintln ("FEIT_GIVEN_MESSAGES_END " ++ label.getString)
      (← IO.getStderr).flush



run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 00_BEFORE_COVARIANCE"
    (← IO.getStderr).flush

section Covariance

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

theorem ambient_family_covariance {G Lbl : Type} [Group G] [Fintype G]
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


open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicLiftSourceTransportR14 (action)


theorem equal_full_actor
    {G Lbl : Type*} [Group G] [Fintype G] (phi : MulAut G)
    (hfull : Function.Surjective (action phi))
    (labels : Ambient phi →* Equiv.Perm (Lbl × Lbl))
    (hnormal : ∀ g : G, labels (SemidirectProduct.inl g) = 1)
    (hgenerator : labels (generatorElement phi) = Equiv.prodComm Lbl Lbl)
    (characters : (Lbl × Lbl) → G → ℂ)
    (hequivariant : ∀ (a : Ambient phi) (pair : Lbl × Lbl) (g : G),
      characters pair (a.left * (a.right : MulAut G) g * a.left⁻¹) =
        characters (labels a pair) g)
    (eta : Irr G) (i : Lbl) (hEta : ∀ g, eta g = characters (i,i) g) :
    (conjugationImage (normal phi)).map
      (MulAut.congr (normalEquiv phi).symm).toMonoidHom =
        characterStabilizer eta := by
  rw [← MonoidHom.range_comp]
  change (action phi).range = characterStabilizer eta
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    intro g
    have h := E8FiveOriginalLabelInertiaR51.equal_character_fixed
      phi labels hnormal hgenerator characters hequivariant i x g
    simpa only [hEta, CyclicLiftSourceTransportR14.action_apply] using h
  · intro _
    obtain ⟨x, hx⟩ := hfull a
    exact ⟨x, hx⟩


end Covariance

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 10_AFTER_COVARIANCE"
    (← IO.getStderr).flush


namespace FixedData
open CyclicAutomorphismAmbient
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)


private theorem split_pair_from_actual_models
    {G : Type*} [Group G] [Fintype G]
    (phi : MulAut G) (L : Subgroup G) (n : G)
    (hL : L.map phi.toMonoidHom = L)
    (hn : n ∈ Subgroup.normalizer (L : Set G))
    (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)
    (houter : Subgroup.zpowers phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : L < ⊤)
    (eta : Irr G) (lam : OrdinaryIrreducibleCharacter L)
    {du dl : ℕ}
    (upper : Representation cyclotomicClosure (Ambient phi) (Fin du → cyclotomicClosure))
    (lower : Representation cyclotomicClosure (carrier phi L n) (Fin dl → cyclotomicClosure))
    (hupper : ∀ g, (upper.character (SemidirectProduct.inl g) : ℂ) =
      eta.realization.character g)
    (hlower : ∀ l : L, (lower.character (lowerHom phi L n l) : ℂ) = lam.character l)
    (hcommon : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure lam.field sigma →
      Nonempty (CyclotomicCommonReturn (normal phi) (carrier phi L n) upper lower sigma)) :
    ∃ P : CyclotomicMatchedPairData (normal phi) (carrier phi L n)
      (eta.realization.pullbackOfEquiv (normalEquiv phi).symm)
      (conjugationImage (normal phi)), P.alpha.field = lam.field := by
  let eL := CyclicLiftOppositeMatchedPairR28.normalLeviEquiv
    phi L n hL hn r horder hfix hpow
  let alpha := lam.pullbackOfEquiv eL
  have halpha : alpha.field = lam.field :=
    OrdinaryIrreducibleCharacter.pullback_field lam eL.toMonoidHom eL.surjective
  let geo := CyclicOuterFaithfulGeometryR24.geometry phi houter hcenter
    L n hL hn r horder hfix hpow hproper
  have hu (x : normal phi) : (upper.character x.val : ℂ) =
      (eta.realization.pullbackOfEquiv (normalEquiv phi).symm).character x := by
    have hx : (SemidirectProduct.inl ((normalEquiv phi).symm x) : Ambient phi) = x.val :=
      congrArg Subtype.val ((normalEquiv phi).apply_symm_apply x)
    change (upper.character x.val : ℂ) = eta.realization.character ((normalEquiv phi).symm x)
    rw [← hx]
    exact hupper _
  have hl (x : (normal phi ⊓ carrier phi L n : Subgroup (Ambient phi))) :
      (lower.character ⟨x.val, x.property.2⟩ : ℂ) = alpha.character x := by
    have hx : lowerHom phi L n (eL x) = ⟨x.val, x.property.2⟩ :=
      Subtype.ext (CyclicLiftOppositeMatchedPairR28.normalLeviEquiv_value
        phi L n hL hn r horder hfix hpow x)
    change (lower.character ⟨x.val, x.property.2⟩ : ℂ) = lam.character (eL x)
    rw [← hx]
    exact hlower _
  have hcentral (x : Subgroup.centralizer (normal phi : Set (Ambient phi))) : x.val = 1 :=
    CyclicOuterFaithfulGeometryR24.centralizer_eq_one phi houter hcenter x.val x.property
  let P := cyclotomicMatchedPairOfRepresentations (normal phi) (carrier phi L n)
    (eta.realization.pullbackOfEquiv (normalEquiv phi).symm) alpha geo upper lower hu hl
    (1 : Subgroup.centralizer (normal phi : Set (Ambient phi)) →* cyclotomicClosureˣ)
    (by
      intro x v
      change upper x.val v = (1 : cyclotomicClosure) • v
      rw [hcentral x, map_one]
      simp only [Module.End.one_apply, one_smul])
    (by
      intro x v
      have hx : (⟨x.val, geo.centralizer_le x.property⟩ : carrier phi L n) = 1 :=
        Subtype.ext (hcentral x)
      change lower ⟨x.val, geo.centralizer_le x.property⟩ v = (1 : cyclotomicClosure) • v
      rw [hx, map_one]
      simp only [Module.End.one_apply, one_smul])
    (by
      intro sigma hAlpha
      apply hcommon sigma
      rwa [← halpha])
  exact ⟨P, halpha⟩

private theorem return_tail_nonempty
    {A : Sort*} {B : A → Sort*} {T : Sort*}
    {P Q R : ∀ a, B a → Prop} {S : ∀ a, B a → T → Prop}
    (h : ∃ a b, P a b ∧ Q a b ∧ R a b ∧ ∃ t : T, S a b t) :
    Nonempty T := by
  obtain ⟨a, b, hP, hQ, hR, t, hS⟩ := h
  exact ⟨t⟩


section FixedModel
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


open RationalHeckeCornerR2 RepresentationIdempotentCornerR2

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu
local notation "FM" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local instance originalAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup (R := K) (M := G → Fin d → K)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))

local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ


variable (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J)
      (CarterSourceFieldCharacterR15.representative_normalizes C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) J u hu)
    CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)
  {L : Type*} (m : ℕ) (d₀ : Fin m → ℕ)
  (mat : CoxeterMatrix L) (param : L → ℚ)
  (Psi : CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat
    (fun i => (param i : (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)))) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))]
    Representation.IntertwiningMap (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))) (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))))
  (s : ℚ)
  (eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
    (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
      CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)))
  (eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
    StandardMatrixProductCornerR2.MatrixProduct («K» := ℚ) (fun i => Fin (d₀ i)))
  (j0 : ∀ i : (Fin m) × (Fin m), (fun i => Fin (d₀ i)) i.1 × (fun i => Fin (d₀ i)) i.2) (etaFixed : Irr G)




run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 20_BEFORE_FIXED_MATCHED_HEADER"
    (← IO.getStderr).flush

private theorem matched_from_same_common_witness
    (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : C.levi J < ⊤)
    (hw : Nonempty (CarterCyclotomicCommonReturnR22.Witness C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W (fun i => Fin (d₀ i)) mat param Psi s eH eA j0 etaFixed)) :
    ∃ pair : CyclotomicMatchedPairData (CyclicAutomorphismAmbient.normal F.phi)
      (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))
      (etaFixed.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv F.phi).symm)
      (conjugationImage (CyclicAutomorphismAmbient.normal F.phi)),
      pair.alpha.field = characterField rho.character := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  letI : Algebra K cyclotomicClosure :=
    (IntermediateField.inclusion (FiniteCyclotomicRealisation.field_le_closure (FM))).toAlgebra
  obtain ⟨w⟩ := hw
  let i := w.index
  let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
  let pn := fun i : Fin m × Fin m => Fin (d₀ i.1) × Fin (d₀ i.2)
  let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ
    (fun i => Fin (d₀ i)) (fun i => Fin (d₀ i)) eA eA
  let ei := rationalImage pn (eH.trans ET) (RK) alphaH i (j0 i)
  letI : AddCommGroup (Range (RK) ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
  letI : Module K (Range (RK) ei) :=
    Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule (RK)) _
  let taui := rangeRepresentation (RK) ei
  letI : FiniteDimensional K (Range (RK) ei) :=
    FiniteDimensional.of_injective (rangeEmbedding (RK) ei)
      (rangeEmbedding_injective (RK) ei)
  have hi := w.property
  obtain ⟨hdiag, eEta, t, B, b0, hB0, hBfour, R, hR, hrest, hgen,
    hchi, hfield, hReta, hresteta, hgeneta, htmul, hupper, hlower, hreturns⟩ := hi
  let Reta := CyclicComplexConstituentExtensionR20.extension
    F.phi R taui etaFixed.realization.representation eEta
  let chicl := CyclotomicExtensionCharacterR22.closureCharacter
    (FM).field (FiniteCyclotomicRealisation.field_le_closure (FM)) R
  let upper := RepresentationHomBaseChangeR2.coordinates
    (IntegralReduction.baseChange (k := cyclotomicClosure) R)
  let lower := RepresentationHomBaseChangeR2.coordinates
    (IntegralReduction.baseChange (k := cyclotomicClosure) (FM).representation)
  let lam : OrdinaryIrreducibleCharacter (C.levi J) :=
    { dimension := d, representation := rho, irreducible := hirr }
  refine split_pair_from_actual_models F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn) r horder (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl)
    houter hcenter hproper etaFixed lam upper lower ?_ ?_ ?_
  · intro g
    change (upper.character (SemidirectProduct.inl g) : ℂ) = etaFixed.realization.character g
    rw [hupper, hchi]
    change LinearMap.trace ℂ _ (Reta (SemidirectProduct.inl g)) = _
    rw [hresteta]
    rfl
  · intro l
    change (lower.character (lowerHom F.phi (C.levi J) (C.representative u) l) : ℂ) =
      rho.character l
    rw [hlower]
    change LinearMap.trace ℂ _ (Xi (lowerHom F.phi (C.levi J) (C.representative u) l)) = _
    rw [hext]
    rfl
  · intro sigma hfix
    exact return_tail_nonempty (hreturns sigma hfix)



run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 21_BEFORE_CONSTITUENT_MATCHED_HEADER"
    (← IO.getStderr).flush

private theorem matched_from_constituent_witness
    (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : C.levi J < ⊤)
    (hfirst : Nonempty (CarterConstituentWitnessR21.ConstituentWitness C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W (fun i => Fin (d₀ i)) mat param Psi s eH eA j0 etaFixed)) :
    ∃ pair : CyclotomicMatchedPairData (CyclicAutomorphismAmbient.normal F.phi)
      (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))
      (etaFixed.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv F.phi).symm)
      (conjugationImage (CyclicAutomorphismAmbient.normal F.phi)),
      pair.alpha.field = characterField rho.character := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 22_CONSTITUENT_MATCHED_TACTIC_ENTRY"
      (← IO.getStderr).flush
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  have hcomplex := CarterComplexConstituentWitnessR21.nonempty_witness
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W (fun i => Fin (d₀ i)) mat param Psi s eH eA j0 etaFixed hfirst
  have hclosure := CarterCyclotomicConstituentWitnessR21.nonempty_witness
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W (fun i => Fin (d₀ i)) mat param Psi s eH eA j0 etaFixed hcomplex
  have hcharacter := CarterCyclotomicConstituentCharacterR22.nonempty_witness
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W (fun i => Fin (d₀ i)) mat param Psi s eH eA j0 etaFixed hclosure
  have hcommon := CarterCyclotomicCommonReturnR22.nonempty_witness
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W (fun i => Fin (d₀ i)) mat param Psi s eH eA j0 etaFixed hcharacter
  exact matched_from_same_common_witness
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W m d₀ mat param Psi s eH eA j0 etaFixed
    houter hcenter hproper hcommon
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 23_AFTER_CONSTITUENT_MATCHED_CALL"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 24_AFTER_CONSTITUENT_MATCHED_DECLARATION"
    (← IO.getStderr).flush

end FixedModel

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 30_AFTER_FIXED_MATCHED_BEFORE_RANGE_INDEX"
    (← IO.getStderr).flush


private theorem rational_range_index_eq
    {K A G V Idx : Type*} [Field K] [CharZero K]
    [Semiring A] [Algebra ℚ A] [Group G] [AddCommGroup V] [Module K V]
    [Fintype Idx] [DecidableEq Idx] (n : Idx → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (eA : A ≃ₐ[ℚ] StandardMatrixProductCornerR2.MatrixProduct (K := ℚ) n)
    (rep : Representation K G V)
    (alpha : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap rep rep)
    (j0 : ∀ i, n i) (i j : Idx)
    (t : Representation.Equiv
      (RepresentationIdempotentCornerR2.rangeRepresentation rep
        (RationalHeckeCornerR2.rationalImage n eA rep alpha i (j0 i)))
      (RationalHeckeCornerR2.rationalImage n eA rep alpha j (j0 j)).range.toRepresentation) :
    j = i := by
  by_contra hne
  exact RationalHeckeCornerR2.distinct_rational_ranges_not_equivalent
    n eA rep alpha j0 i j (Ne.symm hne)
    ⟨t.trans (RepresentationRangeCarrierR14.rangeRepresentationEquiv rep
      (RationalHeckeCornerR2.rationalImage n eA rep alpha j (j0 j))).symm⟩


private theorem rational_range_index_eq_trans
    {K A B G V Idx : Type*} [Field K] [CharZero K]
    [Semiring A] [Algebra ℚ A] [Semiring B] [Algebra ℚ B]
    [Group G] [AddCommGroup V] [Module K V]
    [Fintype Idx] [DecidableEq Idx] (n : Idx → Type*)
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (e : A ≃ₐ[ℚ] B)
    (eB : B ≃ₐ[ℚ] StandardMatrixProductCornerR2.MatrixProduct (K := ℚ) n)
    (rep : Representation K G V)
    (alpha : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap rep rep)
    (j0 : ∀ i, n i) (i j : Idx)
    (t : Representation.Equiv
      (RepresentationIdempotentCornerR2.rangeRepresentation rep
        (RationalHeckeCornerR2.rationalImage n (e.trans eB) rep alpha i (j0 i)))
      (RationalHeckeCornerR2.rationalImage n eB rep
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm).trans alpha)
        j (j0 j)).range.toRepresentation) :
    j = i := by
  apply rational_range_index_eq n eB rep
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) e.symm).trans alpha)
    j0 i j
  rw [← RationalTensorDecompositionTransportR20.rationalImage_trans
    n e eB rep alpha i (j0 i)]
  exact t


run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 40_AFTER_RANGE_INDEX"
    (← IO.getStderr).flush

/-- Package the same selected payload while its dependent tail is abstract. -/
private theorem constituent_property_of_inner_tail
    {D E : Prop} {T B Z : Type*}
    {p : B → Z → Prop} {q inner : B → Prop} {tail : T → B → Prop}
    (hD : D) (hE : E) (t : T)
    (h : ∃ b : B, ∃ z : Z, p b z ∧ q b ∧ inner b ∧ tail t b) :
    D ∧ E ∧ ∃ t : T, ∃ b : B, ∃ z : Z, p b z ∧ q b ∧ tail t b := by
  obtain ⟨b, z, hp, hq, _hinner, htail⟩ := h
  exact ⟨hD, hE, t, b, z, hp, hq, htail⟩

section Tensor

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13
open CyclicLiftQuotientR14 (carrier)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

universe uG

variable {G : Type uG} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput (carrier F.phi (C.levi J) (C.representative u)))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "FM" => model F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (rhoK)
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho

variable [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
  (carrier F.phi (C.levi J) (C.representative u))).Normal]

variable (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W : CarterExtremeFamilyReturnR18.FamilyReturn
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)
  {L : Type*}
  (rayIndex : L → CarterOriginalExtremeFamilyR18.EligibleRay
    C hstruct hroot hlevi J rho)
  (mat : CoxeterMatrix L) (param : L → ℚ)
  (Psi : CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)) mat
    (fun i => (param i : (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB)))) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model
    F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB))]
    Representation.IntertwiningMap (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))) (Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp
      (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
        (C.representative u) rho Xi hext hirr hB)
      (LeviSplit.projection ((original_geometry C hstruct hroot hlevi).full b J hJ)))))
  (s : ℚ)

local notation "U" => CarterFiniteModelGeneratorConjugacyR18.generatorUnit
  C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
  r horder hweyl W.extension


open RationalHeckeCornerR2 RepresentationIdempotentCornerR2
open MatrixComponentRangeR14

local instance sameAsModuleAddCommGroup : AddCommGroup (Representation.asModule (RK)) :=
  Submodule.addCommGroup (R := K) (M := G → Fin d → K)
    (Representation.coindV (Subgroup.subtype (C.parabolic b J))
      (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))))


local instance (γ : K ≃+* K) :
    RingHomInvPair γ.toRingHom γ.symm.toRingHom := RingHomInvPair.of_ringEquiv γ
local instance (γ : K ≃+* K) :
    RingHomInvPair γ.symm.toRingHom γ.toRingHom := RingHomInvPair.of_ringEquiv_symm γ

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_RANGE_STAGE 00_BEFORE_SELECTED_RANGE_HEADER"
    (← IO.getStderr).flush

feit_given_message_flush "constituent_from_selected_range" in
/-- Attach the supplied extension family to its same selected diagonal range. -/
private theorem constituent_from_selected_range
    (m : ℕ) (d0 : Fin m → ℕ)
    (eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
        CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)))
    (eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
      StandardMatrixProductCornerR2.MatrixProduct («K» := ℚ) (fun i => Fin (d0 i)))
    (j0 : ∀ i : Fin m × Fin m, Fin (d0 i.1) × Fin (d0 i.2))
    (eta : Irr G)
    (hselected : ∃ i : Fin m × Fin m,
      let ei := rationalImage (fun i : Fin m × Fin m => Fin (d0 i.1) × Fin (d0 i.2))
        (eH.trans (SplitMatrixTensorR2.tensorOfDecompositions ℚ
          (fun i => Fin (d0 i)) (fun i => Fin (d0 i)) eA eA)) (RK)
        (HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi) i (j0 i)
      letI : AddCommGroup (Range (RK) ei) :=
        Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
      letI : Module K (Range (RK) ei) :=
        Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule (RK)) _
      i.1 = i.2 ∧ Nonempty (Representation.Equiv eta.realization.representation
        (IntegralReduction.baseChange (k := ℂ) (rangeRepresentation (RK) ei))))
    (hfamily : CarterInnerConstituentWitnessR23.ExtensionFamily.{uG, _, _, _, _, _, _, _, uG}
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W (fun i => Fin (d0 i)) mat param Psi s eH eA j0) :
    Nonempty (CarterConstituentWitnessR21.ConstituentWitness
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W (fun i => Fin (d0 i)) mat param Psi s eH eA j0 eta) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_RANGE_STAGE 01_SELECTED_RANGE_TACTIC_ENTRY"
      (← IO.getStderr).flush
  let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K mat param (RK) Psi
  let alphaT :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
  let pn := fun i : Fin m × Fin m => Fin (d0 i.1) × Fin (d0 i.2)
  let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ
    (fun i => Fin (d0 i)) (fun i => Fin (d0 i)) eA eA
  obtain ⟨i, hdiag, hEtaRange⟩ := hselected
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 54_AFTER_DIAGONAL_SELECTION"
      (← IO.getStderr).flush
  let ei := rationalImage pn (eH.trans ET) (RK) alphaH i (j0 i)
  letI : AddCommGroup (Range (RK) ei) :=
    Submodule.addCommGroup (R := MonoidAlgebra K G) (M := Representation.asModule (RK)) _
  letI : Module K (Range (RK) ei) :=
    Submodule.module' (R := MonoidAlgebra K G) (S := K) (M := Representation.asModule (RK)) _
  let taui := rangeRepresentation (RK) ei
  letI : Representation.IsIrreducible taui :=
    rational_range_irreducible pn (eH.trans ET) (RK) alphaH i (j0 i)
  obtain ⟨fi, hfi⟩ := rational_range_occurs pn (eH.trans ET) (RK) alphaH i (j0 i)
  obtain ⟨j, t, hj⟩ := hfamily taui fi hfi
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 55_AFTER_SAME_RANGE_FAMILY"
      (← IO.getStderr).flush
  have hji : j = i :=
    rational_range_index_eq_trans pn eH ET (RK) alphaH j0 i j t
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 56_AFTER_RANGE_INDEX"
      (← IO.getStderr).flush
  subst j
  have hi : CarterConstituentWitnessR21.ConstituentProperty
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W (fun i => Fin (d0 i)) mat param Psi s eH eA j0 eta i := by
    exact constituent_property_of_inner_tail hdiag hEtaRange t (hj hdiag)
  have hfirst := (CarterConstituentWitnessR21.nonempty_witness_iff
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W (fun i => Fin (d0 i)) mat param Psi s eH eA j0 eta).mpr ⟨i, hi⟩
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 57_AFTER_CONSTITUENT_WITNESS"
      (← IO.getStderr).flush
  exact hfirst

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_RANGE_STAGE 02_AFTER_SELECTED_RANGE_DECLARATION"
    (← IO.getStderr).flush


run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 45_BEFORE_TENSOR_CONSTITUENT_HEADER"
    (← IO.getStderr).flush

feit_given_message_flush "constituent_from_tensor" in
/-- Select the same tensor constituent once, leaving matched-data assembly opaque. -/
private theorem constituent_from_tensor
    (hproduct : ReducedWordProductSignature C p)
    (htwo : FixedBaseTwoSignature C p)
    (hunramified : FixedBaseUnramifiedSignature C p)
    (hequal : FixedBaseEqualDegreeSignature C p)
    (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
    (hcusp : Cuspidal C J rho)
    (hpositive : Set.MapsTo (CarterRelativeActionR14.relativeEquiv C J u hu)
      (positiveRelativeGamma C (hg) (CarterConstructedLongestFactsR15.allBaseChoices C) J rho)
      (positiveRelativeGamma C (hg) (CarterConstructedLongestFactsR15.allBaseChoices C) J rho))
    (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
    (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
    (hPsi : ∀ i, (Psi (CoxeterHeckePresentationR2.generator K mat
      (fun j => (param j : K)) i)).toLinearMap =
        (W.normalizations.data (rayIndex i)).2.2.2)
    (tensor : RationalA4TensorWitnessR21.Witness K mat param (RK) Psi s (U))
    (hfour : 4 ∣ orderOf F.phi)
    (Q : (Module.End ℂ (standardInducedSpace C (CarterOffGammaRawReverseR15.standardGeometry C (hg)) J hJ rho))ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu rho Xi hext W.extension.z)
    (eta : Irr G)
    (fEta : Representation.IntertwiningMap eta.realization.representation
      (Representation.coind (Subgroup.subtype (C.parabolic b J))
        (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))))
    (hfEta : fEta ≠ 0) (hEta : ∀ g, eta (F.phi g) = eta g)
    : ∃ (m : ℕ) (d0 : Fin m → ℕ)
        (eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
          StandardMatrixProductCornerR2.MatrixProduct («K» := ℚ) (fun i => Fin (d0 i)))
        (j0 : ∀ i : Fin m × Fin m, Fin (d0 i.1) × Fin (d0 i.2)),
        Nonempty (CarterConstituentWitnessR21.ConstituentWitness
          C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
          r horder hweyl W (fun i => Fin (d0 i)) mat param Psi s
          tensor.decomposition eA j0 eta) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 46_TENSOR_CONSTITUENT_TACTIC_ENTRY"
      (← IO.getStderr).flush
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes
      C hstruct.2.2.2.2.1 (hroot hstruct) J u hu)
  have extensionFamilyResult :=
    CarterTensorInnerExtensionFamilyR23.exists_extension_family (hN := hN)
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W rayIndex mat param Psi s hBasis hAbsolute hPsi tensor hfour
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 47_AFTER_R23_APPLICATION"
      (← IO.getStderr).flush
  obtain ⟨m, d0, hd, eA, j0, hfamily⟩ := extensionFamilyResult
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 52_AFTER_EXTENSION_FAMILY"
      (← IO.getStderr).flush
  have hcov : ∀ g : G,
      Q.val * CarterOriginalCorrectedActionR16.induced C (hg) J hJ rho g * Q.inv =
        CarterOriginalCorrectedActionR16.induced C (hg) J hJ rho (F.phi g) := by
    intro g
    have hc := CarterOriginalCorrectedActionR16.corrected_mul
      C (hg) J hJ rho hstruct.2.2.2.2.1 (hroot hstruct) F u hu Xi hext W.extension.z g
    rw [← hQ] at hc
    calc
      _ = (CarterOriginalCorrectedActionR16.induced C (hg) J hJ rho (F.phi g) *
          Q.val) * Q.inv := congrArg (fun A => A * Q.inv) hc
      _ = CarterOriginalCorrectedActionR16.induced C (hg) J hJ rho (F.phi g) := by
        rw [mul_assoc, Q.val_inv, mul_one]
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 53_AFTER_CORRECTED_UNIT"
      (← IO.getStderr).flush
  have hselected := CarterFiniteModelDiagonalConstituentR20.exists_diagonal_constituent
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W.extension (fun i => Fin (d0 i)) mat param Psi s
    tensor.nonzero tensor.decomposition eA tensor.action j0 eta fEta hfEta hEta Q hQ hcov
  have hfirst := constituent_from_selected_range (hN := hN)
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W mat param Psi s
    m d0 tensor.decomposition eA j0 eta hselected hfamily
  exact ⟨m, d0, eA, j0, hfirst⟩
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 47_AFTER_TENSOR_CONSTITUENT_RETURN"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 48_AFTER_TENSOR_CONSTITUENT_DECLARATION"
    (← IO.getStderr).flush


run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 50_BEFORE_TENSOR_MATCHED_HEADER"
    (← IO.getStderr).flush

/-- Consume a supplied tensor on the supplied return; this selects no W/T. -/
theorem matched_from_tensor
    (hproduct : ReducedWordProductSignature C p)
    (htwo : FixedBaseTwoSignature C p)
    (hunramified : FixedBaseUnramifiedSignature C p)
    (hequal : FixedBaseEqualDegreeSignature C p)
    (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
    (hcusp : Cuspidal C J rho)
    (hpositive : Set.MapsTo (CarterRelativeActionR14.relativeEquiv C J u hu)
      (positiveRelativeGamma C (hg) (CarterConstructedLongestFactsR15.allBaseChoices C) J rho)
      (positiveRelativeGamma C (hg) (CarterConstructedLongestFactsR15.allBaseChoices C) J rho))
    (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
    (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
    (hPsi : ∀ i, (Psi (CoxeterHeckePresentationR2.generator K mat
      (fun j => (param j : K)) i)).toLinearMap =
        (W.normalizations.data (rayIndex i)).2.2.2)
    (tensor : RationalA4TensorWitnessR21.Witness K mat param (RK) Psi s (U))
    (hfour : 4 ∣ orderOf F.phi)
    (Q : (Module.End ℂ (standardInducedSpace C (CarterOffGammaRawReverseR15.standardGeometry C (hg)) J hJ rho))ˣ)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu rho Xi hext W.extension.z)
    (eta : Irr G)
    (fEta : Representation.IntertwiningMap eta.realization.representation
      (Representation.coind (Subgroup.subtype (C.parabolic b J))
        (MonoidHom.comp rho (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))))
    (hfEta : fEta ≠ 0) (hEta : ∀ g, eta (F.phi g) = eta g)
    (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : C.levi J < ⊤) :
    ∃ pair : CyclotomicMatchedPairData (CyclicAutomorphismAmbient.normal F.phi)
      (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))
      (eta.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv F.phi).symm)
      (conjugationImage (CyclicAutomorphismAmbient.normal F.phi)),
      pair.alpha.field = characterField rho.character := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 51_TENSOR_MATCHED_TACTIC_ENTRY"
      (← IO.getStderr).flush
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes
      C hstruct.2.2.2.2.1 (hroot hstruct) J u hu)
  obtain ⟨m, d0, eA, j0, hfirst⟩ := constituent_from_tensor
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W rayIndex mat param Psi s
    hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive
    hBasis hAbsolute hPsi tensor hfour Q hQ eta fEta hfEta hEta
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 58_BEFORE_FIXED_MATCHED_CALL"
      (← IO.getStderr).flush
  exact matched_from_constituent_witness
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W m d0 mat param Psi s tensor.decomposition eA j0 eta
    houter hcenter hproper hfirst
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 59_AFTER_FIXED_MATCHED_CALL"
      (← IO.getStderr).flush

end Tensor

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 60_AFTER_TENSOR_MATCHED_DECLARATION"
    (← IO.getStderr).flush

end FixedData

end Feit.E8OriginalGivenPrincipalMatchedR58
