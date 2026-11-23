import Feit.EvenSymplecticNormalizedNormalComparisonR66
import Feit.EvenSymplecticNonidentityNormalizedR66
import Feit.ExceptionalProperLeviCyclicRelationR33
import Feit.G2OriginalSelectedAmbientR31
import Feit.CyclotomicMatchedCharacterTransport

/-! UNCOMPILED ORIGINAL CHOSEN-CHARACTER CALLER DRAFT.
The original caller will invoke original_given_normalized once, then use its
SAME u, bPrime, betaPrime, Rprime, and GIVEN chi throughout. The local premises
below are proof terms to be supplied by that invocation and G4, not additional
published inputs. The public original telescope below binds the one private certificate
to the actual original geometry, preserving its SAME lower character. No native admission before G4 FULL and exact independent gate.
-/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V4_AFTER_IMPORTS"
    (← IO.getStderr).flush
namespace Feit.EvenSymplecticNormalizedMatchedR67
open CyclicAutomorphismAmbient VirtualFiberProduct

-- Reuse G4's one actual lower equivalence; do not reconstruct its proof.
local macro "retainedCyclicLowerEquiv" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.cyclicLowerEquiv))

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.cyclicLowerEquiv
  unless declaration ==
      "_private.Feit.EvenSymplecticNormalizedNormalComparisonR66.0.Feit.EvenSymplecticNormalizedNormalComparisonR66.cyclicLowerEquiv".toName do
    throwError "Unexpected retained Type C cyclicLowerEquiv private identifier"
  unless (← Lean.getEnv).contains declaration do
    throwError "Retained Type C cyclicLowerEquiv declaration is unavailable"

section ChosenCharacter
variable {S : Type} [Group S] [Fintype S]
  (psi : MulAut S) (L : Subgroup S) (hL : L.map psi.toMonoidHom = L)
local notation "NC" => normal psi
local notation "BC" => CyclicLiftQuotientR14.carrier psi L 1
local notation "MC" => Subgroup.subgroupOf NC BC
local notation "cb" => CyclicLiftQuotientR14.generator psi L 1
local notation "eLower" => retainedCyclicLowerEquiv psi L hL

private theorem lower_equiv_value (m : L) :
    (((eLower) m : BC) : Ambient psi) = SemidirectProduct.inl (m : S) := by
  rfl

-- In the original caller: L=M.map(conj(u^-1)), psi=fieldGenerator^(f/r),
-- bPrime and betaPrime are the values returned by the ONE normalization.
private theorem chosen_lower_invariant
    (hgen : Subgroup.zpowers (QuotientGroup.mk' MC cb) = ⊤)
    (bPrime : MulAut L) (hbPrime : ∀ m : L, (bPrime m : S) = psi (m : S))
    (betaPrime : Irr L) (hbetaFixed : Irr.automorphism bPrime betaPrime = betaPrime) :
    ∀ a : BC, ∀ m : MC,
      (pullbackIrr (eLower).symm betaPrime) (conjugationAction MC a m) =
        (pullbackIrr (eLower).symm betaPrime) m := by
  classical
  let theta := pullbackIrr (eLower).symm betaPrime
  let H := (characterStabilizer theta).comap (conjugationAction MC)
  have hn (n : MC) : (n : BC) ∈ H := by
    change ∀ m : MC, theta (conjugationAction MC (n : BC) m) = theta m
    intro m
    change theta (n * m * n⁻¹) = theta m
    exact theta.apply_conj m n
  have hg : cb ∈ H := by
    change ∀ m : MC, theta (conjugationAction MC cb m) = theta m
    intro m
    obtain ⟨l, rfl⟩ := (eLower).surjective m
    have he : conjugationAction MC cb ((eLower) l) = (eLower) (bPrime l) := by
      apply Subtype.ext
      apply Subtype.ext
      change (CyclicLiftGeometryR14.lift psi (1 : S)) *
          SemidirectProduct.inl (l : S) *
          (CyclicLiftGeometryR14.lift psi (1 : S))⁻¹ =
        SemidirectProduct.inl (bPrime l : S)
      have hc := congrArg (fun z : normal psi => (z : Ambient psi))
        (conjugation_generator psi (l : S))
      change SemidirectProduct.inr (generatorAut psi) * SemidirectProduct.inl (l : S) *
        (SemidirectProduct.inr (generatorAut psi))⁻¹ = SemidirectProduct.inl (psi (l : S)) at hc
      rw [hbPrime l]
      exact hc
    rw [he]
    change (pullbackIrr (eLower).symm betaPrime) ((eLower) (bPrime l)) =
      (pullbackIrr (eLower).symm betaPrime) ((eLower) l)
    simpa only [pullbackIrr_apply, MulEquiv.symm_apply_apply] using
      (Irr.automorphism_eq_self_iff bPrime betaPrime).mp hbetaFixed l
  intro a m
  obtain ⟨z, rfl⟩ := CyclicQuotientActionExtension.toAmbient_surjective MC cb hgen a
  have hz : CyclicQuotientActionExtension.toAmbient MC cb z ∈ H := by
    change (z.left : BC) * cb ^ Multiplicative.toAdd z.right ∈ H
    exact H.mul_mem (hn z.left) (H.zpow_mem hg _)
  exact hz m

private theorem sign_composition (rankSign dBDR : ℕ) (value character : ℂ)
    (derivedSigned : character = (-1 : ℂ)^rankSign * value) :
    (-1 : ℂ)^dBDR * value = (-1 : ℂ)^(rankSign + dBDR) * character := by
  have hs : (-1 : ℂ)^rankSign * (-1 : ℂ)^rankSign = 1 := by
    rw [← mul_pow]
    simp
  have hv : value = (-1 : ℂ)^rankSign * character := by
    rw [derivedSigned, ← mul_assoc, hs, one_mul]
  rw [hv, pow_add]
  ring

-- The kernel argument is the actual eulerTrace at normalProductInclusion.
-- This helper merely reindexes that SAME finite sum; it is not a new input.
private theorem chosen_contraction
    (normalKernel : NC × MC → ℂ) (betaPrime : Irr L) (chi : Irr S)
    (value : S → ℂ) (rankSign dBDR : ℕ)
    (derivedSigned : ∀ n, chi n = (-1 : ℂ)^rankSign * value n)
    (derivedComparison : FiniteBimoduleContractionR8.contract
      (fun z : S × L => normalKernel (normalEquiv psi z.1, (eLower) z.2))
      (betaPrime : L → ℂ) = fun n => (-1 : ℂ)^dBDR * value n) :
    FiniteBimoduleContractionR8.contract normalKernel
      (pullbackIrr (eLower).symm betaPrime : MC → ℂ) =
      fun n => (-1 : ℂ)^(rankSign + dBDR) * normalCharacter psi chi n := by
  funext n
  have ht := FiniteBimoduleContractionEquivalenceR8.comp_equiv
    (normalEquiv psi) (eLower) normalKernel
    (pullbackIrr (eLower).symm betaPrime : MC → ℂ) ((normalEquiv psi).symm n)
  have he : FiniteBimoduleContractionR8.contract normalKernel
      (pullbackIrr (eLower).symm betaPrime : MC → ℂ) n =
      FiniteBimoduleContractionR8.contract
        (fun z : S × L => normalKernel (normalEquiv psi z.1, (eLower) z.2))
        (betaPrime : L → ℂ) ((normalEquiv psi).symm n) := by
    simpa only [pullbackIrr_apply, MulEquiv.symm_apply_apply,
      MulEquiv.apply_symm_apply] using ht.symm
  rw [he, derivedComparison, normalCharacter_apply]
  exact sign_composition rankSign dBDR _ _ (derivedSigned _)

private theorem chosen_field
    (betaPrime : Irr L) (chi : Irr S) (derivedField : chi.field ≤ betaPrime.field) :
    (normalCharacter psi chi).field ≤ (pullbackIrr (eLower).symm betaPrime).field := by
  rw [normalCharacter_field, VirtualCentralizer.pullbackIrr_field]
  exact derivedField

end ChosenCharacter

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V4_AFTER_LOWER_HELPERS"
    (← IO.getStderr).flush

-- Internal chosen-character endpoint. Its proof arguments are supplied only
-- from the one original normalization and G4; they are not public source inputs.
private theorem chosen_relation
    {S : Type} [Group S] [Fintype S] (phi : MulAut S) (f : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi f)
    (chi : Irr S) (L : Subgroup S)
    (hL : L.map (phi ^ (orderOf phi /
      Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))).toMonoidHom = L)
    (derivedLeviOrder : (Nat.card L).factorization 2 < (Nat.card S).factorization 2)
    {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k 2)
    (hInt : ClassicalCompactSupportInterfaceR8.IntegerTraceInput C)
    (X : ClassicalCompactSupportInterfaceR8.Geometry k)
    (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime 2)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G) :
    let psi := phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
    let N := normal psi
    let H := CyclicLiftQuotientR14.carrier psi L 1
    let E := retainedCyclicLowerEquiv psi L hL
    ∀ (action : OddDualityFiberGeometryR2.Ambient N H →* CategoryTheory.Aut X.obj)
      (hgen : Subgroup.zpowers
        (QuotientGroup.mk' (N.subgroupOf H) (CyclicLiftQuotientR14.generator psi L 1)) = ⊤)
      (bPrime : MulAut L) (hbPrime : ∀ m : L, (bPrime m : S) = psi (m : S))
      (betaPrime : Irr L),
      Irr.automorphism bPrime betaPrime = betaPrime →
      chi.field ≤ betaPrime.field →
      ∀ (value : S → ℂ) (rankSign dBDR : ℕ),
        (∀ n, chi n = (-1 : ℂ)^rankSign * value n) →
        (FiniteBimoduleContractionR8.contract
          (fun z : S × L => ClassicalCompactSupportInterfaceR8.eulerTrace C X ell action
            (VirtualDiagonalCentralizer.normalProductInclusion N H
              (normalEquiv psi z.1, E z.2)))
          (betaPrime : L → ℂ) = fun n => (-1 : ℂ)^dBDR * value n) →
        ∃ P0 : CyclotomicMatchedPairData N H
          (chi.realization.pullbackOfEquiv (normalEquiv psi).symm) (conjugationImage N),
          P0.alpha = (pullbackIrr E.symm betaPrime).realization.pullbackOfEquiv
            (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N H).symm ∧
          P0.alpha.field = betaPrime.field ∧
          Nonempty (CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi)) := by
  let psi := phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
  let N := normal psi
  let H := CyclicLiftQuotientR14.carrier psi L 1
  let E := retainedCyclicLowerEquiv psi L hL
  change ∀ action hgen bPrime hbPrime betaPrime, _
  intro action hgen bPrime hbPrime betaPrime hbetaFixed hfields value rankSign dBDR hSigned hComparison
  let theta := pullbackIrr E.symm betaPrime
  have hproper : L < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro heq
    have hcard : Nat.card L = Nat.card S := by
      rw [heq]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [hcard] at derivedLeviOrder
    exact (Nat.lt_irrefl _) derivedLeviOrder
  have hinter : H ⊓ N = CyclicLiftGeometryR14.lower psi L :=
    CyclicLiftQuotientR14.intersection psi L 1 hL (Subgroup.one_mem _)
      (orderOf psi) rfl (map_one psi) (by simp)
  have hproperN : N ⊓ H < N := by
    rw [inf_comm, hinter]
    refine lt_of_le_of_ne (CyclicLiftGeometryR14.lower_le_normal psi L) ?_
    intro heq
    apply (ne_of_lt hproper)
    apply top_unique
    intro x _
    have hx : SemidirectProduct.inl x ∈ CyclicLiftGeometryR14.lower psi L := by
      rw [heq]
      exact (normalEquiv psi x).property
    obtain ⟨y, hy, hxy⟩ := hx
    exact (SemidirectProduct.inl_injective hxy) ▸ hy
  have hfix : ∀ g, chi (psi g) = chi g :=
    (Irr.automorphism_eq_self_iff psi chi).mp
      (G2OriginalSelectedAmbientR31.selected_fixed phi chi)
  have hTheta := chosen_lower_invariant psi L hL hgen bPrime hbPrime betaPrime hbetaFixed
  have hField := chosen_field psi L hL betaPrime chi hfields
  have hContract := chosen_contraction psi L hL
    (fun x => ClassicalCompactSupportInterfaceR8.eulerTrace C X ell action
      (VirtualDiagonalCentralizer.normalProductInclusion N H x))
    betaPrime chi value rankSign dBDR hSigned hComparison
  obtain ⟨P, hAlpha, hAlphaField⟩ :=
    ExceptionalProperLeviCyclicRelationR33.exists_matched_from_signed_contraction
      Nat.prime_two C hInt X ell N H (CyclicLiftQuotientR14.ambient_cover psi L 1)
      hproperN (G2OriginalSelectedAmbientR31.centralizer_eq_bot phi f recognition _)
      action (rankSign + dBDR) (normalCharacter psi chi) theta
      (normalCharacter_invariant psi chi hfix) hTheta hField hContract hBrauer
  -- hAlpha and hAlphaField retain the original betaPrime; no second selection.
  let P0 := P.withPrescribedNormal chi.realization (normalEquiv psi).symm (fun n =>
    (P.upper_affords n).trans ((congrFun (normalCharacter psi chi).realization_character n).trans
      ((normalCharacter_apply psi chi n).trans (congrFun chi.realization_character _).symm)))
  refine ⟨P0, hAlpha, ?_, ?_⟩
  · exact hAlphaField.trans (VirtualCentralizer.pullbackIrr_field E.symm betaPrime)
  · exact ⟨{
      ambient := Ambient psi
      normal := N
      lower := H
      normalEquiv := (normalEquiv psi).symm
      actionGroup := conjugationImage N
      pair := P0
      action_image := G2OriginalSelectedAmbientR31.selected_action_image phi f recognition chi
    }⟩

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V4_AFTER_CHOSEN_RELATION"
    (← IO.getStderr).flush

open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 HomogeneousQuotientTranslationsR8
open ClassicalCompactSupportInterfaceR8 CyclicAutomorphismAmbient
open CyclicQuotientActionExtension CategoricalSkewAmbientActionR8
open CategoricalSkewAmbientCommutationR8 CategoricalSkewRadicalActionR8
open SkewEndomorphismNaturalityR8 SkewGroupSchemeFixedR8
open GroupSchemeConjugatedFixedInclusionR12 VirtualFiberProduct

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

local macro "retainedTailAction" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.tailAction))

local macro "retainedImageFamilyNormalizes" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.imageFamily_normalizes))

local macro "retainedTerminalSquare" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.terminal_square))

local macro "retainedPositiveReturn" : term =>
  pure (Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66
    `Feit.EvenSymplecticNormalizedNormalComparisonR66.positive_return))

run_cmd do
  for declaration in #[
      `Feit.EvenSymplecticNormalizedNormalComparisonR66.tailAction,
      `Feit.EvenSymplecticNormalizedNormalComparisonR66.imageFamily_normalizes,
      `Feit.EvenSymplecticNormalizedNormalComparisonR66.terminal_square,
      `Feit.EvenSymplecticNormalizedNormalComparisonR66.positive_return] do
    let retained := Lean.mkPrivateNameCore `Feit.EvenSymplecticNormalizedNormalComparisonR66 declaration
    unless (← Lean.getEnv).contains retained do
      throwError "Missing exact retained Type C geometry helper {retained}"

section OriginalGeometry

variable (k : Type) [Field k] [IsAlgClosed k]
variable {G U J : Grp (Over (Spec (CommRingCat.of k)))}
variable {S : Type} [Group S] [Fintype S]
variable (eta : S →* (base k ⟶ G.X)) (M : Subgroup S) (u : S)
variable (i : U ⟶ G) (j : J ⟶ G) (F : G ⟶ G)
variable (step : U ⟶ J) (hstep : i ≫ F = step ≫ j)
variable (hEtaF : ∀ n : S, eta n ≫ F.hom.hom = eta n)
variable (s : M → Aut U)
variable (hs : ∀ m : M, Normalizes k (i := i) (eta (m : S)) (s m).hom)
variable (hi0 : IsClosedImmersion i.hom.hom.left)
variable (hj0 : IsClosedImmersion j.hom.hom.left)
local notation "ip" => conjugatedInclusion k i ((eta u)⁻¹)
local notation "jp" => conjugatedInclusion k j ((eta u)⁻¹)
local notation "MP" => M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))
local notation "eM" => MulEquiv.subgroupMap (MulAut.conj u⁻¹) M
variable (hi : IsClosedImmersion (conjugatedInclusion k i ((eta u)⁻¹)).hom.hom.left)
variable (hj : IsClosedImmersion (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left)
variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left) (hred : IsReduced G.X.left)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
variable (Q0 : QuotientData k G U i) (T0 : QuotientData k G J j)
variable (Q : QuotientData k G U (conjugatedInclusion k i ((eta u)⁻¹))) (T : QuotientData k G J (conjugatedInclusion k j ((eta u)⁻¹)))
variable (hImage0 : (i ≫ F).hom.hom.left.ker = j.hom.hom.left.ker)
variable (hImage : ((conjugatedInclusion k i ((eta u)⁻¹)) ≫ F).hom.hom.left.ker = (conjugatedInclusion k j ((eta u)⁻¹)).hom.hom.left.ker)
local notation "hF" => EvenSymplecticNormalizedOrdinaryGeometryR66.normalized_step
  k eta u i j F step hstep hEtaF
local notation "bM" => MonoidHom.comp eta (Subgroup.subtype MP)
local notation "cBase" => (fun m : MP => s (MulEquiv.symm eM m))
local notation "hcBase" => EvenSymplecticNormalizedOrdinaryGeometryR66.lower_normalizes
  k eta M u i s hs
local notation "c0" => EvenSymplecticNormalizedOrdinaryGeometryR66.imageAction
  k eta M u i j F s hs hj hImage
local notation "hc0" => EvenSymplecticNormalizedOrdinaryGeometryR66.image_normalizes
  k eta M u i j F hEtaF s hs hj hImage
local notation "Xordinary" => EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryGeometry
  k eta u i j F step hstep hEtaF hi hj hft hqc haff hred hQuotient hOrbit Q T
local notation "Aordinary" => EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction
  k eta M u i j F step hstep hEtaF s hs hi hj hft hqc haff hred hQuotient hOrbit Q T hImage

/- Actual positive images of the SAME normalized radical; zero is definitionally U/ip/Q. -/
variable (rGeom : ℕ) (psiScheme : End G)
variable (hPositiveReturn : (psiScheme ^ (rGeom + 1) : End G) = F)
variable (Htail : Fin rGeom → Grp (Over (Spec (CommRingCat.of k))))
variable (iTail : ∀ t, Htail t ⟶ G)
variable (hTailClosed : ∀ t, IsClosedImmersion (iTail t).hom.hom.left)
variable (hTailImage : ∀ t,
  ((conjugatedInclusion k i ((eta u)⁻¹)) ≫ (psiScheme ^ (t.val + 1) : End G)).hom.hom.left.ker = (iTail t).hom.hom.left.ker)
variable (hUft : LocallyOfFiniteType U.X.hom) (hUqc : QuasiCompact U.X.hom)
variable (hJft : LocallyOfFiniteType J.X.hom) (hJqc : QuasiCompact J.X.hom)
variable (hTailFT : ∀ t, LocallyOfFiniteType (Htail t).X.hom)
variable (hTailQC : ∀ t, QuasiCompact (Htail t).X.hom)
variable (Qtail : ∀ t, QuotientData k G (Htail t) (iTail t))
local notation "VH" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)
local notation "vi" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => VH t ⟶ G) ip iTail t)
local notation "vhi" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    IsClosedImmersion (Over.Hom.left (Mon.Hom.hom (InducedCategory.Hom.hom (vi t))))) hi hTailClosed t)
local notation "vQ" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    QuotientData k G (VH t) (vi t)) Q Qtail t)
local notation "vft" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    LocallyOfFiniteType (Over.hom (Grp.X (VH t)))) hUft hTailFT t)
local notation "vqc" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) =>
    QuasiCompact (Over.hom (Grp.X (VH t)))) hUqc hTailQC t)
variable (ss : ∀ t : Fin rGeom, ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t.castSucc ⟶ ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t.succ)
variable (s0 : ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) (Fin.last rGeom) ⟶ J)
variable (hss : ∀ t : Fin rGeom, ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t.castSucc ≫ psiScheme = ss t ≫ ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t.succ)
variable (hs0 : ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (Fin.last rGeom) ≫ psiScheme = s0 ≫ (conjugatedInclusion k j ((eta u)⁻¹)))

local notation "ct" => retainedTailAction k eta M u i s hs rGeom psiScheme Htail iTail hTailClosed hTailImage
local notation "cH" => (fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => MP → Aut (VH t))
    cBase (fun q m => ct q m) t)

local notation "hcH" => retainedImageFamilyNormalizes k eta M u i s hs rGeom psiScheme
  Htail iTail hTailClosed hTailImage
local notation "VG" => (fun _ : Fin (rGeom + 1) => G)
local notation "VJ" => HomogeneousQuotientSkewWordR8.targetGroup k rGeom VH J
local notation "vj" => HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G VH J vi jp
local notation "VGprod" => (∏ᶜ VG)
local notation "vIncl" => HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) VG VH vi
local notation "vJIncl" => HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) VG VJ vj
local notation "vSkew" => HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (rGeom + 1)) VG VG
  (HomogeneousQuotientSkewWordR8.predecessor rGeom)
  (HomogeneousQuotientSkewWordR8.ambientStep k rGeom G (Iso.refl G) psiScheme)
local notation "vStep" => HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (rGeom + 1)) VH VJ
  (HomogeneousQuotientSkewWordR8.predecessor rGeom)
  (HomogeneousQuotientSkewWordR8.subgroupStep k rGeom VH J s0 ss)

local notation "vh0" => retainedTerminalSquare k eta u i j rGeom psiScheme Htail iTail s0 hs0
local notation "vSquare" => HomogeneousQuotientProductNaturalityR8.inclusion_square k (Fin (rGeom + 1))
  VG VH VG VJ vi vj (HomogeneousQuotientSkewWordR8.predecessor rGeom)
  (HomogeneousQuotientSkewWordR8.ambientStep k rGeom G (Iso.refl G) psiScheme)
  (HomogeneousQuotientSkewWordR8.subgroupStep k rGeom VH J s0 ss)
  (HomogeneousQuotientSkewWordR8.step_square k rGeom G VH J vi jp (Iso.refl G)
    psiScheme s0 ss vh0 hss)
variable (vClosed : IsClosedImmersion (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => G)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t))).hom.hom.left)
variable (vJClosed : IsClosedImmersion (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => G)) (HomogeneousQuotientSkewWordR8.targetGroup k rGeom ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J) (HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (conjugatedInclusion k j ((eta u)⁻¹)))).hom.hom.left)
variable (vAmbientFT : LocallyOfFiniteType ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))).X.hom)
variable (vAmbientQC : QuasiCompact ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))).X.hom)
variable (vAmbientAff : IsAffine ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))).X.left) (vAmbientRed : IsReduced ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))).X.left)
variable (QG : QuotientData k ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))) (∏ᶜ ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t))) (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => G)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t))))
variable (RG : QuotientData k ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G)))) (∏ᶜ (HomogeneousQuotientSkewWordR8.targetGroup k rGeom ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J)) (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => G)) (HomogeneousQuotientSkewWordR8.targetGroup k rGeom ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J) (HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (conjugatedInclusion k j ((eta u)⁻¹)))))
local notation "VP" => intersectionQuotient k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff hQuotient
variable (Sprod : QuotientData k ((∏ᶜ ((fun _ : Fin (rGeom + 1) => G))))
  (∏ᶜ fun t => pullback (((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t) ((HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (conjugatedInclusion k j ((eta u)⁻¹))) t))
  (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (rGeom + 1)) ((fun _ : Fin (rGeom + 1) => G))
    (fun t => pullback (((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t) ((HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (conjugatedInclusion k j ((eta u)⁻¹))) t)) (fun t => pullback.fst (((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t) ((HomogeneousQuotientSkewWordR8.targetInclusion k rGeom G ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) J ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) (conjugatedInclusion k j ((eta u)⁻¹))) t) ≫ ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun t : Fin (rGeom + 1) => ((fun t : Fin (rGeom + 1) =>
  Fin.cases (motive := fun _ : Fin (rGeom + 1) =>
    Grp (Over (Spec (CommRingCat.of k)))) U Htail t)) t ⟶ G) (conjugatedInclusion k i ((eta u)⁻¹)) iTail t)) t)))
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
local notation "vo" => HomogeneousQuotientIntersectionMapR8.orbit k vIncl vJIncl QG RG VP
local notation "vho" => HomogeneousQuotientIntersectionMapR8.orbit_square k vIncl vJIncl QG RG VP
local notation "vcan" => canonicalOrbit k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff hQuotient QG RG
local notation "vhcan" => canonicalOrbit_square k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff hQuotient QG RG
local notation "Yvary" => HomogeneousLangGeometryR8.geometry k vIncl vJIncl vClosed vJClosed
  vAmbientFT vAmbientQC vAmbientAff vAmbientRed hQuotient hOrbit QG RG vSkew vStep vSquare
local notation "va" => MonoidHom.comp (HomogeneousSkewLangTranslationR8.pointTuple k rGeom G psiScheme) eta
local notation "vb" => MonoidHom.comp (HomogeneousSkewLangTranslationR8.pointTuple k rGeom G psiScheme) bM
local notation "vcJ" => HomogeneousSkewLangTranslationR8.targetRestriction k rGeom VH J cH c0
local notation "vs" => HomogeneousLangProductTranslationDataR8.sourceRestriction k (Fin (rGeom + 1)) VH cH
local notation "vt" => HomogeneousLangProductTranslationDataR8.targetRestriction k (Fin (rGeom + 1)) VJ vcJ
local notation "vch" => HomogeneousSkewLangTranslationR8.component_normalizes k rGeom G VH vi psiScheme bM cH hcH
local notation "vcj" => HomogeneousSkewLangTranslationR8.target_normalizes k rGeom G VH J vi jp psiScheme bM cH c0 hcH hc0
local notation "vhs" => HomogeneousLangProductTranslationDataR8.source_normalizes
  k (Fin (rGeom + 1)) VG VH vi vb cH vch
local notation "vht" => HomogeneousLangProductTranslationDataR8.target_normalizes
  k (Fin (rGeom + 1)) VG VJ vj vb vcJ vcj

local notation "vreturn" => retainedPositiveReturn (k := k) F rGeom psiScheme hPositiveReturn
local notation "vha" => (fun n => HomogeneousSkewLangTranslationR8.pointTuple_fixed
  k rGeom G psiScheme (Iso.refl G) F vreturn (eta n) (hEtaF n))
local notation "vhb" => (fun m : MP => HomogeneousSkewLangTranslationR8.pointTuple_fixed
  k rGeom G psiScheme (Iso.refl G) F vreturn (bM m) (hEtaF (m : S)))
local notation "Avary" => HomogeneousLangTranslationActionR8.action k vIncl vJIncl QG RG VP
  vcan vhcan vSkew vStep vSquare va vb vs vt vhs vht vha vhb
local notation "Araw" => HomogeneousSkewLangTranslationR8.productAction k rGeom G VH J vi jp
  (Iso.refl G) psiScheme s0 ss vh0 hss F vreturn QG RG VP eta bM hEtaF
  (fun m : MP => hEtaF (m : S)) cH c0 hcH hc0
local notation "ArawOrdinary" => HomogeneousSkewLangTranslationR8.originalAction k rGeom G VH J vi jp
  vhi hj hft hqc haff hQuotient vQ T psiScheme F step hF eta bM hEtaF
  (fun m : MP => hEtaF (m : S)) cH c0 hcH hc0
local notation "rawReduction" => HomogeneousSkewLangProductR8.reductionIso k rGeom G VH J vi jp
  vhi hj hft hqc haff vft vqc hJft hJqc hQuotient vQ T (Iso.refl G) psiScheme
  s0 ss vh0 hss F step hF vreturn QG RG VP Sprod hProduct

/- Literal original constant construction, with its canonical finite coordinates. -/
variable (phi : MulAut S) (chi : Irr S)
local notation "selected" => phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
variable (hMP : (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))).map (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))).toMonoidHom = (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))))
local notation "NC" => normal selected
local notation "BC" => CyclicLiftQuotientR14.carrier selected MP 1
local notation "MC" => Subgroup.subgroupOf NC BC
local notation "cb" => CyclicLiftQuotientR14.generator selected MP 1
local notation "eLower" => retainedCyclicLowerEquiv selected MP hMP
local notation "finiteAction" => SkewLeviFiberProduct.action NC BC
variable (K : (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) →* Aut G) (sU : (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) → Aut U)
variable (hsU : ∀ m, (conjugatedInclusion k i ((eta u)⁻¹)) ≫ (K m).hom = (sU m).hom ≫ (conjugatedInclusion k i ((eta u)⁻¹)))
variable (horder : orderOf (QuotientGroup.mk' (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) = rGeom + 1)
variable (hgen : Subgroup.zpowers (QuotientGroup.mk' (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) = ⊤)
variable (hpsi : ∀ m, (K m).hom ≫ psiScheme =
  psiScheme ≫ (K (conjugationAction (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1) m)).hom)
local notation "CPG" => CyclicEndomorphismFixedR8.product G (rGeom + 1)
local notation "CPU" => CyclicEndomorphismFixedR8.product U (rGeom + 1)
local notation "ci" => SkewEndomorphismNaturalityR8.productMap ip (rGeom + 1)
local notation "cPhi" => skewEnd G (K (powerElement MC cb)) psiScheme (rGeom + 1)
variable {JC : Grp (Over (Spec (CommRingCat.of k)))} (cj : JC ⟶ (CyclicEndomorphismFixedR8.product G (rGeom + 1)))
variable (chiClosed : IsClosedImmersion (SkewEndomorphismNaturalityR8.productMap (conjugatedInclusion k i ((eta u)⁻¹)) (rGeom + 1)).hom.hom.left)
variable [chjClosed : IsClosedImmersion cj.hom.hom.left]
variable (cft : LocallyOfFiniteType (CyclicEndomorphismFixedR8.product G (rGeom + 1)).X.hom) (cqc : QuasiCompact (CyclicEndomorphismFixedR8.product G (rGeom + 1)).X.hom)
variable (caff : IsAffine (CyclicEndomorphismFixedR8.product G (rGeom + 1)).X.left) (cred : IsReduced (CyclicEndomorphismFixedR8.product G (rGeom + 1)).X.left)
variable (CQ : QuotientData k (CyclicEndomorphismFixedR8.product G (rGeom + 1)) (CyclicEndomorphismFixedR8.product U (rGeom + 1)) (SkewEndomorphismNaturalityR8.productMap (conjugatedInclusion k i ((eta u)⁻¹)) (rGeom + 1))) (CT : QuotientData k (CyclicEndomorphismFixedR8.product G (rGeom + 1)) JC cj)
variable (cstep : (CyclicEndomorphismFixedR8.product U (rGeom + 1)) ⟶ JC) (hcstep : (SkewEndomorphismNaturalityR8.productMap (conjugatedInclusion k i ((eta u)⁻¹)) (rGeom + 1)) ≫ (skewEnd G (K (powerElement (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1))) psiScheme (rGeom + 1)) = cstep ≫ cj)
variable (hcImage : ((SkewEndomorphismNaturalityR8.productMap (conjugatedInclusion k i ((eta u)⁻¹)) (rGeom + 1)) ≫ (skewEnd G (K (powerElement (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1))) psiScheme (rGeom + 1))).hom.hom.left.ker = cj.hom.hom.left.ker)
local notation "CW" => intersectionQuotient k ci cj chiClosed chjClosed cft cqc caff hQuotient
local notation "Co" => canonicalOrbit k ci cj chiClosed chjClosed cft cqc caff hQuotient CQ CT
local notation "Cho" => canonicalOrbit_square k ci cj chiClosed chjClosed cft cqc caff hQuotient CQ CT
local notation "Xconstant" => HomogeneousLangGeometryR8.geometry k ci cj chiClosed chjClosed
  cft cqc caff cred hQuotient hOrbit CQ CT cPhi cstep hcstep
local notation "etaN" => MonoidHom.comp eta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv selected)))
variable (hcPower : (psiScheme ^ (rGeom + 1) : End G) = F ≫ (K (powerElement (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1))).hom)
variable (hcK : ∀ (m : (Subgroup.subgroupOf (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1))) n, (MonoidHom.comp eta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))))))) n ≫ (K m).hom.hom.hom = (MonoidHom.comp eta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))))))) ((SkewLeviFiberProduct.action (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) m n))
variable (hcb : ∀ n, (MonoidHom.comp eta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))))))) n ≫ psiScheme.hom.hom = (MonoidHom.comp eta (MulEquiv.toMonoidHom (MulEquiv.symm (normalEquiv (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))))))) ((SkewLeviFiberProduct.action (normal (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))) (CyclicLiftQuotientR14.carrier (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1)) (CyclicLiftQuotientR14.generator (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (M.map (MulEquiv.toMonoidHom (MulAut.conj u⁻¹))) 1) n))
local notation "cEtaTuple" => HomogeneousSkewOriginalPointCovarianceR8.tuple k rGeom G psiScheme etaN
local notation "ca" => ambientAction G MC cb K rGeom horder hgen
local notation "cu" => radicalRestriction ip MC cb K sU hsU rGeom horder hgen
local notation "hcu" => radical_square ip MC cb K sU hsU rGeom horder hgen
local notation "hcF" => ambient_commutes G MC cb K rGeom horder hgen psiScheme hpsi
local notation "cJAction" => HomogeneousLangImageActionR8.targetRestriction k ci cj cPhi hcImage ca cu hcu hcF
local notation "hcJAction" => HomogeneousLangImageActionR8.target_square k ci cj cPhi hcImage ca cu hcu hcF
local notation "hcov" => HomogeneousSkewOriginalPointCovarianceR8.covariance
  k rGeom G psiScheme etaN finiteAction MC cb K horder hgen hcK hcb
local notation "cEtaFixed" => (fun n : NC => hEtaF (MulEquiv.symm (normalEquiv selected) n))
local notation "htF" => HomogeneousSkewOriginalSemidirectR8.tuple_fixed
  k MC cb K rGeom psiScheme etaN F cEtaFixed hcPower
local notation "Aconstant" => HomogeneousLangFiberProductActionR8.action
  k ci cj CQ CT CW Co Cho cPhi cstep hcstep NC BC cEtaTuple ca cu cJAction hcu hcJAction hcov htF hcF
local notation "normalProductActual" => MonoidHom.comp (VirtualDiagonalCentralizer.normalProductInclusion NC BC)
  (MulEquiv.toMonoidHom (MulEquiv.prodCongr (normalEquiv selected) eLower))

include hi Q T Qtail hUft hUqc hJft hJqc hTailFT hTailQC Sprod hProduct in
/-- The SAME-u varying projection and original ordinary DL input discharge the
universal comparison used by the original normal-product application. -/
private theorem matched_from_original_geometry [CharP k 2]
    (C : PublishedCompactSupport k 2) (hSupport : SupportInput C)
    (hIso : IsomorphismTransportInput C) (ell : CoefficientPrime 2)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (series : Set (Irr M)) (dBDR : ℕ)
    (hDL : ∀ theta ∈ series,
      FiniteBimoduleContractionR8.contract
        (eulerTrace C
          (HomogeneousLangGeometryR8.geometry k i j hi0 hj0 hft hqc haff hred
            hQuotient hOrbit Q0 T0 F step hstep) ell
          (HomogeneousLangTranslationActionR8.action k i j Q0 T0
            (intersectionQuotient k i j hi0 hj0 hft hqc haff hQuotient)
            (canonicalOrbit k i j hi0 hj0 hft hqc haff hQuotient Q0 T0)
            (canonicalOrbit_square k i j hi0 hj0 hft hqc haff hQuotient Q0 T0)
            F step hstep eta (eta.comp M.subtype) s
            (by
              letI := hj0
              exact fun m => GroupSchemeImageNormalizerR8.action k i j F hImage0 (eta.comp M.subtype) s hs m)
            hs (by
              intro m
              letI := hj0
              have ht := GroupSchemeImageNormalizerR8.normalizes k i j F hImage0
                (eta.comp M.subtype) s hs m
              have hfix : (eta.comp M.subtype) m ≫ F.hom.hom =
                  (eta.comp M.subtype) m := hEtaF (M.subtype m)
              rw [hfix] at ht
              exact ht)
            hEtaF (fun m => hEtaF (m : S)))) theta =
          fun n => (R theta.closureValue n : ℂ))
    (hBDR : ∀ thetaPrime : Irr MP,
      thetaPrime ∈ (pullbackIrr (eM).symm) '' series →
      FiniteBimoduleContractionR8.contract
        (fun x => eulerTrace C Xconstant ell Aconstant (normalProductActual x)) thetaPrime =
          fun n => (-1 : ℂ)^dBDR *
            FiniteBimoduleContractionR8.contract (eulerTrace C Yvary ell Avary) thetaPrime n)
    (fieldDegree : ℕ) (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi fieldDegree)
    (hInt : IntegerTraceInput C)
    (hBrauer : ∀ (H : Type) [Group H] [Finite H], BrauerRealisationInput H)
    (rankSign : ℕ) (bPrime : MulAut MP)
    (hbPrime : ∀ m : MP, (bPrime m : S) = selected (m : S))
    (betaPrime : Irr MP) (hbetaMem : betaPrime ∈ (pullbackIrr (eM).symm) '' series)
    (derivedFixed : Irr.automorphism bPrime betaPrime = betaPrime)
    (derivedOrder : (Nat.card MP).factorization 2 < (Nat.card S).factorization 2)
    (derivedField : chi.field ≤ betaPrime.field)
    (derivedSigned : ∀ n, chi n = (-1 : ℂ)^rankSign *
      (R (fun m => betaPrime.closureValue ((eM) m)) ((MulAut.conj u⁻¹).symm n) : ℂ)) :
    ∃ P0 : CyclotomicMatchedPairData NC BC
      (chi.realization.pullbackOfEquiv (normalEquiv selected).symm) (conjugationImage NC),
      P0.alpha = (pullbackIrr (eLower).symm betaPrime).realization.pullbackOfEquiv
        (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv NC BC).symm ∧
      P0.alpha.field = betaPrime.field ∧
      Nonempty (CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi)) := by
  have compared := EvenSymplecticNormalizedNormalComparisonR66.original_normal_product_comparison
    (k := k) (G := G) (U := U) (J := J)
    (S := S) (eta := eta) (M := M) (u := u)
    (i := i) (j := j) (F := F) (step := step)
    (hstep := hstep) (hEtaF := hEtaF) (s := s) (hs := hs)
    (hi0 := hi0) (hj0 := hj0) (hi := hi) (hj := hj)
    (hft := hft) (hqc := hqc) (haff := haff) (hred := hred)
    (hQuotient := hQuotient) (hOrbit := hOrbit) (Q0 := Q0) (T0 := T0)
    (Q := Q) (T := T) (hImage0 := hImage0) (hImage := hImage)
    (rGeom := rGeom) (psiScheme := psiScheme) (hPositiveReturn := hPositiveReturn) (Htail := Htail)
    (iTail := iTail) (hTailClosed := hTailClosed) (hTailImage := hTailImage) (hUft := hUft)
    (hUqc := hUqc) (hJft := hJft) (hJqc := hJqc) (hTailFT := hTailFT)
    (hTailQC := hTailQC) (Qtail := Qtail) (ss := ss) (s0 := s0)
    (hss := hss) (hs0 := hs0) (vClosed := vClosed) (vJClosed := vJClosed)
    (vAmbientFT := vAmbientFT) (vAmbientQC := vAmbientQC) (vAmbientAff := vAmbientAff) (vAmbientRed := vAmbientRed)
    (QG := QG) (RG := RG) (Sprod := Sprod) (hProduct := hProduct)
    (phi := phi) (chi := chi) (hMP := hMP) (K := K)
    (sU := sU) (hsU := hsU) (horder := horder) (hgen := hgen)
    (hpsi := hpsi) (JC := JC) (cj := cj) (chiClosed := chiClosed)
    (chjClosed := chjClosed) (cft := cft) (cqc := cqc) (caff := caff)
    (cred := cred) (CQ := CQ) (CT := CT) (cstep := cstep)
    (hcstep := hcstep) (hcImage := hcImage) (hcPower := hcPower) (hcK := hcK)
    (hcb := hcb) (C := C) (hSupport := hSupport) (hIso := hIso)
    (ell := ell) (R := R) (series := series) (dBDR := dBDR)
    (hDL := hDL) (hBDR := hBDR) (thetaPrime := betaPrime) hbetaMem
  exact chosen_relation phi fieldDegree recognition chi MP hMP derivedOrder
    C hInt Xconstant ell hBrauer Aconstant hgen bPrime hbPrime betaPrime derivedFixed
    derivedField
    (fun n => (R (fun m => betaPrime.closureValue ((eM) m)) ((MulAut.conj u⁻¹).symm n) : ℂ))
    rankSign dBDR derivedSigned compared

end OriginalGeometry

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V4_AFTER_ORIGINAL_GEOMETRY"
    (← IO.getStderr).flush

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj BigOperators
open EvenSymplecticNonidentityGeneratorR66
open E6O7AlgebraicSeriesPairR45 EvenDOriginalPairLiftR50
open EvenDOriginalCharacterRootR50 SelectorStabilizerGeometryR2
open CorrectedAutomorphismNormR6 SemidirectFrobeniusRootR7
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemePointEndPowerR11 GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open GroupSchemeLangConjugateR12 GroupSchemeNormTransportR12
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open GroupSchemeConjugatedFixedInclusionR12 VirtualFiberProduct

private structure NormalizedCharacterWitness
    {S : Type} [Group S] [Finite S] (phi : MulAut S) (chi : Irr S) (M : Subgroup S)
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure] (S → cyclotomicClosure))
    (series : Set (Irr M)) (rankSign : ℕ) where
  u : S
  b : MulAut M
  beta : Irr M
  originalMembership : beta ∈ series
  strictOrder : (Nat.card (M.map (MulAut.conj u⁻¹).toMonoidHom)).factorization 2 <
    (Nat.card S).factorization 2
  stable : (M.map (MulAut.conj u⁻¹).toMonoidHom).map
    (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))).toMonoidHom =
      M.map (MulAut.conj u⁻¹).toMonoidHom
  lowerSelected : ∀ m : M.map (MulAut.conj u⁻¹).toMonoidHom,
    (MulAut.congr ((MulAut.conj u⁻¹).subgroupMap M) b m : S) =
      (phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) (m : S)
  betaField : chi.field ≤ (pullbackIrr ((MulAut.conj u⁻¹).subgroupMap M).symm beta).field
  betaFixed : Irr.automorphism (MulAut.congr ((MulAut.conj u⁻¹).subgroupMap M) b)
      (pullbackIrr ((MulAut.conj u⁻¹).subgroupMap M).symm beta) =
    pullbackIrr ((MulAut.conj u⁻¹).subgroupMap M).symm beta
  signed : ∀ g, chi g = (-1 : ℂ)^rankSign *
    (R (fun m => (pullbackIrr ((MulAut.conj u⁻¹).subgroupMap M).symm beta).closureValue
      (((MulAut.conj u⁻¹).subgroupMap M) m)) ((MulAut.conj u⁻¹).symm g) : ℂ)

private def original_character_witness
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (n f : ℕ) (hn : 3≤n) (hf : 0<f) (hcard : Nat.card K=2^f)
    (hFieldOrder : orderOf (fieldGenerator K n)=f)
    (hAut : ∀ a : MulAut (symplecticGroup K n),
      ∃ v : symplecticGroup K n, ∃ z : Subgroup.zpowers (fieldGenerator K n),
        a=MulAut.conj v*z.val)
    (hOuter : ∀ z : Subgroup.zpowers (fieldGenerator K n),
      z.val∈(MulAut.conj : symplecticGroup K n →* MulAut (symplecticGroup K n)).range → z=1)
    {G : Type*} [Group G]
    {X T D Q Qstar : Type} [Group T] [Group D] [Group Q] [Group Qstar]
    [MulAction (MulAut (symplecticGroup K n)) X]
    (x : X) (M : Subgroup (symplecticGroup K n))
    (lower : MulAction.stabilizer (MulAut (symplecticGroup K n)) x →* MulAut M)
    (dualLevi : X → Subgroup T) (i : D →* T) (s : T) (hs : s≠1)
    (hcentral : dualLevi x=Subgroup.centralizer ({s} : Set T))
    (globalSeries : T → Set (Irr (symplecticGroup K n)))
    (rationalSeries : T → Set (Irr M))
    (phiStar : MulAut T) (chi : Irr (symplecticGroup K n))
    (hchi : chi∈globalSeries s)
    (hfieldCovariance : ∀ k t psi, psi∈globalSeries t ↔
      Irr.automorphism (fieldGenerator K n ^ k) psi∈globalSeries ((phiStar^k) t))
    (hpartition : ∀ t u, (∃ psi, psi∈globalSeries t ∧ psi∈globalSeries u) →
      ∃ d : D, t=i d*u*(i d)⁻¹)
    (hdual : ∀ k, dualLevi ((fieldGenerator K n ^ k) • x)=
      (dualLevi x).map (phiStar^k).toMonoidHom)
    (hclasses : ∀ a b : X,
      (∃ d : D, dualLevi a=(dualLevi b).map (MulAut.conj (i d)).toMonoidHom) →
        ∃ v : symplecticGroup K n, a=MulAut.conj v • b)
    (dualAction : MulAction.stabilizer (MulAut (symplecticGroup K n)) x → MulAut T)
    (hdualNormalizer : ∀ a : MulAction.stabilizer (MulAut (symplecticGroup K n)) x,
      dualLevi (a.val • x)=(dualLevi x).map (dualAction a).toMonoidHom)
    (hglobalCovariance : ∀ a t psi, psi∈globalSeries t ↔
      Irr.automorphism a.val psi∈globalSeries (dualAction a t))
    (hcovariance : ∀ a t psi, psi∈rationalSeries t ↔
      Irr.automorphism (lower a) psi∈rationalSeries (dualAction a t))
    (Fstar : T →* T)
    (hrational : ∀ z, Fstar z=z → ∀ t,
      rationalSeries (z*t*z⁻¹)=rationalSeries t)
    (q : primalNormalizer (S := symplecticGroup K n) x →* Q)
    (hq : Function.Surjective q)
    (qstar : ((Subgroup.normalizer (dualLevi x : Set T)).comap i) →* Qstar)
    (duality : Q ≃* Qstar)
    (hrepresentative : ∀ v : primalNormalizer (S := symplecticGroup K n) x,
      ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      duality (q v)=qstar d → ∃ l : dualLevi x, Fstar (l : T)=(l : T) ∧
        ∀ t∈dualLevi x, dualAction ⟨MulAut.conj (v : symplecticGroup K n),v.property⟩ t=
          ((l : T)*i (d : D))*t*(((l : T)*i (d : D))⁻¹))
    (hqker : q.ker=M.comap (primalNormalizer (S := symplecticGroup K n) x).subtype)
    (hqstar : Function.Surjective qstar)
    (hqstarKer : qstar.ker=(dualLevi x).comap
      (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype))
    (hLeviInner : ∀ m : M,
      MulAut.conj (m : symplecticGroup K n)∈
        MulAction.stabilizer (MulAut (symplecticGroup K n)) x)
    (hLowerInner : ∀ m : M,
      lower ⟨MulAut.conj (m : symplecticGroup K n),hLeviInner m⟩=MulAut.conj m)
    (hnonempty : ∃ psi, psi∈rationalSeries s)
    (hLowerPartition : ∀ d : ((Subgroup.normalizer (dualLevi x : Set T)).comap i),
      (∃ psi, psi∈rationalSeries (i (d : D)*s*(i (d : D))⁻¹) ∧
        psi∈rationalSeries s) →
        ∃ l : (dualLevi x).comap
          (i.comp ((Subgroup.normalizer (dualLevi x : Set T)).comap i).subtype),
          i (d : D)*s*(i (d : D))⁻¹=i (l.val : D)*s*(i (l.val : D))⁻¹)
    (frob : MulAut G) (e : symplecticGroup K n →* G)
    (he : Function.Injective e)
    (hfixed : ∀ g : G, (frob^f) g=g ↔ ∃ v : symplecticGroup K n, e v=g)
    (hphi : ∀ v : symplecticGroup K n, e (fieldGenerator K n v)=frob (e v))
    (primalLevi : X → Subgroup G)
    (hLevi : ∀ v : symplecticGroup K n, e v∈primalLevi x ↔ v∈M)
    (hLeviAction : ∀ k (y : symplecticGroup K n),
      primalLevi ((MulAut.conj y*fieldGenerator K n ^ k) • x)=
        (primalLevi x).map (MulAut.conj (e y)*frob^k).toMonoidHom)
    (hFstable : (primalLevi x).map (frob^f).toMonoidHom=primalLevi x)
    (hLangLevi : Function.Surjective
      (fun v : primalLevi x => v⁻¹*leviRestriction (primalLevi x) (frob^f) hFstable v))
    (hLangRoot : ∀ k, 0<k → Function.Surjective (fun v : G => v⁻¹*(frob^k) v))
    (R : (M → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (symplecticGroup K n → cyclotomicClosure)) (rankSign : ℕ)
    (hSigned : ∀ eta : Irr (symplecticGroup K n), eta∈globalSeries s →
      ∃! beta : Irr M, beta∈rationalSeries s ∧
        ∀ g, eta g=((-1 : cyclotomicClosure)^rankSign * R beta.closureValue g : ℂ))
    (hGalois : ∀ beta : Irr M, beta∈rationalSeries s →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (g : symplecticGroup K n),
        R (fun m => tau (beta.closureValue m)) g=tau (R beta.closureValue g))
    (hDLCovariance : ∀ z : MulAction.stabilizer (MulAut (symplecticGroup K n)) x,
      (∀ eta, eta∈rationalSeries s ↔ Irr.automorphism (lower z) eta∈rationalSeries s) →
      ∀ beta : Irr M, beta∈rationalSeries s → ∀ g : symplecticGroup K n,
        R (Irr.automorphism (lower z) beta).closureValue g=
          R beta.closureValue (z.val.symm g))
    (hRestriction : ∀ (z : MulAction.stabilizer (MulAut (symplecticGroup K n)) x) (m : M),
      (lower z m : symplecticGroup K n)=z.val m)
    (n0 t : ℕ) (blockSize : Fin (t+1) → ℕ)
    (hblockPositive : ∀ j, 0 < blockSize j)
    (hrank : n = n0 + ∑ j, blockSize j)
    (hOrderAmbient : (Nat.card (symplecticGroup K n)).factorization 2 = f * n^2)
    (hOrderLevi : (Nat.card M).factorization 2 =
      f * (n0^2 + ∑ j, Nat.choose (blockSize j) 2))
    (k Kmodel : Type) [Field k] [IsAlgClosed k] [Field Kmodel] [Fintype Kmodel]
    [Algebra Kmodel k]
    (GA H : Grp (Over (Spec (CommRingCat.of k))))
    (iota : H ⟶ GA) [Mono iota.hom.hom]
    (Phi : End GA) (pointEquiv : G ≃* (base k ⟶ GA.X))
    (hPointFrob : ∀ g : G, pointEquiv (frob g) = pointEnd k Phi (pointEquiv g))
    (FH : End H) (hFHsquare : FH ≫ iota = iota ≫ Phi^f)
    (hDomainPhi : FiniteModelSteinbergR11.Domain Kmodel k GA Phi)
    (hDomainFH : FiniteModelSteinbergR11.Domain Kmodel k H FH)
    (eFixed : symplecticGroup K n ≃* fixedPoints k (Phi^f))
    (heFixed : ∀ v, (eFixed v).val = pointEquiv (e v))
    (eLevi : M ≃* fixedPoints k FH)
    (heLevi : ∀ m : M, pointMap k iota (eLevi m).val = pointEquiv (e (m : symplecticGroup K n)))
    (hSchemeRestriction : ∀ (j : ℕ) (z : symplecticGroup K n), 0<j →
      (MulAut.conj z * fieldGenerator K n^j) • x = x →
      ∃ tau : End H,
        tau ≫ iota = iota ≫ (innerEnd k GA (pointEquiv (e z)) * Phi^j)) :
    NormalizedCharacterWitness (fieldGenerator K n) chi M R (rationalSeries s) rankSign :=
  Classical.choice (by
    have normalized := EvenSymplecticNonidentityNormalizedR66.original_given_normalized
      (K := K) (n := n) (f := f) (hn := hn)
      (hf := hf) (hcard := hcard) (hFieldOrder := hFieldOrder) (hAut := hAut)
      (hOuter := hOuter) (G := G) (X := X) (T := T)
      (D := D) (Q := Q) (Qstar := Qstar) (x := x)
      (M := M) (lower := lower) (dualLevi := dualLevi) (i := i)
      (s := s) (hs := hs) (hcentral := hcentral) (globalSeries := globalSeries)
      (rationalSeries := rationalSeries) (phiStar := phiStar) (chi := chi) (hchi := hchi)
      (hfieldCovariance := hfieldCovariance) (hpartition := hpartition) (hdual := hdual) (hclasses := hclasses)
      (dualAction := dualAction) (hdualNormalizer := hdualNormalizer) (hglobalCovariance := hglobalCovariance) (hcovariance := hcovariance)
      (Fstar := Fstar) (hrational := hrational) (q := q) (hq := hq)
      (qstar := qstar) (duality := duality) (hrepresentative := hrepresentative) (hqker := hqker)
      (hqstar := hqstar) (hqstarKer := hqstarKer) (hLeviInner := hLeviInner) (hLowerInner := hLowerInner)
      (hnonempty := hnonempty) (hLowerPartition := hLowerPartition) (frob := frob) (e := e)
      (he := he) (hfixed := hfixed) (hphi := hphi) (primalLevi := primalLevi)
      (hLevi := hLevi) (hLeviAction := hLeviAction) (hFstable := hFstable) (hLangLevi := hLangLevi)
      (hLangRoot := hLangRoot) (R := R) (rankSign := rankSign) (hSigned := hSigned)
      (hGalois := hGalois) (hDLCovariance := hDLCovariance) (hRestriction := hRestriction) (n0 := n0)
      (t := t) (blockSize := blockSize) (hblockPositive := hblockPositive) (hrank := hrank)
      (hOrderAmbient := hOrderAmbient) (hOrderLevi := hOrderLevi) (k := k) (Kmodel := Kmodel)
      (GA := GA) (H := H) (iota := iota) (Phi := Phi)
      (pointEquiv := pointEquiv) (hPointFrob := hPointFrob) (FH := FH) (hFHsquare := hFHsquare)
      (hDomainPhi := hDomainPhi) (hDomainFH := hDomainFH) (eFixed := eFixed) (heFixed := heFixed)
      (eLevi := eLevi) (heLevi := heLevi) (hSchemeRestriction := hSchemeRestriction)
    obtain ⟨hvaluation, hproper, hd, hdr, y, hy, l, u, hpair, hnorm, hpower,
      hu, hconj, horder, hchiFixed, b, hb, houter, hfull, beta, hbeta, hsign,
      huniq, hfield, hbetaFixed, hScheme⟩ := normalized
    obtain ⟨tau, hFh, hSigmaDomain, hTauDomain, hSigmaReturn, hTauReturn,
      hLang, hReturn, hTauInclusion, hConjugatedInclusion, hFixedG, hFixedM,
      hjS, hrange, hjb, hStable, hNormalized⟩ := hScheme
    obtain ⟨heM, hbPrime, hEMb, hBetaPoint, hBetaFieldEq, hFieldPrime, hFixedPrime,
      hChiConj, hMemPrime, hSeriesIff, hRPrime, hSignedPrime, hUniquePrime⟩ := hNormalized
    refine ⟨{
      u := u
      b := b
      beta := beta
      originalMembership := hbeta
      strictOrder := ?_
      stable := ?_
      lowerSelected := hbPrime
      betaField := hFieldPrime
      betaFixed := hFixedPrime
      signed := ?_ }⟩
    · have hcard : Nat.card (M.map (MulAut.conj u⁻¹).toMonoidHom) = Nat.card M :=
        (Nat.card_congr ((MulAut.conj u⁻¹).subgroupMap M).toEquiv).symm
      rw [hcard]
      exact hvaluation
    · simpa only [hrange] using hStable
    · intro g
      have hv := hSignedPrime g
      change chi g = ((-1 : cyclotomicClosure)^rankSign : ℂ) *
        (R (fun m => (pullbackIrr ((MulAut.conj u⁻¹).subgroupMap M).symm beta).closureValue
          (((MulAut.conj u⁻¹).subgroupMap M) m)) ((MulAut.conj u⁻¹).symm g) : ℂ) at hv
      simpa using hv)


private theorem original_point_fixed
    {k : Type} [Field k] {GA : Grp (Over (Spec (CommRingCat.of k)))}
    {G : Type*} [Group G] {S : Type} [Group S]
    (Phi : End GA) (f : ℕ) (pointEquiv : G ≃* (base k ⟶ GA.X))
    (e : S →* G) (eFixed : S ≃* fixedPoints k (Phi^f))
    (heFixed : ∀ v, (eFixed v).val = pointEquiv (e v)) :
    ∀ v : S, (pointEquiv.toMonoidHom.comp e) v ≫ (Phi^f).hom.hom =
      (pointEquiv.toMonoidHom.comp e) v := by
  intro v
  change pointEnd k (Phi^f) (pointEquiv (e v)) = pointEquiv (e v)
  rw [← heFixed v]
  exact (eFixed v).property

attribute [local irreducible] original_character_witness

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_TYPEC_CHOSEN_V4_AFTER_NORMALIZATION_CERTIFICATE"
    (← IO.getStderr).flush

namespace CachedPrefix

def matchedFromOriginalGeometry := @Feit.EvenSymplecticNormalizedMatchedR67.matched_from_original_geometry

def originalCharacterWitness := @Feit.EvenSymplecticNormalizedMatchedR67.original_character_witness

def originalPointFixed := @Feit.EvenSymplecticNormalizedMatchedR67.original_point_fixed

end CachedPrefix

end Feit.EvenSymplecticNormalizedMatchedR67
