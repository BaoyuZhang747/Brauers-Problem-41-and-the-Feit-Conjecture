import Feit.ReeOriginalFullGeneratorPresentationR63
import Feit.GroupSchemeLeviExactNormNormalizationR36
import Feit.EvenDOriginalDLVarietyR57
import Feit.GroupSchemeConjugatedFixedInclusionR12

/-! One original Ree normalization choice, made before the selected image data.
The old carrier, radical and parabolic fields are retained literally; only psi
is selected after the SAME correction b. The original Levi is used before
conjugation, so its inclusion witness is one. No independent normalization,
selected stability, or matched conclusion is assumed. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ReeOriginalNormSelectedConstructionR63
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 GroupSchemeNormTransportR12
open FiniteModelFixedActionR12 FiniteModelFixedInclusionR12
open GroupSchemeConjugatedFixedInclusionR12 CyclicAutomorphismAmbient
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57

attribute [local instance] EvenDOriginalDLVarietyR57.overFiniteLimits
attribute [local instance] EvenDOriginalDLVarietyR57.groupFiniteLimits

variable {K k : Type} [Field K] [Fintype K] [Field k] [Algebra K k]

/-- Reuse the primitive original geometry after choosing its actual endomorphism. -/
def selectedData (D0 : Data k) (psi : End D0.G) : Data k :=
  { D0 with psi := psi }

/-- The original parabolic fields do not depend on D0.psi. -/
def selectedParabolic (D0 : Data k) (F : End D0.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (E0 : ParabolicData (F := K) D0 F hQuotient) (psi : End D0.G) :
    ParabolicData (F := K) (selectedData D0 psi) F hQuotient where
  P := E0.P
  M := E0.M
  iP := E0.iP
  iU := E0.iU
  iM := E0.iM
  factor := E0.factor
  sigmaM := E0.sigmaM
  reductive := E0.reductive
  parabolicVariety := E0.parabolicVariety
  leviVariety := E0.leviVariety
  closedP := E0.closedP
  closedM := E0.closedM
  complete := E0.complete
  radical := E0.radical
  leviProduct := E0.leviProduct
  leviProduct_apply := E0.leviProduct_apply
  positiveFrobenius := E0.positiveFrobenius
  stableLevi := E0.stableLevi
  finiteUpper := E0.finiteUpper
  finiteLower := E0.finiteLower

/-- The actual original Levi inclusion, without a new choice. -/
def originalInclusion (D0 : Data k) (F : End D0.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (E0 : ParabolicData (F := K) D0 F hQuotient) : E0.M ⟶ D0.G :=
  E0.iM ≫ E0.iP

theorem originalInclusion_mono (D0 : Data k) (F : End D0.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (E0 : ParabolicData (F := K) D0 F hQuotient) :
    Mono (originalInclusion D0 F hQuotient E0).hom.hom := by
  letI : IsClosedImmersion E0.iM.hom.hom.left := E0.closedM
  letI : IsClosedImmersion E0.iP.hom.hom.left := E0.closedP
  letI : Mono E0.iM.hom.hom := Over.mono_of_mono_left _
  letI : Mono E0.iP.hom.hom := Over.mono_of_mono_left _
  change Mono (E0.iM.hom.hom ≫ E0.iP.hom.hom)
  infer_instance

theorem originalInclusion_fixed (D0 : Data k) (F : End D0.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (E0 : ParabolicData (F := K) D0 F hQuotient) :
    E0.sigmaM ≫ originalInclusion D0 F hQuotient E0 =
      originalInclusion D0 F hQuotient E0 ≫ F := by
  simpa only [originalInclusion, Category.assoc] using E0.stableLevi

/-- A value-backed pair carrying exactly the SAME R36 normalization facts.
This type is an output of chosenNormalization, never an endpoint premise. -/
def Normalization (D0 : Data k) (F : End D0.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (E0 : ParabolicData (F := K) D0 F hQuotient)
    (sigma0 : End D0.G) (tau0 : End E0.M) (m : ℕ)
    (y0 : fixedPoints k F) : Type :=
  { w : (base k ⟶ E0.M.X) × (base k ⟶ D0.G.X) //
    pointEnd k E0.sigmaM w.1 = w.1 ∧
    (innerEnd k E0.M w.1 * tau0) ^ m = E0.sigmaM ∧
    (innerEnd k D0.G
      (pointMap k (originalInclusion D0 F hQuotient E0) w.1 * y0.val) * sigma0) ^ m = F ∧
    w.2⁻¹ * pointEnd k sigma0 w.2 =
      pointMap k (originalInclusion D0 F hQuotient E0) w.1 * y0.val ∧
    pointEnd k F w.2 = w.2 ∧
    (innerHom k D0.G w.2).symm.conj sigma0 =
      innerEnd k D0.G
        (pointMap k (originalInclusion D0 F hQuotient E0) w.1 * y0.val) * sigma0 }

variable [IsAlgClosed k]
variable (D0 : Data k) (F : End D0.G)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (E0 : ParabolicData (F := K) D0 F hQuotient)
  (sigma0 : End D0.G) (tau0 : End E0.M) (m : ℕ)
  (hRoot : sigma0 ^ m = F)
  (hDomainH : FiniteModelSteinbergR11.Domain K k E0.M E0.sigmaM)
  (hDomain0 : FiniteModelSteinbergR11.Domain K k D0.G sigma0)
  (hLangStatement : FiniteModelSteinbergGeneralR11.LangStatement)
  (y0 : fixedPoints k F)
  (hTau : tau0 ≫ originalInclusion D0 F hQuotient E0 =
    originalInclusion D0 F hQuotient E0 ≫ (innerEnd k D0.G y0.val * sigma0))
  (Pnorm : Subgroup (Ambient
    (fixedAut k D0.G K sigma0 F (commute_of_power k D0.G sigma0 F m hRoot) hDomain0)))
  (hWordNorm : (⟨y0, generatorAut
    (fixedAut k D0.G K sigma0 F (commute_of_power k D0.G sigma0 F m hRoot) hDomain0)⟩ :
    Ambient (fixedAut k D0.G K sigma0 F
      (commute_of_power k D0.G sigma0 F m hRoot) hDomain0)) ∈ Pnorm)
  (hInnerNorm : ∀ z : fixedPoints k F,
    (SemidirectProduct.inl z : Ambient
      (fixedAut k D0.G K sigma0 F (commute_of_power k D0.G sigma0 F m hRoot) hDomain0)) ∈
        Pnorm →
      z ∈ (fixedMap k (originalInclusion D0 F hQuotient E0) E0.sigmaM F
        (originalInclusion_fixed D0 F hQuotient E0)).range)

/-- Choose once from the retained exact-norm construction. -/
def chosenNormalization : Normalization D0 F hQuotient E0 sigma0 tau0 m y0 :=
  Classical.choice (by
    letI := originalInclusion_mono D0 F hQuotient E0
    obtain ⟨y, b, h, hNorm, hbNorm, hb, hpH, hpG, hNormOne, hh, hf, hc⟩ :=
      GroupSchemeLeviExactNormNormalizationR36.exists_original_normalization
        K k E0.M D0.G hLangStatement (originalInclusion D0 F hQuotient E0)
        tau0 E0.sigmaM sigma0 F hDomainH hDomain0 m hRoot y0 hTau
        (originalInclusion_fixed D0 F hQuotient E0) Pnorm hWordNorm hInnerNorm
    exact ⟨⟨(b, h), hb, hpH, hpG, hh, hf, hc⟩⟩)

/-- The selected original geometry and its actual finite-action stability.
The later endpoint rewrites this actor by the proved scheme selected-power
identity; this theorem does not assume that identity or a matched outcome. -/
theorem selected_geometry (d : ℕ) (hd : 0 < d) (hdm : d ∣ m) :
    let W := chosenNormalization D0 F hQuotient E0 sigma0 tau0 m hRoot
      hDomainH hDomain0 hLangStatement y0 hTau Pnorm hWordNorm hInnerNorm
    let b := W.val.1
    let sigmaPrime := innerEnd k D0.G
      (pointMap k (originalInclusion D0 F hQuotient E0) b * y0.val) * sigma0
    let psiL := (innerEnd k E0.M b * tau0) ^ (m / d)
    let D := selectedData D0 (sigmaPrime ^ (m / d))
    let E := selectedParabolic D0 F hQuotient E0 (sigmaPrime ^ (m / d))
    let i := originalInclusion D0 F hQuotient E0
    let hF := originalInclusion_fixed D0 F hQuotient E0
    ∃ (hPower : D.psi ^ d = F) (hPowerL : psiL ^ d = E.sigmaM),
      D.psi = sigmaPrime ^ (m / d) ∧
      E.iM ≫ E.iP = conjugatedInclusion k i 1 ∧
      (1 : base k ⟶ D.G.X)⁻¹ * pointEnd k D.psi 1 = 1 ∧
      psiL ≫ i = i ≫ (innerEnd k D.G 1 * D.psi) ∧
      (conjugatedFixedMap k i E.sigmaM F hF 1 (map_one (pointEnd k F))).range.map
        (fixedAut k D.G K D.psi F (commute_of_power k D.G D.psi F d hPower)
          (FiniteModelSteinbergRootR12.domain_root K k D.G D.psi F d hd
            hPower E.positiveFrobenius)).toMonoidHom =
        (conjugatedFixedMap k i E.sigmaM F hF 1 (map_one (pointEnd k F))).range := by
  intro W b sigmaPrime psiL D E i hF
  have hPower : D.psi ^ d = F := by
    change (sigmaPrime ^ (m / d)) ^ d = F
    rw [← pow_mul, Nat.div_mul_cancel hdm]
    exact W.property.2.2.1
  have hPowerL : psiL ^ d = E.sigmaM := by
    change ((innerEnd k E0.M b * tau0) ^ (m / d)) ^ d = E0.sigmaM
    rw [← pow_mul, Nat.div_mul_cancel hdm]
    exact W.property.2.1
  have hSquare : (innerEnd k E0.M b * tau0) ≫ i = i ≫ sigmaPrime := by
    simpa only [sigmaPrime, map_mul, mul_assoc] using
      corrected_intertwines k i tau0 (innerEnd k D0.G y0.val * sigma0) hTau b
  have hPowers : ∀ n : ℕ,
      ((innerEnd k E0.M b * tau0) ^ n) ≫ i = i ≫ (sigmaPrime ^ n) := by
    intro n
    induction n with
    | zero => simp only [pow_zero, End.one_def, Category.id_comp, Category.comp_id]
    | succ n ih =>
      calc
        ((innerEnd k E0.M b * tau0) ^ (n + 1)) ≫ i =
            ((innerEnd k E0.M b * tau0) ^ n) ≫ ((innerEnd k E0.M b * tau0) ≫ i) := by
          simp only [pow_succ', End.mul_def, Category.assoc]
        _ = ((innerEnd k E0.M b * tau0) ^ n) ≫ (i ≫ sigmaPrime) := by rw [hSquare]
        _ = i ≫ (sigmaPrime ^ (n + 1)) := by
          rw [← Category.assoc, ih]
          simp only [pow_succ', End.mul_def, Category.assoc]
  have hLevi : E.iM ≫ E.iP = conjugatedInclusion k i 1 := by
    change i = i ≫ (innerHom k D.G 1).hom
    exact ((congrArg (fun u : Aut D.G => i ≫ u.hom)
      (map_one (innerHom k D.G))).trans (Category.comp_id i)).symm
  have hLang : (1 : base k ⟶ D.G.X)⁻¹ * pointEnd k D.psi 1 = 1 := by
    simp only [inv_one, map_one, one_mul]
  have hCorrected : psiL ≫ i = i ≫ (innerEnd k D.G 1 * D.psi) := by
    change ((innerEnd k E0.M b * tau0) ^ (m / d)) ≫ i =
      i ≫ (innerEnd k D0.G 1 * (sigmaPrime ^ (m / d)))
    simpa only [map_one, one_mul] using hPowers (m / d)
  refine ⟨hPower, hPowerL, rfl, hLevi, hLang, hCorrected, ?_⟩
  change
    (conjugatedFixedMap k i E.sigmaM F hF 1 (map_one (pointEnd k F))).range.map
      (fixedAut k D0.G K D.psi F (commute_of_power k D0.G D.psi F d hPower)
        (FiniteModelSteinbergRootR12.domain_root K k D0.G D.psi F d hd
          hPower E.positiveFrobenius)).toMonoidHom =
      (conjugatedFixedMap k i E.sigmaM F hF 1 (map_one (pointEnd k F))).range
  simpa only [pow_one] using
    conjugatedFixedMap_range_stable k K i E.sigmaM F hF psiL D.psi 1 1
      hLang (map_one (pointEnd k F)) hCorrected
      (commute_of_power k E.M psiL E.sigmaM d hPowerL)
      (commute_of_power k D.G D.psi F d hPower)
      (FiniteModelSteinbergRootR12.domain_root K k E.M psiL E.sigmaM d hd
        hPowerL hDomainH)
      (FiniteModelSteinbergRootR12.domain_root K k D.G D.psi F d hd
        hPower E.positiveFrobenius) 1

end Feit.ReeOriginalNormSelectedConstructionR63
