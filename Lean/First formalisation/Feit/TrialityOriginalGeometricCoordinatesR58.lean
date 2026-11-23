import Feit.TrialityOriginalCoprimeOrdinaryR58
import Feit.TrialityOriginalGeometricActionR57
import Feit.HomogeneousSkewFixedPointsR8

/-! The same original coprime coordinates map to the actual fixed groups of
the corrected skew products by forward powers. The only target transport is
the proved equality of the literal product map and categorical skewEnd.
The original lower map is d.data.lower, and its inclusion square is retained.
No new quotient, geometric witness, parabolic model or trace comparison is
selected. Actual product models and the normal-radical comparison are separate. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalGeometricCoordinatesR58

run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "TrialityOriginalGeometricCoordinatesR58"

open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 CyclicAutomorphismAmbient CharacterExtensions
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalLowerR47
open TrialityCoprimeOriginalTransportR45 TrialityOriginalGeometricPacketR57
open TrialityOriginalCoprimeOrdinaryR58
open HomogeneousSkewLangTranslationR8 GroupSchemeProductNormalizerR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_COORDINATES_STAGE 00_BEFORE_FORWARD_FIXED"
    (← IO.getStderr).flush

private def forwardFixed (k : Type) [Field k] (r : ℕ)
    (G : Grp (Over (Spec (CommRingCat.of k)))) (psi F : End G)
    (hpower : psi^(r+1)=F) :
    fixedPoints k F ≃*
      fixedPoints k (SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G) psi (r+1)) :=
  (HomogeneousSkewFixedPointsR8.fixedIso k r G (1 : Aut G) psi F (by
    change psi^(r+1)=F ≫ 𝟙 G
    simpa only [Category.comp_id] using hpower)).trans
    (MulEquiv.subgroupCongr (congrArg (fixedPoints k)
      (HomogeneousQuotientSkewWordR8.groupMap_eq_skew k r G (1 : Aut G) psi)))

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_COORDINATES_STAGE 05_AFTER_FORWARD_FIXED"
    (← IO.getStderr).flush

variable {K k : Type} [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
  {G L : Grp (Over (Spec (CommRingCat.of k)))} {i : L ⟶ G}
  {sigma F : End G} {FL tauL : End L} {hFL : FL ≫ i=i ≫ F}
  {y0 : fixedPoints k F} {m : ℕ} {hroot : sigma^m=F}
  {hDomainG : FiniteModelSteinbergR11.Domain K k G sigma}
  [Fintype (fixedPoints k F)] [Finite (fixedPoints k FL)]
  {H : Subgroup (Ambient (fixedAut k G K sigma F
    (commute_of_power k G sigma F m hroot) hDomainG))}
  {theta : Irr (fixedPoints k FL)}
  (d : OriginalGeometricData k G L i sigma F FL tauL hFL y0
    (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)
    H theta m)

local notation "a0" => fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG
local notation "N" => normal a0
local notation "E" => (⊤ : Subgroup (Ambient a0 ⧸ N))
local notation "alpha" => action N E d.data.upper
local notation "M" => actualTorus N H E
local notation "b" => lowerAction N H E d.data.upper d.data.upper_mem
local notation "hab" => lowerAction_val N H E d.data.upper d.data.upper_mem
local notation "RN" => EvenDOriginalAmbientFibreR44.normal alpha
local notation "RH" => EvenDOriginalAmbientFibreR44.lower alpha M b hab
local notation "psiG" => TrialityOriginalGeometricActionR57.correctedEnd (hroot:=hroot) d
local notation "psiL" => innerEnd k L d.b.val*tauL

local instance rawFinite :
    Finite ((actualNormal N E) ⋊[alpha] (complement N E d.data.upper)) :=
  Finite.of_equiv ((actualNormal N E) × complement N E d.data.upper)
    SemidirectProduct.equivProd.symm

include d in
private theorem period_positive : 0 < m := by
  rw [← d.data.quotient_order]
  exact orderOf_pos _

private theorem ambient_power : psiG^(m-1+1)=F := by
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (period_positive (hroot:=hroot) d))]
  exact d.ambient_power

private theorem levi_power : psiL^(m-1+1)=FL := by
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (period_positive (hroot:=hroot) d))]
  exact d.levi_power

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_COORDINATES_STAGE 10_BEFORE_UPPER_EQUIV"
    (← IO.getStderr).flush

/-- The original upper coordinate followed by its literal forward fixed tuple. -/
def upperEquiv : RN ≃*
    fixedPoints k (SkewGroupSchemeFixedR8.skewEnd G (1 : Aut G) psiG (m-1+1)) :=
  (originalUpperEquiv a0 E d.data.upper).trans
    (forwardFixed k (m-1) G psiG F (ambient_power (hroot:=hroot) d))

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_COORDINATES_STAGE 15_AFTER_UPPER_BEFORE_LOWER_HEADER"
    (← IO.getStderr).flush

/-- The same retained lower coordinate followed by its literal forward fixed tuple. -/
def lowerEquiv : (RN).subgroupOf RH ≃*
    fixedPoints k (SkewGroupSchemeFixedR8.skewEnd L (1 : Aut L) psiL (m-1+1)) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_COORDINATES_STAGE 20_LOWER_EQUIV_VALUE_ENTRY"
      (← IO.getStderr).flush
  exact
    (Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv (S := fixedPoints k F) (L := fixedPoints k FL) a0 H E d.data.upper d.data.upper_mem d.data.lower).trans
      (forwardFixed k (m-1) L psiL FL (levi_power (hroot:=hroot) d))
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_COORDINATES_STAGE 25_AFTER_LOWER_EQUIV_VALUE"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_COORDINATES_STAGE 30_AFTER_LOWER_EQUIV_DECLARATION"
    (← IO.getStderr).flush

/-- Its actual point is the original chosen-scheme normal-point map. -/
theorem upper_val (n : RN) :
    (upperEquiv (hroot:=hroot) d n).val =
      TrialityOriginalGeometricActionR57.point (hroot:=hroot) d
        ((EvenDOriginalAmbientFibreR44.normalEquiv alpha).symm n) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_COORDINATES_STAGE 40_UPPER_VAL_PROOF_ENTRY"
      (← IO.getStderr).flush
  rfl
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_COORDINATES_STAGE 45_AFTER_UPPER_VAL_PROOF"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_COORDINATES_STAGE 50_AFTER_UPPER_VAL_DECLARATION"
    (← IO.getStderr).flush

/-- Every upper coordinate is a positive forward iterate of the original point. -/
theorem upper_coordinate (n : RN) (j : Fin (m-1+1)) :
    pointProjection k (Fin (m-1+1)) (fun _ => G) j
      (upperEquiv (hroot:=hroot) d n).val =
      (TrialityOriginalCoprimeSourceR50.originalPoint a0 E d.data.upper n).val ≫
        (psiG^j.val : End G).hom.hom := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_COORDINATES_STAGE 55_UPPER_COORDINATE_VALUE_ENTRY"
      (← IO.getStderr).flush
  exact
    pointTuple_coordinate k (m-1) G psiG
      (originalUpperEquiv a0 E d.data.upper n).val j
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_COORDINATES_STAGE 60_AFTER_UPPER_COORDINATE_VALUE"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_COORDINATES_STAGE 65_AFTER_UPPER_COORDINATE_DECLARATION"
    (← IO.getStderr).flush

/-- Every lower coordinate uses the same d.data.lower and corrected Levi power. -/
theorem lower_coordinate (n : (RN).subgroupOf RH) (j : Fin (m-1+1)) :
    pointProjection k (Fin (m-1+1)) (fun _ => L) j
      (lowerEquiv (hroot:=hroot) d n).val =
      (Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv (S := fixedPoints k F) (L := fixedPoints k FL) a0 H E d.data.upper d.data.upper_mem d.data.lower n).val ≫
        (psiL^j.val : End L).hom.hom := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_COORDINATES_STAGE 70_LOWER_COORDINATE_VALUE_ENTRY"
      (← IO.getStderr).flush
  exact
    pointTuple_coordinate k (m-1) L psiL
      (Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv (S := fixedPoints k F) (L := fixedPoints k FL) a0 H E d.data.upper d.data.upper_mem d.data.lower n).val j
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_COORDINATES_STAGE 75_AFTER_LOWER_COORDINATE_VALUE"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_COORDINATES_STAGE 80_AFTER_LOWER_COORDINATE_DECLARATION"
    (← IO.getStderr).flush

/-- The original lower inclusion is exactly the upper point on the same carrier. -/
theorem lower_val (n : (RN).subgroupOf RH) :
    pointMap k i
      (Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv (S := fixedPoints k F) (L := fixedPoints k FL) a0 H E d.data.upper d.data.upper_mem d.data.lower n).val =
      (originalUpperEquiv a0 E d.data.upper
        (⟨n.val.val, n.property⟩ : RN)).val := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_COORDINATES_STAGE 90_LOWER_VAL_PROOF_ENTRY"
      (← IO.getStderr).flush
  exact congrArg (fun z : fixedPoints k F => z.val)
    (d.data.lower_val (torusOriginal N H E
      ((EvenDOriginalAmbientFibreR44.lowerNormalEquiv alpha M b hab).symm n)))
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_COORDINATES_STAGE 95_AFTER_LOWER_VAL_PROOF"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_COORDINATES_STAGE 100_AFTER_LOWER_VAL_DECLARATION"
    (← IO.getStderr).flush

end Feit.TrialityOriginalGeometricCoordinatesR58

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_COORDINATES_STAGE 110_AFTER_NAMESPACE"
    (← IO.getStderr).flush

