import Feit.TrialityOriginalRawCoordinatesR66

/-! The actual lower forward tuple of the SAME original geometric data d.
The product inclusion square follows from the retained coordinate and power
formulas. No coordinate equality, action equality or trace outcome is supplied. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option stderrAsMessages false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalLowerForwardR66

-- Premise retrieval only: all declarations still undergo ordinary kernel checking.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "TrialityOriginalLowerForwardR66"
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 CyclicAutomorphismAmbient CharacterExtensions
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalLowerR47
open TrialityOriginalGeometricPacketR57

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {K k : Type} [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
  {G L : Grp (Over (Spec (CommRingCat.of k)))} {i : L ⟶ G}
  {sigma F : End G} {FL tauL : End L} {hFL : FL ≫ i = i ≫ F}
  {y0 : fixedPoints k F} {m : ℕ} {hroot : sigma ^ m = F}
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
local notation "psiG" => TrialityOriginalGeometricActionR57.correctedEnd (hroot := hroot) d
local notation "psiL" => innerEnd k L d.b.val * tauL

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_LOWER_COMMAND_00_BEFORE_FIRST"
    (← IO.getStderr).flush

/-- The original raw lower tuple through the literal product Levi inclusion. -/
theorem lower_inclusion_tuple
    (hrestrict : psiL ≫ i = i ≫ psiG) (l : (RN).subgroupOf RH) :
    (TrialityOriginalRawCoordinatesR66.rawLowerEquiv (hroot := hroot) d l).val ≫
        (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
          (fun _ => G) (fun _ => L) (fun _ => i)).hom.hom =
      HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) G psiG
        (pointMap k i
          (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
            (S := fixedPoints k F) (L := fixedPoints k FL)
            a0 H E d.data.upper d.data.upper_mem d.data.lower l).val) := by
  let q : base k ⟶ L.X :=
    (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
      (S := fixedPoints k F) (L := fixedPoints k FL)
      a0 H E d.data.upper d.data.upper_mem d.data.lower l).val
  have hnatural := congrArg
    (fun f : L ⟶ ∏ᶜ (fun _ : Fin (m - 1 + 1) => G) => f.hom.hom)
    (SkewEndomorphismNaturalityR8.diagonal_natural
      i psiL psiG hrestrict.symm (m - 1 + 1))
  change (CyclicEndomorphismFixedR8.diagonal L psiL (m - 1 + 1)).hom.hom ≫
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
        (fun _ => G) (fun _ => L) (fun _ => i)).hom.hom =
    i.hom.hom ≫
      (CyclicEndomorphismFixedR8.diagonal G psiG (m - 1 + 1)).hom.hom at hnatural
  change (q ≫ (CyclicEndomorphismFixedR8.diagonal L psiL (m - 1 + 1)).hom.hom) ≫
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
        (fun _ => G) (fun _ => L) (fun _ => i)).hom.hom =
    (q ≫ i.hom.hom) ≫
      (CyclicEndomorphismFixedR8.diagonal G psiG (m - 1 + 1)).hom.hom
  exact (Category.assoc _ _ _).trans
    ((congrArg
      (fun f : L.X ⟶ (∏ᶜ (fun _ : Fin (m - 1 + 1) => G)).X => q ≫ f)
      hnatural).trans (Category.assoc _ _ _).symm)

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_LOWER_COMMAND_10_BETWEEN_THEOREMS"
    (← IO.getStderr).flush

/-- The SAME lower tuple is the original upper tuple on its included element. -/
theorem lower_upper_square
    (hrestrict : psiL ≫ i = i ≫ psiG) (l : (RN).subgroupOf RH) :
    (TrialityOriginalRawCoordinatesR66.rawLowerEquiv (hroot := hroot) d l).val ≫
        (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
          (fun _ => G) (fun _ => L) (fun _ => i)).hom.hom =
      (TrialityOriginalRawCoordinatesR66.rawUpperEquiv (hroot := hroot) d
        (⟨l.val.val, l.property⟩ : RN)).val := by
  have hTuple := lower_inclusion_tuple (hroot := hroot) d hrestrict l
  have hPoint := TrialityOriginalGeometricCoordinatesR58.lower_val
    (K := K) (k := k) (G := G) (L := L) (i := i) (hroot := hroot) d l
  have hUpper :
      HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) G psiG
        (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv
          a0 E d.data.upper (⟨l.val.val, l.property⟩ : RN)).val =
      (TrialityOriginalRawCoordinatesR66.rawUpperEquiv (hroot := hroot) d
        (⟨l.val.val, l.property⟩ : RN)).val := by
    rfl
  exact hTuple.trans
    ((congrArg (HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) G psiG)
      hPoint).trans hUpper)

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_LOWER_COMMAND_20_AFTER_SECOND"
    (← IO.getStderr).flush

end Feit.TrialityOriginalLowerForwardR66
