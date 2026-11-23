import Lean.Meta.Sorry
import Lean.Elab.BuiltinEvalCommand
import Feit.CarterPrincipalCoefficientReflectionR21
import Feit.CarterPrincipalCoefficientSupportedR21
import Feit.CarterGammaAlternatingNormalFormsR17

/-! The original indexed family is transported on the same T, with the same
rational parameters. Any positive supported target family on that T agrees
with this constructed family; no second simple-family choice is made. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalCoefficientFamilyDiagnosticR21
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open ParabolicLeviProjectionR13 CarterCoefficientSupportSpaceR16
open PrincipalLineCoefficientTransportR21 PrincipalLineCoefficientSupportR21
open CarterGammaCanonicalReflectionR17 CarterPrincipalCoefficientReflectionR21

local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
local instance (σ : ℂ ≃+* ℂ) :
    RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : LeviGeometry C) (J : Finset I) (hJ : J ⊆ b.support)
  (lam : C.levi J →* ℂˣ) (σ : ℂ ≃+* ℂ)
  (T : Finset (X ⧸ C.rootSpan J))

local notation "ρ₁" => linearCharacterRepresentation lam
local notation "ρ₂" => linearCharacterRepresentation (coefficientLine lam σ)
local notation "π" => LeviSplit.projection (LeviGeometry.full hgeo b J hJ)
local notation "X₁" => MonoidHom.comp ρ₁ π
local notation "X₂" => MonoidHom.comp ρ₂ π
local notation "R₁" => coind (Subgroup.subtype (C.parabolic b J)) X₁
local notation "R₂" => coind (Subgroup.subtype (C.parabolic b J)) X₂
local notation "E" => PrincipalLineCoefficientTransportR21.coindEquiv
  (Subgroup.subtype (C.parabolic b J)) π lam σ

def transportedFamily (A : T → IntertwiningMap R₁ R₁) : T → IntertwiningMap R₂ R₂ :=
  fun i => transportIntertwiner (C.parabolic b J) π lam σ (A i)

theorem transportedFamily_apply (A : T → IntertwiningMap R₁ R₁)
    (i : T) (f : coindV (C.parabolic b J).subtype X₁) :
    E (A i f) = transportedFamily C hgeo J hJ lam σ T A i (E f) := by
  change E (A i f) = E (A i ((E).symm (E f)))
  rw [LinearEquiv.symm_apply_apply]

theorem transportedFamily_quadratic (A : T → IntertwiningMap R₁ R₁)
    (param : T → ℚ) (i : T)
    (hquad : (A i).toLinearMap * (A i).toLinearMap =
      (((param i : ℚ) : ℂ) - 1) • (A i).toLinearMap + ((param i : ℚ) : ℂ) • 1) :
    (transportedFamily C hgeo J hJ lam σ T A i).toLinearMap *
        (transportedFamily C hgeo J hJ lam σ T A i).toLinearMap =
      (((param i : ℚ) : ℂ) - 1) •
        (transportedFamily C hgeo J hJ lam σ T A i).toLinearMap +
          ((param i : ℚ) : ℂ) • 1 := by
  let e : coindV (C.parabolic b J).subtype X₁ ≃ₛₗ[σ.toRingHom]
      coindV (C.parabolic b J).subtype X₂ := E
  have hsmul (c : ℂ) (B : Module.End ℂ (coindV (C.parabolic b J).subtype X₁)) :
      e.conjRingEquiv (c • B) = σ c • e.conjRingEquiv B :=
    e.conj.map_smulₛₗ c B
  change e.conjRingEquiv (A i).toLinearMap * e.conjRingEquiv (A i).toLinearMap =
    (((param i : ℚ) : ℂ) - 1) • e.conjRingEquiv (A i).toLinearMap +
      ((param i : ℚ) : ℂ) • 1
  calc
    _ = e.conjRingEquiv ((A i).toLinearMap * (A i).toLinearMap) :=
      (map_mul e.conjRingEquiv _ _).symm
    _ = e.conjRingEquiv ((((param i : ℚ) : ℂ) - 1) • (A i).toLinearMap +
        ((param i : ℚ) : ℂ) • 1) := congrArg e.conjRingEquiv hquad
    _ = σ (((param i : ℚ) : ℂ) - 1) • e.conjRingEquiv (A i).toLinearMap +
        σ ((param i : ℚ) : ℂ) • 1 := by
      rw [map_add, hsmul (((param i : ℚ) : ℂ) - 1) (A i).toLinearMap,
        hsmul ((param i : ℚ) : ℂ) (1 : Module.End ℂ (coindV (C.parabolic b J).subtype X₁)),
        map_one]
    _ = _ := by rw [map_sub, map_ratCast, map_one]

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C) (longest : SubsystemLongestChoices C)
  (hTall : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J ρ₁)

include hTall in
theorem transportedFamily_spec (A : T → IntertwiningMap R₁ R₁) (param : T → ℚ)
    (hA : ∀ i : T,
      A i ∈ supportSpace (C.parabolic b J) X₁ (C.representative (chosenWeyl C hBN hroot hgeo longest J ρ₁ i (hTall i i.property))) ∧
      A i ≠ 0 ∧ 1 < param i ∧
      (A i).toLinearMap * (A i).toLinearMap =
        (((param i : ℚ) : ℂ) - 1) • (A i).toLinearMap + ((param i : ℚ) : ℂ) • 1) :
    ∀ i : T,
      transportedFamily C hgeo J hJ lam σ T A i ∈
        supportSpace (C.parabolic b J) X₂ (C.representative (chosenWeyl C hBN hroot hgeo longest J ρ₂ i
          (mapped_mem C hgeo longest J lam σ i (hTall i i.property)))) ∧
      transportedFamily C hgeo J hJ lam σ T A i ≠ 0 ∧ 1 < param i ∧
      (transportedFamily C hgeo J hJ lam σ T A i).toLinearMap *
          (transportedFamily C hgeo J hJ lam σ T A i).toLinearMap =
        (((param i : ℚ) : ℂ) - 1) •
          (transportedFamily C hgeo J hJ lam σ T A i).toLinearMap +
            ((param i : ℚ) : ℂ) • 1 := by
  intro i
  refine ⟨?_, ?_, (hA i).2.2.1, ?_⟩
  · have hs : transportedFamily C hgeo J hJ lam σ T A i ∈
        supportSpace (C.parabolic b J) X₂ (C.representative (chosenWeyl C hBN hroot hgeo longest J ρ₁ i (hTall i i.property))) :=
      (supportSpace_transport_iff (C.parabolic b J) π lam σ (A i)
        (C.representative (chosenWeyl C hBN hroot hgeo longest J ρ₁ i (hTall i i.property)))).mpr (hA i).1
    have hn : C.representative (chosenWeyl C hBN hroot hgeo longest J ρ₂ i
          (mapped_mem C hgeo longest J lam σ i (hTall i i.property))) = C.representative (chosenWeyl C hBN hroot hgeo longest J ρ₁ i (hTall i i.property)) :=
      representative_coefficient C hgeo longest J lam σ hBN hroot hJ i
        (hTall i i.property)
    exact Eq.mpr (congrArg (fun n : G =>
      transportedFamily C hgeo J hJ lam σ T A i ∈
        supportSpace (C.parabolic b J) X₂ n) hn) hs
  · intro hz
    apply (hA i).2.1
    apply IntertwiningMap.toLinearMap_injective R₁ R₁
    apply (E).conjRingEquiv.injective
    have hz' := congrArg IntertwiningMap.toLinearMap hz
    change (E).conjRingEquiv (A i).toLinearMap = 0 at hz'
    change (E).conjRingEquiv (A i).toLinearMap =
      (E).conjRingEquiv (0 : Module.End ℂ (coindV (C.parabolic b J).subtype X₁))
    rw [map_zero]
    exact hz'
  · exact transportedFamily_quadratic C hgeo J hJ lam σ T A param i (hA i).2.2.2

variable (hproduct : ReducedWordProduct C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hTall hproduct pin in
theorem compare_family (A₁ : T → IntertwiningMap R₁ R₁)
    (A₂ : T → IntertwiningMap R₂ R₂) (param₁ param₂ : T → ℚ)
    (hA₁ : ∀ i : T, A₁ i ∈ supportSpace (C.parabolic b J) X₁ (C.representative (chosenWeyl C hBN hroot hgeo longest J ρ₁ i (hTall i i.property))))
    (hA₂ : ∀ i : T, A₂ i ∈ supportSpace (C.parabolic b J) X₂ (C.representative (chosenWeyl C hBN hroot hgeo longest J ρ₂ i
          (mapped_mem C hgeo longest J lam σ i (hTall i i.property)))))
    (hp₁ : ∀ i, 1 < param₁ i) (hp₂ : ∀ i, 1 < param₂ i)
    (hq₁ : ∀ i, (A₁ i).toLinearMap * (A₁ i).toLinearMap =
      (((param₁ i : ℚ) : ℂ) - 1) • (A₁ i).toLinearMap + ((param₁ i : ℚ) : ℂ) • 1)
    (hq₂ : ∀ i, (A₂ i).toLinearMap * (A₂ i).toLinearMap =
      (((param₂ i : ℚ) : ℂ) - 1) • (A₂ i).toLinearMap + ((param₂ i : ℚ) : ℂ) • 1) :
    (∀ i f, E (A₁ i f) = A₂ i (E f)) ∧ param₁ = param₂ ∧
      transportedFamily C hgeo J hJ lam σ T A₁ = A₂ := by
  have h (i : T) := CarterPrincipalCoefficientSupportedR21.normalized_supported
    C hBN hproduct hroot hgeo pin J hJ lam σ (chosenWeyl C hBN hroot hgeo longest J ρ₁ i (hTall i i.property))
    (chosen_pair C hBN hroot hgeo longest J ρ₁ i (hTall i i.property))
    (CarterGammaAlternatingNormalFormsR17.simpleReflection_ne_one
      C hBN hroot hgeo longest J ρ₁ T hTall i) (A₁ i) (A₂ i) (hA₁ i)
    (by
      have htarget := hA₂ i
      have hn := representative_coefficient C hgeo longest J lam σ hBN hroot hJ i
        (hTall i i.property)
      rw [hn] at htarget
      exact htarget)
    (param₁ i) (param₂ i) (hp₁ i) (hp₂ i) (hq₁ i) (hq₂ i)
  refine ⟨fun i => (h i).1, funext (fun i => (h i).2), ?_⟩
  funext i
  apply IntertwiningMap.toLinearMap_injective R₂ R₂
  apply LinearMap.ext
  intro f
  change E (A₁ i ((E).symm f)) = A₂ i f
  calc
    E (A₁ i ((E).symm f)) = A₂ i (E ((E).symm f)) := (h i).1 ((E).symm f)
    _ = A₂ i f := congrArg (fun v : coindV (C.parabolic b J).subtype X₂ => A₂ i v)
      ((E).apply_symm_apply f)

end Feit.CarterPrincipalCoefficientFamilyDiagnosticR21

/- Diagnostic only: inspect exactly the two failed declarations, with no
   transitive constant traversal or proof/context pretty printing. -/
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    let names : Array Lean.Name := #[
      `Feit.CarterPrincipalCoefficientFamilyDiagnosticR21.transportedFamily_spec,
      `Feit.CarterPrincipalCoefficientFamilyDiagnosticR21.compare_family]
    for name in names do
      match (← Lean.getEnv).checked.get.find? name with
      | none => Lean.logInfo m!"FAMILY_DIAGNOSTIC {name}: declaration missing"
      | some ci =>
        let fields : Array (String × Lean.Expr) :=
          #[(("type" : String), ci.type)] ++
            (match ci.value? true with
             | some value => #[("value", value)]
             | none => #[])
        for (label, expr) in fields do
          Lean.logInfo m!"FAMILY_DIAGNOSTIC {name} {label}: hasSorry={expr.hasSorry}, hasSyntheticSorry={expr.hasSyntheticSorry}"
          match expr.find? (fun e => e.isSorry) with
          | none => pure ()
          | some found =>
            match (Lean.Meta.isLabeledSorry? found).bind (fun view => view.module?) with
            | none => Lean.logInfo m!"FAMILY_DIAGNOSTIC {name} {label}: first sorry unlabeled, synthetic={found.isSyntheticSorry}"
            | some loc =>
              Lean.logInfo m!"FAMILY_DIAGNOSTIC {name} {label}: first sorry origin={loc.module}:{loc.range.pos.line}:{loc.range.pos.column}, synthetic={found.isSyntheticSorry}"
