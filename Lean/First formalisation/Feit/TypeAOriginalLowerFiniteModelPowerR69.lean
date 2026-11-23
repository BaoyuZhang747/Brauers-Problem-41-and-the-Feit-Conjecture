import Feit.SourceLeviFrobeniusSchemeR8
import Feit.SpecialLinearPolynomialPeriodR8
import Feit.SpecialLinearWeightedFrobeniusTransportR69

/-! The original linear lower Frobenius has a positive power on the SAME
finite weighted model over F. The plain matrix inclusion, not the inclusion
conjugated by the Lang matrix, gives the comparison with the actual index word.
The word period and transported all-test Frobenius law are reused. No period,
finite-model Domain, selected character or final Type A conclusion is an input. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAOriginalLowerFiniteModelPowerR69
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerSchemeR6
open SpecialLinearAmbientSchemeR6 SpecialLinearWeightBlocksR6
attribute [local instance]
  SpecialLinearWeightedGroupBaseChangeR69.sourceCommRing
  SpecialLinearWeightedGroupBaseChangeR69.sourceHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetCommRing
  SpecialLinearWeightedGroupBaseChangeR69.targetHopf
  SpecialLinearWeightedGroupBaseChangeR69.tensorHopf
  SpecialLinearWeightedGroupBaseChangeR69.targetTower
  SpecialLinearWeightedBaseChangeR69.baseCommRing

private theorem weighted_to_ambient_ext (K I : Type) [CommRing K]
    [Fintype I] [DecidableEq I] (w : I → ℤ)
    (a b : specialGroup K I w ⟶ specialGroup K I (fun _ => 0))
    (hab : ∀ (A : CommAlgCat K)
      (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X),
      ambientPointEquiv K I A (x ≫ a.hom.hom) =
        ambientPointEquiv K I A (x ≫ b.hom.hom)) : a = b := by
  apply Grp.hom_ext
  let A := CommAlgCat.of K (SpecialRing K I w)
  let x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X := 𝟙 _
  have hraw : x ≫ a.hom.hom = x ≫ b.hom.hom :=
    (ambientPointEquiv K I A).injective (hab A x)
  exact (Category.id_comp a.hom.hom).symm.trans
    (hraw.trans (Category.id_comp b.hom.hom))

private theorem plain_inclusion_mono_over (K I : Type) [CommRing K]
    [Fintype I] [DecidableEq I] (w : I → ℤ) :
    Mono (ambientInclusion K I w).hom.hom := by
  letI := ambientInclusion_isClosedImmersion K I w
  constructor
  intro Z a b hab
  apply Over.OverMorphism.ext
  apply (cancel_mono (ambientInclusion K I w).hom.hom.left).mp
  exact congrArg (fun k => k.left) hab

private theorem plain_inclusion_mono (K I : Type) [CommRing K]
    [Fintype I] [DecidableEq I] (w : I → ℤ) :
    Mono (ambientInclusion K I w) := by
  letI := plain_inclusion_mono_over K I w
  constructor
  intro Z a b hab
  apply Grp.hom_ext
  apply (cancel_mono (ambientInclusion K I w).hom.hom).mp
  simpa only [Grp.comp_hom_hom] using congrArg (fun k => k.hom.hom) hab

private theorem conjugate_map_power {C D : Type*} [Category C] [Category D]
    (BC : C ⥤ D) {X : C} {Y : D} (e : BC.obj X ≅ Y) (f0 : End X) (m : ℕ) :
    (End.of (e.inv ≫ BC.map f0 ≫ e.hom)) ^ m =
      e.inv ≫ BC.map (f0 ^ m) ≫ e.hom := by
  induction m with
  | zero =>
      simp only [pow_zero, End.one_def]
      change (𝟙 Y) = e.inv ≫ BC.map (𝟙 X) ≫ e.hom
      rw [BC.map_id X, Category.id_comp, Iso.inv_hom_id]
  | succ m ih =>
      simp only [pow_succ, End.mul_def, Functor.map_comp, ih, Category.assoc,
        Iso.hom_inv_id_assoc]

section Transport
variable (F L I : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  [Fintype I] [DecidableEq I] (w : I → ℤ)

private theorem transported_power (m : ℕ) :
    (SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius F L I w) ^ m =
      (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).inv ≫
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp).map
          ((SpecialLinearWeightedFrobeniusR69.frobenius F I w) ^ m) ≫
        (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w).hom := by
  exact conjugate_map_power
    ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp)
    (SpecialLinearWeightedGroupBaseChangeR69.groupIso I F L w)
    (SpecialLinearWeightedFrobeniusR69.frobenius F I w) m

private theorem transported_plain_square (p : ℕ) [Fact p.Prime] [CharP L p]
    (f : ℕ) (hq : Nat.card F = p ^ f) :
    SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius F L I w ≫
        ambientInclusion L I w =
      ambientInclusion L I w ≫ SpecialLinearPolynomialSchemeR8.power L I p f := by
  apply weighted_to_ambient_ext L I w
  intro A x
  letI : Algebra F A := ((algebraMap L A).comp (algebraMap F L)).toAlgebra
  letI : IsScalarTower F L A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  rw [ambientPointEquiv_inclusion, SpecialLinearPolynomialSchemeR8.power_point,
    ambientPointEquiv_inclusion]
  have ht : pointEquiv L I w A
      (x ≫ (SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius F L I w).hom.hom) =
      specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom
        (pointEquiv L I w A x) :=
    SpecialLinearWeightedFrobeniusTransportR69.transported_point F L I w A x
  rw [ht]
  have hcard : Fintype.card F = p ^ f := by
    simpa only [Nat.card_eq_fintype_card] using hq
  apply Subtype.ext
  ext i j
  change (pointEquiv L I w A x).val.val i j ^ Fintype.card F =
    (pointEquiv L I w A x).val.val i j ^ (p ^ f)
  rw [hcard]
end Transport

section Original
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of L))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of L)))) where
  out _ := inferInstance
variable (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) :=
  Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0 < n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F = p ^ f)
  (w : Index L (scalarFrobenius F L) d n lam → ℤ)
  (hw : ∀ i j,
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i) =
      w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔ w i = w j)
local notation "idx" => SourceLinearFixedReindexR6.indexEquiv F L d n lam
local notation "WF" => w ∘ Equiv.symm (SourceLinearFixedReindexR6.indexEquiv F L d n lam)
local notation "v" => SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam
local notation "FH" => SourceLeviFrobeniusSchemeR8.Linear.lowerF F L d n lam hn hLang p f hq w hw

/-- The original lower Frobenius has the literal index-word square for the
plain inclusion. No rationality of the Lang conjugator is needed here. -/
theorem original_lower_plain_square :
    FH ≫ ambientInclusion L (Fin n) WF =
      ambientInclusion L (Fin n) WF ≫
        SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false v := by
  apply weighted_to_ambient_ext L (Fin n) WF
  intro A x
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  rw [ambientPointEquiv_inclusion,
    SourceLeviFrobeniusSchemeR8.Linear.lowerF_point,
    SpecialLinearPolynomialSchemeR8.word_point, ambientPointEquiv_inclusion]
  rfl

/-- The SAME actual lower Frobenius has a positive finite-model power over
the original F. All finite-model witnesses are literal; none is chosen from
an independent existence theorem. -/
theorem original_lower_finite_model_power :
    letI : Fintype F := Fintype.ofFinite F
    let M := 2 * orderOf v
    let e := SpecialLinearWeightedGroupBaseChangeR69.groupIso (Fin n) F L WF
    let BC := (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F L)))).mapGrp
    let f0 := SpecialLinearWeightedFrobeniusR69.frobenius F (Fin n) WF
    0 < M ∧ FH ^ M = e.inv ≫ BC.map (f0 ^ M) ≫ e.hom := by
  letI : Fintype F := Fintype.ofFinite F
  let M := 2 * orderOf v
  let i := ambientInclusion L (Fin n) WF
  let T := SpecialLinearWeightedFrobeniusTransportR69.transportedFrobenius F L (Fin n) WF
  letI : Mono i := plain_inclusion_mono L (Fin n) WF
  have hF : i ≫ SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false v = FH ≫ i :=
    (original_lower_plain_square F L d n lam hn hLang p f hq w hw).symm
  have hT : i ≫ SpecialLinearPolynomialSchemeR8.power L (Fin n) p f = T ≫ i :=
    (transported_plain_square F L (Fin n) WF p f hq).symm
  have hpF := SkewEndomorphismNaturalityR8.power_square i FH
    (End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false v)) hF M
  have hpT := SkewEndomorphismNaturalityR8.power_square i T
    (End.of (SpecialLinearPolynomialSchemeR8.power L (Fin n) p f)) hT M
  have hpower : FH ^ M = T ^ M := by
    apply (cancel_mono i).mp
    calc
      (FH ^ M) ≫ i = i ≫ ((End.of (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false v)) ^ M) :=
        hpF.symm
      _ = i ≫ End.of (SpecialLinearPolynomialSchemeR8.power L (Fin n) p (f * M)) :=
        congrArg (fun k => i ≫ k)
          (SpecialLinearPolynomialPeriodR8.word_period L (Fin n) p f false v)
      _ = i ≫ ((End.of (SpecialLinearPolynomialSchemeR8.power L (Fin n) p f)) ^ M) :=
        congrArg (fun k => i ≫ k)
          (SpecialLinearPolynomialPeriodR8.power_iterate L (Fin n) p f M).symm
      _ = (T ^ M) ≫ i := hpT
  exact ⟨SpecialLinearPolynomialPeriodR8.period_positive (Fin n) v,
    hpower.trans (transported_power F L (Fin n) WF M)⟩
end Original
end Feit.TypeAOriginalLowerFiniteModelPowerR69
