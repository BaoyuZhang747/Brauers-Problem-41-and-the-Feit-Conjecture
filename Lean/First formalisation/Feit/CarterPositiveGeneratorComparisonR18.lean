import Feit.CarterNormalizedCoefficientComparisonR18
import Feit.CarterPositiveSupportUniquenessR16
import Feit.CarterOffGammaRawReverseR15

/-! Match an actual normalized K coefficient operator with a given original
complex positive support operator through the supplied lower equivalence.
The field and equivalence stay abstract here; the original model consumer
supplies its one already constructed comparison and normalization tuple. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterPositiveGeneratorComparisonR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15
open CarterCoefficientIntertwinerR15
open ParabolicLeviProjectionR13

variable {K G I X Y : Type*} [Field K] [CharZero K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (ρ : Representation K (C.levi J) (Fin d → K))
  (σ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (e : Representation.Equiv (coordinateScalarExtension (algebraMap K ℂ) ρ) σ)
  [hσ : Representation.IsIrreducible σ]
  (w : D.W) (hpair : pairStabilizes C J σ w) (hw : w ≠ 1)
  (n : G) (hn : n ∈ Subgroup.normalizer (C.levi J : Set G))
  (hrep : n = C.representative w)
  (S : (Module.End K (Fin d → K))ˣ)
  (hS : ∀ (l : C.levi J) (v : Fin d → K),
    S.val (ρ (inverseLeviAction (C.levi J) n hn l) v) = ρ l (S.val v))
  [((C.radical b J).subgroupOf (C.parabolic b J)).Normal]

local notation "split" => hgeo.full b J hJ
local notation "CP" => Representation.coindV (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp ρ (LeviSplit.projection (split)))
local notation "Rσ" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp σ (LeviSplit.projection (split)))
local notation "AK" => Representation.IntertwiningMap.toLinearMap
  (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (LeviSplit.disjoint (split)) (LeviSplit.product (split)) ρ n hn S.val hS)
local notation "E" => CarterNormalizedCoefficientComparisonR18.comparison
  (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
  (LeviSplit.disjoint (split)) (LeviSplit.product (split)) ρ σ e

include hBN hproduct hroot pin hσ hpair hw hrep in
theorem «matches» (A₀ : Module.End K CP) (c : K) (q : ℚ) (hq : 1 < q)
    (heq : A₀ = c • AK)
    (hquad : A₀ ^ 2 = ((q : K) - 1) • A₀ + (q : K) • 1)
    (A : Representation.IntertwiningMap Rσ Rσ)
    (hA : A ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) (MonoidHom.comp σ (LeviSplit.projection (split)))
      (C.representative w))
    (parameter : ℚ) (hp : 1 < parameter)
    (hquadA : A.toLinearMap * A.toLinearMap =
      ((parameter : ℂ) - 1) • A.toLinearMap + (parameter : ℂ) • 1) :
    (E).conj (A₀.baseChange ℂ) = A.toLinearMap ∧ q = parameter := by
  let B : Representation.IntertwiningMap Rσ Rσ :=
    algebraMap K ℂ c • CarterNormalizedCoefficientComparisonR18.originalOperator
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (split).disjoint (split).product ρ σ e n hn S hS
  have hconj : (E).conj (A₀.baseChange ℂ) = B.toLinearMap :=
    (congrArg (fun f : Module.End K CP => (E).conj (f.baseChange ℂ)) heq).trans
      (CarterNormalizedCoefficientComparisonR18.normalized_conjugate
        (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
        (split).disjoint (split).product ρ σ e n hn S hS c)
  have hs : B ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) (MonoidHom.comp σ (LeviSplit.projection (split))) n :=
    CarterNormalizedCoefficientComparisonR18.normalized_supported
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (split).disjoint (split).product ρ σ e n hn S hS c
  have hsupport : B ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) (MonoidHom.comp σ (LeviSplit.projection (split)))
      (C.representative w) :=
    (congrArg (fun g : G => B ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) (MonoidHom.comp σ (LeviSplit.projection (split))) g) hrep).mp hs
  have hscaled : (c • AK) ^ 2 = ((q : K) - 1) • (c • AK) + (q : K) • 1 :=
    (congrArg (fun f : Module.End K CP =>
      f ^ 2 = ((q : K) - 1) • f + (q : K) • 1) heq).mp hquad
  have hquadB : B.toLinearMap * B.toLinearMap =
      ((q : ℂ) - 1) • B.toLinearMap + (q : ℂ) • 1 := by
    have h := CarterNormalizedCoefficientComparisonR18.normalized_quadratic
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (split).disjoint (split).product ρ σ e n hn S hS c q hscaled
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    have hv := congrArg (fun F => (F f).val x) h
    change (B (B f)).val x = ((q : ℂ) - 1) • (B f).val x + (q : ℂ) • f.val x at hv ⊢
    exact hv
  obtain ⟨hBA, hparameter⟩ := CarterPositiveSupportUniquenessR16.positive_supported_unique
    C hBN hproduct hroot (standardGeometry C hgeo) pin J hJ σ w hpair hw
    B A hsupport hA q parameter hq hp hquadB hquadA
  exact ⟨hconj.trans (congrArg Representation.IntertwiningMap.toLinearMap hBA), hparameter⟩

end Feit.CarterPositiveGeneratorComparisonR18
