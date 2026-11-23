import Feit.CarterOriginalOperatorIndependenceR16
import Feit.CarterCoefficientSupportSpaceR16
import Feit.HeckePositiveParameterUniquenessR16

/-! Positive normalized operators on an actual original support line are
intrinsic: neither the operator nor its parameter depends on the chosen
coefficient intertwiner. Existence of a positive normalization is separate. -/
noncomputable section
namespace Feit.CarterPositiveSupportUniquenessR16

private theorem unique_on_line {K A : Type*} [Field K] [CharZero K]
    [Ring A] [Algebra K A] (E A₁ A₂ : A)
    (hind : ∀ c : K, c ≠ 0 → LinearIndependent K ![c • E, (1 : A)])
    (h₁ : ∃ c : K, A₁ = c • E) (h₂ : ∃ c : K, A₂ = c • E)
    (q₁ q₂ : ℚ) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (he₁ : A₁ * A₁ = ((q₁ : K) - 1) • A₁ + (q₁ : K) • (1 : A))
    (he₂ : A₂ * A₂ = ((q₂ : K) - 1) • A₂ + (q₂ : K) • (1 : A)) :
    A₁ = A₂ ∧ q₁ = q₂ := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  have hone : (1 : A) ≠ 0 := by
    simpa using LinearIndependent.ne_zero (1 : Fin 2) (hind 1 one_ne_zero)
  have hb : b ≠ 0 := by
    intro hz
    have hq : (q₂ : K) ≠ 0 := Rat.cast_ne_zero.mpr (lt_trans zero_lt_one hq₂).ne'
    apply smul_ne_zero hq hone
    simpa only [hz, zero_smul, zero_mul, smul_zero, zero_add] using he₂.symm
  have hscaled : ((a / b) • (b • E)) * ((a / b) • (b • E)) =
      ((q₁ : K) - 1) • ((a / b) • (b • E)) + (q₁ : K) • (1 : A) := by
    simpa only [smul_smul, div_mul_cancel₀ _ hb] using he₁
  obtain ⟨hc, hq⟩ := HeckePositiveParameterUniquenessR16.scalar_and_parameter
    (b • E) (hind b hb) q₁ q₂ hq₁ hq₂ (a / b) he₂ hscaled
  refine ⟨?_, hq⟩
  calc
    a • E = (a / b) • (b • E) := by rw [smul_smul, div_mul_cancel₀ _ hb]
    _ = b • E := by rw [hc, one_smul]

private theorem unique_intertwining_on_line
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (R : Representation ℂ G V) (E A B : Representation.IntertwiningMap R R)
    (hind : ∀ c : ℂ, c ≠ 0 → LinearIndependent ℂ ![c • E.toLinearMap, 1])
    (hA : ∃ c : ℂ, A = c • E) (hB : ∃ c : ℂ, B = c • E)
    (q₁ q₂ : ℚ) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (he₁ : A.toLinearMap * A.toLinearMap = ((q₁ : ℂ) - 1) • A.toLinearMap +
      (q₁ : ℂ) • (1 : Module.End ℂ V))
    (he₂ : B.toLinearMap * B.toLinearMap = ((q₂ : ℂ) - 1) • B.toLinearMap +
      (q₂ : ℂ) • (1 : Module.End ℂ V)) : A = B ∧ q₁ = q₂ := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have ha' : A.toLinearMap = a • E.toLinearMap :=
    congrArg Representation.IntertwiningMap.toLinearMap ha
  have hb' : B.toLinearMap = b₀ • E.toLinearMap :=
    congrArg Representation.IntertwiningMap.toLinearMap hb₀
  obtain ⟨heq, hq⟩ := unique_on_line E.toLinearMap A.toLinearMap B.toLinearMap
    hind ⟨a, ha'⟩ ⟨b₀, hb'⟩ q₁ q₂ hq₁ hq₂ he₁ he₂
  exact ⟨Representation.IntertwiningMap.ext heq, hq⟩

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open ParabolicLeviProjectionR13 CoinductionSupport

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  {d : ℕ} (J : Finset I) (hJ : J ⊆ b.support)
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  [Representation.IsIrreducible rho]
  (w : D.W) (hpair : pairStabilizes C J rho w)

include hBN hproduct hroot pin hpair in
theorem positive_supported_unique (hw : w ≠ 1) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∀ A B : Representation.IntertwiningMap R R,
      A ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J) X₀
        (C.representative w) →
      B ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J) X₀
        (C.representative w) →
      ∀ q₁ q₂ : ℚ, 1 < q₁ → 1 < q₂ →
      A.toLinearMap * A.toLinearMap = ((q₁ : ℂ) - 1) • A.toLinearMap +
        (q₁ : ℂ) • (1 : Module.End ℂ (Representation.coindV (C.parabolic b J).subtype X₀)) →
      B.toLinearMap * B.toLinearMap = ((q₂ : ℂ) - 1) • B.toLinearMap +
        (q₂ : ℂ) • (1 : Module.End ℂ (Representation.coindV (C.parabolic b J).subtype X₀)) →
      A = B ∧ q₁ = q₂ := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  dsimp only
  intro A B hA hB q₁ q₂ hq₁ hq₂ he₁ he₂
  obtain ⟨S, hS, _, _, _⟩ := CarterOriginalSupportR16.exists_normalized_nonzero_coefficient
    C hBN hproduct hroot hgeo pin J hJ rho w hpair (orderOf w) (pow_orderOf_eq_one w)
  let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
    (C.representative w) (representative_mem_normalizer C hBN hroot J rho w hpair) S.val hS
  have hline (Z) (hZ : Z ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) _ (C.representative w)) : ∃ c : ℂ, Z = c • E :=
    CarterCoefficientSupportLineR16.exists_scalar_of_support
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho (C.representative w)
      (representative_mem_normalizer C hBN hroot J rho w hpair) S hS
      (CarterOriginalSupportR16.stable_overlap C hBN hproduct hroot hgeo pin J hJ w hpair.1) Z hZ
  have hind (c : ℂ) (hc : c ≠ 0) :
      LinearIndependent ℂ ![c • E.toLinearMap, 1] :=
    CarterOriginalOperatorIndependenceR16.linearIndependent_one
      C hBN hproduct hroot hgeo pin J hJ rho w hpair S hS hw c hc
  exact unique_intertwining_on_line _ E A B hind (hline A hA) (hline B hB)
    q₁ q₂ hq₁ hq₂ he₁ he₂

end Feit.CarterPositiveSupportUniquenessR16
