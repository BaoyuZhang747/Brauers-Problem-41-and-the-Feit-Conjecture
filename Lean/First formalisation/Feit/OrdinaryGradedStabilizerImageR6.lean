import Feit.CenteredLinearPairStabilizerR3
import Feit.CenteredCentralizerIndexR3
import Feit.KernelOrbitStabilizerQuotientR3

/-! The determinant of the actual stabilizer of the full integer-graded
Jordan datum. For distinct positive lengths k*w with a genuine w=1 block,
its image is exactly the kth powers. This is the graded datum stabilizer;
the larger U1/eta stabilizer is not identified with it here. No pair-class
count, inertia, Lang, wavefront or character hypothesis is supplied. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryGradedStabilizerImageR6
open CenteredJordanSumR2 GradedMatrixDatumActionR3
open CenteredCentralizerDeterminantR3 CenteredUnitaryDatumCorrectionR3
open CenteredUnitaryScalarCentralizerR3 CenteredUnitaryFiltrationR2
open CenteredUnitaryAmbientDeterminantR3 WeightedPowerImageR3

section Linear
variable (K : Type*) [Field K] {S : Type*} [Fintype S] [DecidableEq S]
  (lengths : S → ℕ)

def linearDeterminant :
    MulAction.stabilizer (Matrix (Index lengths) (Index lengths) K)ˣ
      (sourceDatum K lengths) →* Kˣ :=
  (unitDet lengths).comp (MulAction.stabilizer
    (Matrix (Index lengths) (Index lengths) K)ˣ (sourceDatum K lengths)).subtype

theorem linear_image_iff (hl : Function.Injective lengths) (hp : ∀ s, 0 < lengths s)
    (x : Kˣ) : x ∈ (linearDeterminant K lengths).range ↔
      ∃ c : S → Kˣ, weightedProduct lengths c = x := by
  rw [← determinant_image_iff lengths hl hp]
  constructor
  · rintro ⟨u, hu⟩
    have hmem := (mem_stabilizer_datum_iff K (Index lengths) (weights lengths)
      (shiftOperator lengths K) u.val).mp u.property
    exact ⟨u.val, hmem.1, hmem.2, hu⟩
  · rintro ⟨u, hg, hc, hd⟩
    exact ⟨⟨u, (mem_stabilizer_datum_iff K (Index lengths) (weights lengths)
      (shiftOperator lengths K) u).mpr ⟨hg, hc⟩⟩, hd⟩

theorem linear_scaled_image (w : S → ℕ) (k : ℕ)
    (hl : Function.Injective (fun s => k * w s)) (hp : ∀ s, 0 < k * w s)
    (s₀ : S) (hw : w s₀ = 1) :
    (linearDeterminant K (fun s => k * w s)).range =
      (powMonoidHom k : Kˣ →* Kˣ).range := by
  ext x
  rw [linear_image_iff K _ hl hp]
  exact exists_iff_power w k s₀ hw x

theorem linear_scaled_index [Finite K] (w : S → ℕ) (k : ℕ)
    (hl : Function.Injective (fun s => k * w s)) (hp : ∀ s, 0 < k * w s)
    (s₀ : S) (hw : w s₀ = 1) :
    (linearDeterminant K (fun s => k * w s)).range.index = Nat.gcd k (Nat.card K - 1) := by
  rw [linear_scaled_image K w k hl hp s₀ hw]
  exact FiniteFieldPowerIndexR3.units_power_index K k

end Linear

section Unitary
variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

def unitaryDeterminant :
    MulAction.stabilizer (unitarySubgroup F K hquad lengths) (sourceDatum K lengths) →*
      normOneUnits F K hquad :=
  (ambientDet F K hquad lengths).comp
    (MulAction.stabilizer (unitarySubgroup F K hquad lengths) (sourceDatum K lengths)).subtype

theorem unitary_image_eq_centralizer (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) :
    (unitaryDeterminant F K hquad lengths).range =
      (CenteredUnitaryDeterminantR3.determinantHom F K hquad lengths hp).range := by
  ext x
  constructor
  · rintro ⟨u, hu⟩
    have hc : u.val.val ∈ unitaryCentralizer F K hquad lengths := by
      exact (le_of_eq (stabilizer_eq_centralizer F K hquad lengths hl hp)) u.property
    exact ⟨⟨u.val.val, hc⟩, hu⟩
  · rintro ⟨u, hu⟩
    have hs : centralizerInclusion F K hquad lengths u ∈
        MulAction.stabilizer (unitarySubgroup F K hquad lengths) (sourceDatum K lengths) := by
      rw [stabilizer_eq_centralizer F K hquad lengths hl hp]
      exact u.property
    exact ⟨⟨centralizerInclusion F K hquad lengths u, hs⟩, hu⟩

theorem unitary_scaled_image (w : S → ℕ) (k : ℕ)
    (hl : Function.Injective (fun s => k * w s)) (hp : ∀ s, 0 < k * w s)
    (s₀ : S) (hw : w s₀ = 1) :
    (unitaryDeterminant F K hquad (fun s => k * w s)).range =
      (powMonoidHom k : normOneUnits F K hquad →* normOneUnits F K hquad).range := by
  rw [unitary_image_eq_centralizer F K hquad _ hl hp]
  ext x
  exact CenteredUnitaryDeterminantR3.scaled_determinant_image F K hquad w k hp s₀ hw x

theorem unitary_scaled_index (w : S → ℕ) (k : ℕ)
    (hl : Function.Injective (fun s => k * w s)) (hp : ∀ s, 0 < k * w s)
    (s₀ : S) (hw : w s₀ = 1) :
    (unitaryDeterminant F K hquad (fun s => k * w s)).range.index =
      Nat.gcd k (Nat.card F + 1) := by
  rw [unitary_scaled_image F K hquad w k hl hp s₀ hw]
  exact FiniteFieldPowerIndexR3.normOneUnits_power_index F K hquad k

end Unitary
end Feit.OrdinaryGradedStabilizerImageR6
