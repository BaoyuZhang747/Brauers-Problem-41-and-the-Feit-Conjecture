import Feit.SourceUniformLinearBetaProjectorR6
import Feit.SourceUniformUnitaryBetaProjectorR6
import Feit.SourceUniformSupportFieldR6
import Feit.SourceUniformNontrivialScalarR6
import Feit.SourceUniformCanonicalBetaFieldsR6

/-! Conditional downstream field normalization for the same original selected
beta. The literal original beta-value family is an explicit OPEN hypothesis.
It is not a published input or a completed manuscript conclusion. The final
source consumer must discharge it from the actual beta-value calculation.
Source normalization keeps the same canonical chi through exact packet equality;
the raw beta is its actual coordinate pullback, with the same psi and e. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUniformGeneralBetaFieldNormalizationR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open OrdinaryUniformTorusLabelR6 OrdinaryUniformRootCosetR6
open OrdinaryUniformSelectorCoordinatesR6 OrdinaryUniformBetaCoordinatesR6
open OrdinaryUniformAmbientCoordinatesR6 DeterminantScalarTorusR5
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnipotentCharacterValuesR2 SourceUniformAllocationShapesR6

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Linear
variable
  (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (scalarFrobenius F L) k lam)
  (b : ℤ)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ b)
  (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)))
  (hmult : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    ((chi : _ → ℂ) ∘ (linearUpper F k a).subtype) = 1)

include hsep hlam hAbove in
theorem linear_field_lower_of_original_values
    (hr : 2 < Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) b.natAbs)
    (hvalues : ∀ (lam0 : Lˣ) (hs0 : Stable (scalarFrobenius F L) k lam0),
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL
        (VirtualFiberProduct.pullbackIrr (linearEquiv F k a) chi)
        (SourceUniformLinearBetaProjectorR6.originalXi h hb hJordan hGL
          F L p ψ k hkp lam0 a ha hs0) →
      ∀ (x : Fˣ) (hx : x ^ k = 1) (hxne : x ≠ 1),
        ∃ δ : ℚ, δ ≠ 0 ∧
          SourceLinearStaircaseIsotypicR3.beta F (uniformLengths k a) p
            (VirtualFiberProduct.pullbackIrr (linearEquiv F k a) chi)
            (linear_multiplicity F k a p chi hmult)
            (CenteredLinearScalarElementR5.lowerElement F (uniformLengths k a)
              (shortest a ha) p x
              (by rw [SourceUniformLinearBetaProjectorR6.shortest_length k a ha]; exact hx)) =
          (((CenteredScalarCentralizerHeisenbergR6.etaH F (uniformLengths k a)
            (shortest a ha) p x hxne).degree : ℚ) * δ : ℚ) *
            SourceUniformSupportFieldR6.linearSupportWeight F L p ψ k hkp lam0 a ha hs0
              (linearUnitsEquiv F L x)) :
    cyclotomicField (Nat.gcd k (Nat.card F-1) /
      Nat.gcd (Nat.gcd k (Nat.card F-1)) b.natAbs) ≤
      (linearBeta F k a p chi hmult).field := by
  obtain ⟨lam0, hs0, hnormalized, hpacket⟩ :=
    SourceUniformNormalizationR6.linear_exists_normalized_packet
      h hb hJordan hGL hsep F L p ψ k hkp lam a ha hstable b hlam
  have ha0 : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
      (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
        (linearScalarLabel F L p ψ k hkp lam0 a ha hs0)) := by
    change chi ∈ linearPacket h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam0 a ha hs0)
    rw [← hpacket]
    exact hAbove
  let chi0 := VirtualFiberProduct.pullbackIrr (linearEquiv F k a) chi
  have hmult0 := linear_multiplicity F k a p chi hmult
  have hAbove0 : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi0
      (SourceUniformLinearBetaProjectorR6.originalXi h hb hJordan hGL
        F L p ψ k hkp lam0 a ha hs0) := by
    exact (linear_liesAbove_iff F k a chi
      (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
        (linearScalarLabel F L p ψ k hkp lam0 a ha hs0))).mpr ha0
  obtain ⟨x, hxne, hx, horder⟩ :=
    SourceUniformNontrivialScalarR6.linear_exists F L p ψ k b hr
  let eta0 := CenteredScalarCentralizerHeisenbergR6.etaH F (uniformLengths k a)
    (shortest a ha) p x hxne
  let beta0 := SourceLinearStaircaseIsotypicR3.beta F (uniformLengths k a) p chi0 hmult0
  let z := CenteredLinearScalarElementR5.lowerElement F (uniformLengths k a)
    (shortest a ha) p x
    (by rw [SourceUniformLinearBetaProjectorR6.shortest_length k a ha]; exact hx)
  obtain ⟨δ, hδ, hvalue⟩ := hvalues lam0 hs0 hAbove0 x hx hxne
  have hlow := SourceUniformSupportFieldR6.linear_field_lower_of_value
    F L p ψ k hkp lam0 a ha beta0 eta0 z δ hδ b
    (Nat.gcd k (Nat.card F-1)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos k))
    hs0 hnormalized (linearUnitsEquiv F L x) horder hvalue
  exact hlow.trans (le_of_eq
    (OrdinaryUniformBetaCoordinatesR6.linear_beta_field F k a p chi hmult))
end Linear

section Unitary
variable
  (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a) (hstable : Stable (inverseFrobenius F L) k lam)
  (b : ℤ)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ b)

local instance : Finite (standardGU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad
    (uniformLengths k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (chi : Irr (standardSU F K hquad (rank k a)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a)) chi
    (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)))
  (hmult : characterInnerProduct
    (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((chi : _ → ℂ) ∘ (unitaryUpper F K hquad k a).subtype) = 1)

include hsep hlam hAbove in
theorem unitary_field_lower_of_original_values
    (hr : 2 < Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) b.natAbs)
    (hvalues : ∀ (lam0 : Lˣ) (hs0 : Stable (inverseFrobenius F L) k lam0),
      Irr.LiesAbove
        (CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (uniformLengths k a))
        (VirtualFiberProduct.pullbackIrr (unitaryAmbientEquiv F K hquad k a) chi)
        (SourceUniformUnitaryBetaProjectorR6.originalXi h hb hJordan hGU
          F K L hquad e p ψ k hkp lam0 a ha hs0) →
      ∀ (x : CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad)
        (hx : x ^ k = 1) (hxne : x ≠ 1),
        ∃ δ : ℚ, δ ≠ 0 ∧
          SourceUnitaryStaircaseIsotypicR3.beta F K hquad (uniformLengths k a) p
            (VirtualFiberProduct.pullbackIrr (unitaryAmbientEquiv F K hquad k a) chi)
            (unitary_multiplicity F K hquad k a p chi hmult)
            (CenteredUnitaryScalarElementR5.lowerElement F K hquad (uniformLengths k a)
              (shortest a ha) (fun s => Nat.mul_pos (NeZero.pos k) (Nat.sub_pos_of_lt s.isLt)) x
              (by rw [SourceUniformUnitaryBetaProjectorR6.shortest_length k a ha]; exact hx) p) =
          (((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (uniformLengths k a)
            (shortest a ha) p x hxne).degree : ℚ) * δ : ℚ) *
            SourceUniformSupportFieldR6.unitarySupportWeight F L p ψ k hkp lam0 a ha hs0
              (unitaryUnitsEquiv F L K hquad e x)) :
    cyclotomicField (Nat.gcd k (Nat.card F+1) /
      Nat.gcd (Nat.gcd k (Nat.card F+1)) b.natAbs) ≤
      (unitaryBeta F K hquad k a p chi hmult).field := by
  obtain ⟨lam0, hs0, hnormalized, hpacket⟩ :=
    SourceUniformNormalizationR6.unitary_exists_normalized_packet
      h hb hJordan hGU hsep F K L hquad e p ψ k hkp lam a ha hstable b hlam
  have ha0 : Irr.LiesAbove (toGU F K hquad (rank k a)) chi
      (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam0 a ha hs0)) := by
    change chi ∈ unitaryPacket h hb hJordan hGU F K L hquad e
      (rank k a) (rank_pos ha) p ψ (unitaryScalarLabel F L p ψ k hkp lam0 a ha hs0)
    rw [← hpacket]
    exact hAbove
  let chi0 := VirtualFiberProduct.pullbackIrr (unitaryAmbientEquiv F K hquad k a) chi
  have hmult0 := unitary_multiplicity F K hquad k a p chi hmult
  have hAbove0 : Irr.LiesAbove
      (CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (uniformLengths k a))
      chi0 (SourceUniformUnitaryBetaProjectorR6.originalXi h hb hJordan hGU
        F K L hquad e p ψ k hkp lam0 a ha hs0) := by
    exact (unitary_liesAbove_iff F K hquad k a chi
      (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
        (unitaryScalarLabel F L p ψ k hkp lam0 a ha hs0))).mpr ha0
  obtain ⟨x, hxne, hx, horder⟩ :=
    SourceUniformNontrivialScalarR6.unitary_exists F L p ψ K hquad e k b hr
  let eta0 := CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (uniformLengths k a)
    (shortest a ha) p x hxne
  let beta0 := SourceUnitaryStaircaseIsotypicR3.beta F K hquad (uniformLengths k a) p chi0 hmult0
  let z := CenteredUnitaryScalarElementR5.lowerElement F K hquad (uniformLengths k a)
    (shortest a ha) (fun s => Nat.mul_pos (NeZero.pos k) (Nat.sub_pos_of_lt s.isLt)) x
    (by rw [SourceUniformUnitaryBetaProjectorR6.shortest_length k a ha]; exact hx) p
  obtain ⟨δ, hδ, hvalue⟩ := hvalues lam0 hs0 hAbove0 x hx hxne
  have hlow := SourceUniformSupportFieldR6.unitary_field_lower_of_value
    F L p ψ k hkp lam0 a ha beta0 eta0 z δ hδ b
    (Nat.gcd k (Nat.card F+1)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos k))
    hs0 hnormalized (unitaryUnitsEquiv F L K hquad e x) horder hvalue
  exact hlow.trans (le_of_eq
    (OrdinaryUniformBetaCoordinatesR6.unitary_beta_field F K hquad k a p chi hmult))
end Unitary

end Feit.SourceUniformGeneralBetaFieldNormalizationR6
