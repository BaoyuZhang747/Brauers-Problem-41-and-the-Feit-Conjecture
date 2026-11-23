import Feit.OrdinaryUnequalBetaCoordinatesR6
import Feit.SourceUnequalSupportFieldR6
import Feit.SourceUniformNontrivialScalarR6
import Feit.SourceUnequalNormalizationR6

/-! Conditional unequal downstream field normalization for the same original selected
beta. The literal original beta-value family is an explicit OPEN hypothesis.
It is not a published input or a completed manuscript conclusion. The final
source consumer must discharge it from the actual beta-value calculation.
Source normalization keeps the same canonical chi through exact packet equality;
the raw beta is its actual coordinate pullback, with the same psi and e.
Only the larger-colour support scalar of degree mass k is used. The original
odd-q condition derives coprimality for 2*k, and k=1 is allowed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.SourceUnequalGeneralBetaFieldNormalizationR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 SourcePacketTwoColourR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open OrdinaryUnequalSelectorCoordinatesR6 OrdinaryUnequalBetaCoordinatesR6
open OrdinaryUnitarySupplementCoordinatesR6 DeterminantScalarTorusR5
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open OrdinaryUnequalLengthsR6 SourceUniformAllocationShapesR6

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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F)) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbpos : 0<b) (hab : b<a) (hstable : Stable (scalarFrobenius F L) k lam)
  (t : ℤ)
  (hlam : (ψ lam).val ^ ((Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)


variable (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) F))
  (hAbove : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
    (linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p ψ
      (linearScalarLabel F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hstable)))
  (hmult : characterInnerProduct (linearEta F k a b hab p : linearUpper F k a b hab → ℂ)
    ((chi : _ → ℂ) ∘ (linearUpper F k a b hab).subtype) = 1)

include hsep hlam hAbove in
theorem linear_field_lower_of_original_values
    (hr : 2 < Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs)
    (hvalues : ∀ (lam0 : Lˣ) (hs0 : Stable (scalarFrobenius F L) k lam0),
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL
        (VirtualFiberProduct.pullbackIrr (linearEquiv F k a b hab) chi)
        (SourceUnequalLinearBetaProjectorR6.originalXi h hb hJordan hGL
          F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam0 a b ha hbpos hab hs0) →
      ∀ (x : Fˣ) (hx : x ^ k = 1) (hxne : x ≠ 1),
        ∃ δ : ℚ, δ ≠ 0 ∧
          SourceLinearStaircaseIsotypicR3.beta F (lengths k a b) p
            (VirtualFiberProduct.pullbackIrr (linearEquiv F k a b hab) chi)
            (linear_multiplicity F k a b hab p chi hmult)
            (CenteredLinearScalarElementR5.lowerElement F (lengths k a b)
              (shortest a ha) p x
              (by rw [SourceUnequalLinearBetaProjectorR6.shortest_length k a b ha hab]; exact hx)) =
          (((CenteredScalarCentralizerHeisenbergR6.etaH F (lengths k a b)
            (shortest a ha) p x hxne).degree : ℚ) * δ : ℚ) *
            SourceUnequalActualScalarR6.linearWeight F L p ψ k hkp hq lam0 a b ha hbpos hs0
              (linearUnitsEquiv F L x)) :
    cyclotomicField (Nat.gcd k (Nat.card F-1) /
      Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs) ≤
      (linearBeta F k a b hab p chi hmult).field := by
  obtain ⟨lam0, hs0, hnormalized, hpacket⟩ :=
    SourceUnequalNormalizationR6.linear_exists_normalized_packet
      h hb hJordan hGL hsep F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos (Nat.ne_of_gt hab) hstable t hlam
  have ha0 : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
      (linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p ψ
        (linearScalarLabel F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam0 a b ha hbpos hs0)) := by
    change chi ∈ linearPacket h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p ψ
      (linearScalarLabel F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam0 a b ha hbpos hs0)
    rw [← hpacket]
    exact hAbove
  let chi0 := VirtualFiberProduct.pullbackIrr (linearEquiv F k a b hab) chi
  have hmult0 := linear_multiplicity F k a b hab p chi hmult
  have hAbove0 : Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi0
      (SourceUnequalLinearBetaProjectorR6.originalXi h hb hJordan hGL
        F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam0 a b ha hbpos hab hs0) := by
    exact (linear_liesAbove_iff F k a b hab chi
      (linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p ψ
        (linearScalarLabel F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam0 a b ha hbpos hs0))).mpr ha0
  obtain ⟨x, hxne, hx, horder⟩ :=
    SourceUniformNontrivialScalarR6.linear_exists F L p ψ k t hr
  let eta0 := CenteredScalarCentralizerHeisenbergR6.etaH F (lengths k a b)
    (shortest a ha) p x hxne
  let beta0 := SourceLinearStaircaseIsotypicR3.beta F (lengths k a b) p chi0 hmult0
  let z := CenteredLinearScalarElementR5.lowerElement F (lengths k a b)
    (shortest a ha) p x
    (by rw [SourceUnequalLinearBetaProjectorR6.shortest_length k a b ha hab]; exact hx)
  obtain ⟨δ, hδ, hvalue⟩ := hvalues lam0 hs0 hAbove0 x hx hxne
  have hlow := SourceUnequalSupportFieldR6.linear_field_lower_of_value
    F L p ψ k hkp hq lam0 a b ha hbpos hab beta0 eta0 z δ hδ t
    (Nat.gcd k (Nat.card F-1)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos k))
    hs0 hnormalized (linearUnitsEquiv F L x) horder hvalue
  exact hlow.trans (le_of_eq
    (OrdinaryUnequalBetaCoordinatesR6.linear_beta_field F k a b hab p chi hmult))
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
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hq : Odd (Nat.card F)) (lam : Lˣ)
  (a b : ℕ) (ha : 0 < a) (hbpos : 0<b) (hab : b<a) (hstable : Stable (inverseFrobenius F L) k lam)
  (t : ℤ)
  (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ)-1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)


local instance : Finite (standardGU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad
    (lengths k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (chi : Irr (standardSU F K hquad (rank k a b)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a b)) chi
    (unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p ψ
      (unitaryScalarLabel F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos hstable)))
  (hmult : characterInnerProduct
    (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    ((chi : _ → ℂ) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)

include hsep hlam hAbove in
theorem unitary_field_lower_of_original_values
    (hr : 2 < Nat.gcd k (Nat.card F+1) / Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs)
    (hvalues : ∀ (lam0 : Lˣ) (hs0 : Stable (inverseFrobenius F L) k lam0),
      Irr.LiesAbove
        (CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (lengths k a b))
        (VirtualFiberProduct.pullbackIrr (unequalAmbientEquiv F K hquad k a b hab) chi)
        (SourceUnequalUnitaryBetaProjectorR6.originalXi h hb hJordan hGU
          F K L hquad e p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam0 a b ha hbpos hab hs0) →
      ∀ (x : CenteredUnitaryScalarCentralizerR3.normOneUnits F K hquad)
        (hx : x ^ k = 1) (hxne : x ≠ 1),
        ∃ δ : ℚ, δ ≠ 0 ∧
          SourceUnitaryStaircaseIsotypicR3.beta F K hquad (lengths k a b) p
            (VirtualFiberProduct.pullbackIrr (unequalAmbientEquiv F K hquad k a b hab) chi)
            (unitary_multiplicity F K hquad k a b hab p chi hmult)
            (CenteredUnitaryScalarElementR5.lowerElement F K hquad (lengths k a b)
              (shortest a ha) (lengths_pos k a b (NeZero.pos k)) x
              (by rw [SourceUnequalUnitaryBetaProjectorR6.shortest_length k a b ha hab]; exact hx) p) =
          (((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (lengths k a b)
            (shortest a ha) p x hxne).degree : ℚ) * δ : ℚ) *
            SourceUnequalActualScalarR6.unitaryWeight F L p ψ k hkp hq lam0 a b ha hbpos hs0
              (unitaryUnitsEquiv F L K hquad e x)) :
    cyclotomicField (Nat.gcd k (Nat.card F+1) /
      Nat.gcd (Nat.gcd k (Nat.card F+1)) t.natAbs) ≤
      (unitaryBeta F K hquad k a b hab p chi hmult).field := by
  obtain ⟨lam0, hs0, hnormalized, hpacket⟩ :=
    SourceUnequalNormalizationR6.unitary_exists_normalized_packet
      h hb hJordan hGU hsep F K L hquad e p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam a b ha hbpos (Nat.ne_of_gt hab) hstable t hlam
  have ha0 : Irr.LiesAbove (toGU F K hquad (rank k a b)) chi
      (unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p ψ
        (unitaryScalarLabel F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam0 a b ha hbpos hs0)) := by
    change chi ∈ unitaryPacket h hb hJordan hGU F K L hquad e
      (rank k a b) (rank_pos ha hbpos) p ψ (unitaryScalarLabel F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam0 a b ha hbpos hs0)
    rw [← hpacket]
    exact hAbove
  let chi0 := VirtualFiberProduct.pullbackIrr (unequalAmbientEquiv F K hquad k a b hab) chi
  have hmult0 := unitary_multiplicity F K hquad k a b hab p chi hmult
  have hAbove0 : Irr.LiesAbove
      (CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (lengths k a b))
      chi0 (SourceUnequalUnitaryBetaProjectorR6.originalXi h hb hJordan hGU
        F K L hquad e p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam0 a b ha hbpos hab hs0) := by
    exact (unitary_liesAbove_iff F K hquad k a b hab chi
      (unitaryRho h hb hJordan hGU F K L hquad e (rank k a b) (rank_pos ha hbpos) p ψ
        (unitaryScalarLabel F L p ψ k (SourceUnequalFieldParametersR6.two_mul_coprime F hq L p k hkp) lam0 a b ha hbpos hs0))).mpr ha0
  obtain ⟨x, hxne, hx, horder⟩ :=
    SourceUniformNontrivialScalarR6.unitary_exists F L p ψ K hquad e k t hr
  let eta0 := CenteredUnitaryScalarHeisenbergR6.etaH F K hquad (lengths k a b)
    (shortest a ha) p x hxne
  let beta0 := SourceUnitaryStaircaseIsotypicR3.beta F K hquad (lengths k a b) p chi0 hmult0
  let z := CenteredUnitaryScalarElementR5.lowerElement F K hquad (lengths k a b)
    (shortest a ha) (lengths_pos k a b (NeZero.pos k)) x
    (by rw [SourceUnequalUnitaryBetaProjectorR6.shortest_length k a b ha hab]; exact hx) p
  obtain ⟨δ, hδ, hvalue⟩ := hvalues lam0 hs0 hAbove0 x hx hxne
  have hlow := SourceUnequalSupportFieldR6.unitary_field_lower_of_value
    F L p ψ k hkp hq lam0 a b ha hbpos hab beta0 eta0 z δ hδ t
    (Nat.gcd k (Nat.card F+1)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos k))
    hs0 hnormalized (unitaryUnitsEquiv F L K hquad e x) horder hvalue
  exact hlow.trans (le_of_eq
    (OrdinaryUnequalBetaCoordinatesR6.unitary_beta_field F K hquad k a b hab p chi hmult))
end Unitary

end Feit.SourceUnequalGeneralBetaFieldNormalizationR6
