import Feit.OrdinarySelectedCyclotomicR6
import Feit.OrdinaryUniformSelectorCoordinatesR6
import Feit.SourceUniformCyclotomicFieldsR6
import Feit.SourceSelectorSubspaceR2

/-! The original uniform canonical constituent and its actual selected beta
have values in Q(zeta_r,zeta_p), conditional on the literal total eta
restriction multiplicity being one and the chosen constituent selecting eta.
The subgroup and eta are the transported actual centered-string objects at
the canonical matrix rank; eta's cyclotomic field is proved, not assumed.
The original lambda, same psi, GU embedding and arbitrary characteristic are
retained. Total multiplicity one is an OPEN manuscript obligation here, never
a new literature input. No source beta value, individual field equality,
selection bijection, matched pair or complete Proposition 6.2 is asserted. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUniformSelectedFieldsR6
open FullGreenCharacterFormulaInputR4 FullGreenFormulaClassificationInputR5
open SourcePacketCriterionR6 OrdinaryUniformActualLabelsR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open NilpotentJordanBasisInputR3 OrdinaryUniformTorusLabelR6 OrdinaryUniformRootCosetR6
open SourceScalarCyclotomicExponentR6 OrdinarySelectedCyclotomicR6
open OrdinaryUniformSelectorCoordinatesR6 SourceUniformCyclotomicPacketR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (scalarFrobenius F L) k lam)

variable (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (t : ℤ) (hlam : (ψ lam).val ^ ((Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (chi : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) F))
  (hAbove : Irr.LiesAbove (Matrix.SpecialLinearGroup.toGL) chi (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)))
  (hselect : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    (chi.realization.representation.character ∘ (linearUpper F k a).subtype) = 1)
  (htotal : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
    ((linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ (Matrix.SpecialLinearGroup.toGL) ∘ (linearUpper F k a).subtype) = 1)

include hsep hk hlam hAbove hselect htotal hSL in
theorem linear_chi_field_le :
    chi.field ≤ cyclotomicField (Nat.gcd k (Nat.card F - 1) /
      Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  let r := Nat.gcd k (Nat.card F - 1) / Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs
  have hr : 0 < r := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F - 1) (NeZero.pos k)) t.natAbs
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have heta : Irr.LiesAbove (linearUpper F k a).subtype (linearEta F k a p) chi := by
    change characterInnerProduct _ ((chi : _ → ℂ) ∘ _) ≠ 0
    have hs : characterInnerProduct (linearEta F k a p : linearUpper F k a → ℂ)
        ((chi : _ → ℂ) ∘ (linearUpper F k a).subtype) = 1 := by
      have hchi : chi.realization.representation.character = (chi : _ → ℂ) :=
        chi.realization_character
      rw [hchi] at hselect
      exact hselect
    rw [hs]
    exact one_ne_zero
  have hetafield : (linearEta F k a p).field ≤ cyclotomicField p := by
    rw [linear_eta_field F k a p hk (by omega)]
  obtain ⟨M, hM, hw⟩ := SourcePacketCyclotomicFieldsR6.psiValue_exists_order L p ψ lam
  apply selected_field_le_of_exponent_criterion
    (Matrix.SpecialLinearGroup.toGL) (linearUpper F k a).subtype
    (linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p ψ
      (linearScalarLabel F L p ψ k hkp lam a ha hstable)) (linearEta F k a p)
    htotal chi hAbove heta hSL (psiValue L p ψ lam) M hM hw r hr ?_
    (cyclotomicField r ⊔ cyclotomicField p)
    (sup_le (cyclotomicField_le_closure hr)
      (cyclotomicField_le_closure (Fact.out : p.Prime).pos))
    (hetafield.trans le_sup_right) le_sup_left
  intro σ u hu
  apply linear_packet_fixed_iff_reduced_dvd h hb hJordan hGL hsep F L p ψ
    k hkp lam a ha hstable hSL σ u t _ hlam
  simpa only [IntermediateField.coe_pow, psiValue_coe] using
    congrArg (fun z : cyclotomicClosure => (z : ℂ)) hu

include hsep hk hlam hAbove htotal hSL in
theorem linear_beta_field_le :
    (SourceSelectorCoverR2.beta chi.realization.representation
      (linearUpper F k a) (linearEta F k a p) hselect).field ≤
      cyclotomicField (Nat.gcd k (Nat.card F - 1) /
        Nat.gcd (Nat.gcd k (Nat.card F - 1)) t.natAbs) ⊔ cyclotomicField p := by
  have hbnd := (SourceSelectorCoverR2.beta_field_bounds chi.realization.representation
    (linearUpper F k a) (linearEta F k a p) hselect).2
  apply hbnd.trans
  apply sup_le
  · have hchi : chi.realization.representation.character = (chi : _ → ℂ) :=
      chi.realization_character
    rw [hchi]
    exact linear_chi_field_le h hb hJordan hGL hsep F L p ψ
      k hkp hk lam a ha hstable hSL t hlam chi hAbove hselect htotal
  · rw [linear_eta_field F k a p hk (by omega)]
    exact le_sup_right
end Linear

section Unitary
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (hkp : k.Coprime p) (hk : 2 ≤ k) (lam : Lˣ)
  (a : ℕ) (ha : 0 < a)
  (hstable : Stable (inverseFrobenius F L) k lam)

local instance : Finite (standardGU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (hSU : BrauerRealisationInput (standardSU F K hquad (rank k a)))
  (t : ℤ) (hlam : (ψ lam).val ^ (-(Nat.card F : ℤ) - 1) = ScalarRootJoinCongruenceR3.primitiveUnit k ^ t)
  (chi : Irr (standardSU F K hquad (rank k a)))
  (hAbove : Irr.LiesAbove (toGU F K hquad (rank k a)) chi (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)))
  (hselect : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    (chi.realization.representation.character ∘ (unitaryUpper F K hquad k a).subtype) = 1)
  (htotal : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) ∘ (toGU F K hquad (rank k a)) ∘ (unitaryUpper F K hquad k a).subtype) = 1)

include hsep hk hlam hAbove hselect htotal hSU in
theorem unitary_chi_field_le :
    chi.field ≤ cyclotomicField (Nat.gcd k (Nat.card F + 1) /
      Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  let r := Nat.gcd k (Nat.card F + 1) / Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs
  have hr : 0 < r := PrimitivePowerValueFieldR3.quotient_gcd_pos
    (Nat.gcd_pos_of_pos_left (Nat.card F + 1) (NeZero.pos k)) t.natAbs
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have heta : Irr.LiesAbove (unitaryUpper F K hquad k a).subtype (unitaryEta F K hquad k a p) chi := by
    change characterInnerProduct _ ((chi : _ → ℂ) ∘ _) ≠ 0
    have hs : characterInnerProduct (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
        ((chi : _ → ℂ) ∘ (unitaryUpper F K hquad k a).subtype) = 1 := by
      have hchi : chi.realization.representation.character = (chi : _ → ℂ) :=
        chi.realization_character
      rw [hchi] at hselect
      exact hselect
    rw [hs]
    exact one_ne_zero
  have hetafield : (unitaryEta F K hquad k a p).field ≤ cyclotomicField p := by
    rw [unitary_eta_field F K hquad k a p hk (by omega)]
  obtain ⟨M, hM, hw⟩ := SourcePacketCyclotomicFieldsR6.psiValue_exists_order L p ψ lam
  apply selected_field_le_of_exponent_criterion
    (toGU F K hquad (rank k a)) (unitaryUpper F K hquad k a).subtype
    (unitaryRho h hb hJordan hGU F K L hquad e (rank k a) (rank_pos ha) p ψ
      (unitaryScalarLabel F L p ψ k hkp lam a ha hstable)) (unitaryEta F K hquad k a p)
    htotal chi hAbove heta hSU (psiValue L p ψ lam) M hM hw r hr ?_
    (cyclotomicField r ⊔ cyclotomicField p)
    (sup_le (cyclotomicField_le_closure hr)
      (cyclotomicField_le_closure (Fact.out : p.Prime).pos))
    (hetafield.trans le_sup_right) le_sup_left
  intro σ u hu
  apply unitary_packet_fixed_iff_reduced_dvd h hb hJordan hGU hsep F K L hquad e p ψ
    k hkp lam a ha hstable σ u t _ hlam hSU
  simpa only [IntermediateField.coe_pow, psiValue_coe] using
    congrArg (fun z : cyclotomicClosure => (z : ℂ)) hu

include hsep hk hlam hAbove htotal hSU in
theorem unitary_beta_field_le :
    (SourceSelectorCoverR2.beta chi.realization.representation
      (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p) hselect).field ≤
      cyclotomicField (Nat.gcd k (Nat.card F + 1) /
        Nat.gcd (Nat.gcd k (Nat.card F + 1)) t.natAbs) ⊔ cyclotomicField p := by
  have hbnd := (SourceSelectorCoverR2.beta_field_bounds chi.realization.representation
    (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p) hselect).2
  apply hbnd.trans
  apply sup_le
  · have hchi : chi.realization.representation.character = (chi : _ → ℂ) :=
      chi.realization_character
    rw [hchi]
    exact unitary_chi_field_le h hb hJordan hGU hsep F K L hquad e p ψ
      k hkp hk lam a ha hstable hSU t hlam chi hAbove hselect htotal
  · rw [unitary_eta_field F K hquad k a p hk (by omega)]
    exact le_sup_right
end Unitary

end Feit.SourceUniformSelectedFieldsR6
