import Feit.SourceLinearPublishedUniformConclusionR6
import Feit.ComponentRealizationAssembly
import Feit.TypeASourceTransportR43

/-!
# The actual linear uniform-staircase branch at prescribed outer B

Current type-A proof, uniform k >= 2: the retained published-character
endpoint constructs the full-stabilizer matched witness for the same original
chi. Restrict that witness to the full preimage of the prescribed outer B.
The original scalar parameters k, a, t and r, both lower-field formulas, and
the sharper p = 2 conclusion are retained. No branch realization or source
condition is assumed. The native one-orbit and staircase case assumptions
remain explicit; exhaustion of all type-A cases is a separate obligation.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.TypeALinearUniformSourceR43
open NormalizedLinearSourceCharacterInterfaceR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 OrdinaryUniformTorusLabelR6
open OrdinaryUniformActualLabelsR6 OrdinaryUniformSelectorCoordinatesR6
open SelectorStabilizerGeometryR2 OrdinarySelectorCoordinateTransportR6
open OrdinaryUniformSelectorGeometryR6 SourceLinearMatchedCasesR6

variable
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGLunip : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hKostka : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
  (hsep : LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan
    (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 3≤n) (lam : LinearScalarLabels F L n)
  (rho : Irr ((Matrix (Fin n) (Fin n) F)ˣ))
  (hrho : rho=U.character n (by omega) lam)
  (hstairs : ∀ o, ∃ a, lam.val o=staircase a)
  (c : Lˣ) (hc : c ∈ support (weight L (scalarFrobenius F L) n.factorial n lam))
  (horbit : ∀ x ∈ support (weight L (scalarFrobenius F L) n.factorial n lam),
    c⁻¹*x ∈ stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))
  (hkcard : 2≤Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam)))
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin n) F))
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

include hE2 hrho hstairs hc horbit hkcard hSL hKL hClassical input hsep in
theorem prescribed_source_data :
    ∃ (k : ℕ) (hkpos : 0<k),
      letI : NeZero k := ⟨hkpos.ne'⟩
      ∃ (horder : k=Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam)))
        (a : ℕ) (ha : 0<a) (hkp : k.Coprime p)
        (hstable : Stable (scalarFrobenius F L) k c) (hrank : n=rank k a) (t : ℤ),
        0≤t ∧ t<(k:ℤ) ∧
        (psi c).val^((Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := linearRho h hb hJordan hGL F L (rank k a) (rank_pos ha) p psi
          (linearScalarLabel F L p psi k hkp c a ha hstable)
        let total := SourceUniformLinearMultiplicityOneR6.total_eta_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p psi k hkp c a ha hstable
        let theta := OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
          (Subgroup.subtype (linearUpper F k a)) rho0 (linearEta F k a p) total
        let r := Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs
        letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a)) F) :=
          (hClassical F (rank k a) (by omega)).1
        letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a))) :=
          (hClassical F (rank k a) (by omega)).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (linearUpper F k a) (linearEta F k a p)))
          (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)),
          Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
            rho →
          ∀ B : Subgroup (MulAut (Matrix.SpecialLinearGroup (Fin n) F) ⧸ innerAutomorphisms (Matrix.SpecialLinearGroup (Fin n) F)),
            Group.IsNilpotent B →
            B ≤ chi.realization.automorphismStabilizer.map (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F)) →
          ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F) chi.realization
              (B.comap (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F))),
            P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
            P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p ∧
            (p=2 → chi.field=cyclotomicField r ∧ P.pair.alpha.field=cyclotomicField r) := by
  obtain ⟨k, hkpos, hnative⟩ :=
    SourceLinearPublishedUniformConclusionR6.published_uniform_conclusion
      h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep F L p psi U hE2 n hn lam rho hrho hstairs c hc horbit hkcard hSL hKL hClassical input
  letI : NeZero k := ⟨hkpos.ne'⟩
  obtain ⟨horder, a, ha, hkp, hstable, hrank, t, htzero, htbound, htvalue, hnative⟩ := hnative
  refine ⟨k, hkpos, horder, a, ha, hkp, hstable, hrank, t, htzero, htbound, htvalue, ?_⟩
  dsimp only
  intro hOmega hLower chi hchi B _hnil hB
  obtain ⟨U0, eta0, hselect, _hEta, _hcenter, _hproper, _hbeta, _htrace,
      P, E, _hE, _hEtrace, hJoin, hR, hTwo⟩ := hnative hOmega hLower chi hchi
  let D := B.comap (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F))
  have hD : D ≤ automorphisms chi := by
    intro b hb
    apply (Irr.automorphism_eq_self_iff b chi).mpr
    have hfixed := ((chi.realization.outer_subgroup_le_stabilizer_image_iff B).mp hB) hb
    intro x
    simpa only [Irr.realization_character] using hfixed x
  let Q := P.restrictTo D hD (TypeASourceTransportR43.inner_mem_outer_preimage B)
  have hQField : Q.pair.alpha.field = P.pair.alpha.field :=
    P.pair.restrict_alpha_field (P.fullActionPreimage D)
      (P.normal_le_fullActionPreimage D (TypeASourceTransportR43.inner_mem_outer_preimage B))
  refine ⟨Q, hQField.trans hJoin, hQField.trans hR, ?_⟩
  intro hp
  exact ⟨(hTwo hp).1, hQField.trans (hTwo hp).2⟩

end Feit.TypeALinearUniformSourceR43
