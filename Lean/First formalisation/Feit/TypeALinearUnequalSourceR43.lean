import Feit.SourceLinearPublishedUnequalConclusionR6
import Feit.ComponentRealizationAssembly
import Feit.TypeASourceTransportR43

/-!
# The actual linear unequal-staircase branch at prescribed outer B

The retained native endpoint derives the actual two-colour parameters and
constructs the full-stabilizer matched witness for the same original chi.
Its restriction to the prescribed outer B retains both exact lower-field
formulas. Odd q, distinct staircase sizes and the scalar phase are conclusions
of that native theorem. Actual fixed-coset geometry and the published inputs
remain explicit, while no branch realization or desired field is assumed.
-/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Feit.TypeALinearUnequalSourceR43
open NormalizedLinearSourceCharacterInterfaceR6
open FullGreenFormulaClassificationInputR5 SourcePacketCriterionR6
open ActualSourceScalarLabelsR5 FiniteMatrixPrimaryOrbitsR3
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6
open WeightedScalarStabilizerR6 ScalarGraphFixedCosetsR6
open StaircaseYoungDiagramsR2 OrdinaryUniformRootCosetR6 FiniteSourceTwoColourTorusR6
open SourcePacketTwoColourR6 OrdinaryUnequalSelectorCoordinatesR6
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
  (z c d : Lˣ)
  (hc : c ∈ support (weight L (scalarFrobenius F L) n.factorial n lam))
  (hd : d ∈ support (weight L (scalarFrobenius F L) n.factorial n lam))
  (hne : c⁻¹*d ∉ stabilizer (weight L (scalarFrobenius F L) n.factorial n lam))
  (hgraph : ∀ x ∈ support (weight L (scalarFrobenius F L) n.factorial n lam),
    graphFixed (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam)) z x)
  (hSL : BrauerRealisationInput (Matrix.SpecialLinearGroup (Fin n) F))
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  (hClassical : FiniteClassicalQuasisimplicityInputR6.LinearQuasisimplicityInput)
  (input : ComplementConjugacyInputR3.PublishedInput)

include hE2 hrho hstairs hc hd hne hgraph hSL hKL hClassical input hsep in
theorem prescribed_source_data :
    ∃ (k : ℕ) (hkpos : 0<k),
      letI : NeZero k := ⟨hkpos.ne'⟩
      ∃ (horder : k=Nat.card (stabilizer (weight L (scalarFrobenius F L) n.factorial n lam)))
        (c0 : Lˣ) (a b : ℕ) (ha : 0<a) (hbpos : 0<b) (hab : b<a)
        (h2kp : (2*k).Coprime p)
        (hstable : Stable (scalarFrobenius F L) k c0) (hrank : n=rank k a b) (t : ℤ),
        Odd (Nat.card F) ∧ 0≤t ∧ t<(k:ℤ) ∧
        (psi c0).val^((Nat.card F:ℤ)-1)=ScalarRootJoinCongruenceR3.primitiveUnit k^t ∧
        let rho0 := linearRho h hb hJordan hGL F L (rank k a b) (rank_pos ha hbpos) p psi
          (linearScalarLabel F L p psi k h2kp c0 a b ha hbpos hstable)
        let total := SourceUnequalLinearMultiplicityOneR6.total_eta_multiplicity_one
          h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka F L p psi k h2kp c0 a b ha hbpos hab hstable
        let theta := OrdinarySelectedCharacterR6.selected Matrix.SpecialLinearGroup.toGL
          (Subgroup.subtype (linearUpper F k a b hab)) rho0 (linearEta F k a b hab p) total
        let r := Nat.gcd k (Nat.card F-1) / Nat.gcd (Nat.gcd k (Nat.card F-1)) t.natAbs
        letI : Group.IsPerfect (Matrix.SpecialLinearGroup (Fin (rank k a b)) F) :=
          (hClassical F (rank k a b) (by omega)).1
        letI : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin (rank k a b))) :=
          (hClassical F (rank k a b) (by omega)).2
        ∀ (hOmega : BrauerRealisationInput (cover theta))
          (hLower : BrauerRealisationInput (coverLower theta (linearUpper F k a b hab) (linearEta F k a b hab p)))
          (chi : Irr (Matrix.SpecialLinearGroup (Fin n) F)),
          Irr.LiesAbove Matrix.SpecialLinearGroup.toGL chi
            rho →
          ∀ B : Subgroup (MulAut (Matrix.SpecialLinearGroup (Fin n) F) ⧸ innerAutomorphisms (Matrix.SpecialLinearGroup (Fin n) F)),
            Group.IsNilpotent B →
            B ≤ chi.realization.automorphismStabilizer.map (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F)) →
          ∃ P : CyclotomicMatchedPairRealization (Matrix.SpecialLinearGroup (Fin n) F) chi.realization
              (B.comap (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F))),
            P.pair.alpha.field=chi.field ⊔ cyclotomicField p ∧
            P.pair.alpha.field=cyclotomicField r ⊔ cyclotomicField p := by
  obtain ⟨k, hkpos, hnative⟩ :=
    SourceLinearPublishedUnequalConclusionR6.published_unequal_conclusion
      h hb ht hs hdual homega hmon hJordan hGL hGLunip hKostka hsep F L p psi U hE2 n hn lam rho hrho hstairs z c d hc hd hne hgraph hSL hKL hClassical input
  letI : NeZero k := ⟨hkpos.ne'⟩
  obtain ⟨horder, c0, a, b, ha, hbpos, hab, h2kp, hstable, hrank, t,
      hodd, htzero, htbound, htvalue, hnative⟩ := hnative
  refine ⟨k, hkpos, horder, c0, a, b, ha, hbpos, hab, h2kp, hstable, hrank,
    t, hodd, htzero, htbound, htvalue, ?_⟩
  dsimp only
  intro hOmega hLower chi hchi B _hnil hB
  obtain ⟨U0, eta0, hselect, _hEta, _hcenter, _hproper, _hbeta, _htrace,
      P, E, _hE, _hEtrace, hJoin, hR⟩ := hnative hOmega hLower chi hchi
  let D := B.comap (outerAutomorphismMap (Matrix.SpecialLinearGroup (Fin n) F))
  have hD : D ≤ automorphisms chi := by
    intro x hx
    apply (Irr.automorphism_eq_self_iff x chi).mpr
    have hfixed := ((chi.realization.outer_subgroup_le_stabilizer_image_iff B).mp hB) hx
    intro y
    simpa only [Irr.realization_character] using hfixed y
  let Q := P.restrictTo D hD (TypeASourceTransportR43.inner_mem_outer_preimage B)
  have hQField : Q.pair.alpha.field = P.pair.alpha.field :=
    P.pair.restrict_alpha_field (P.fullActionPreimage D)
      (P.normal_le_fullActionPreimage D (TypeASourceTransportR43.inner_mem_outer_preimage B))
  exact ⟨Q, hQField.trans hJoin, hQField.trans hR⟩

end Feit.TypeALinearUnequalSourceR43
