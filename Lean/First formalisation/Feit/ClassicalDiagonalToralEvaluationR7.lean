import Feit.ClassicalDiagonalTorusCoordinatesR7
import Feit.ClassicalToralDualityEvaluationInterfaceR7
import Feit.SourceTorusCycleProductPairingR7

/-! Actual diagonal-torus character evaluation under the fixed intrinsic DM
interpretation, registered in resume7-toral-duality-evaluation-input-registration
(fa74a65a). Common roots, exponents, primal coordinates and all cycle points
are constructed. The generic actual dual-coordinate square remains explicit;
original source consumers discharge it from their reversed dual matrices.
No toral DL-column or Green-series identification is asserted. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ClassicalDiagonalToralEvaluationR7
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDiagonalTorusR7
open ClassicalToralDualityEvaluationInterfaceR7 SourceTorusExponentCoordinatesR7
open SourcePermutationCyclePairingR7 BoundedPermutationOrbitsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p ψ)
  (hEval : ToralDualityEvaluationInput F L p ψ U)
  (D : BlockDatum F L) (lower : Bool)
  (φ : MulAut Lˣ) (hφ : ∀ x, φ x = x ^ signedCard F D.graph)
  (hQ : ((signedCard F D.graph : ℤ) : L) = 0)

local instance orbitFintype : Fintype (Orbits D.permutation) := Fintype.ofFinite _

include hEval in
theorem exists_cycle_evaluation (h : ℕ) (hh : 0 < h) (hp : h.Coprime p)
    (s : Fin D.n → rootsOfUnity h L)
    (hs : ∀ i, (s (D.permutation i)).val ^ signedCard F D.graph = (s i).val)
    (σ : dualTorusPoints F L D lower (diagonalPair F L D lower))
    (hσ : σ.val.val = ProjGenLinGroup.mk
      (ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) (fun i => (s i).val)))
    (t : torusPoints F L D lower (diagonalPair F L D lower)) :
    ∃ u : Fin D.n → Lˣ,
      t.val.val = ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u ∧
      (∏ i, u i) = 1 ∧
      ∃ hu : ∀ i, u (D.permutation i) = u i ^ signedCard F D.graph,
      U.dualCharacter D lower (diagonalPair F L D lower) σ t =
        ∏ o : Orbits D.permutation, SourceScalarTorusPairingR4.pairing L p
          (SourceFiniteFieldConventionR5.torsionConvention F L p ψ)
          φ (signedCard F D.graph) hφ hQ (Function.minimalPeriod D.permutation o.out)
          (FinitePermutationCycleProductR7.minimalPeriod_pos (Fin D.n) D.permutation o)
          (dualPoint (Fin D.n) D.permutation (signedCard F D.graph) L φ hφ
            (fun i => (s i).val) hs (Function.minimalPeriod D.permutation o.out)
            o.out Function.iterate_minimalPeriod)
          (primalPoint (Fin D.n) D.permutation (signedCard F D.graph) L φ hφ
            u hu (Function.minimalPeriod D.permutation o.out)
            o.out Function.iterate_minimalPeriod) := by
  obtain ⟨u, htu, hprod, hu⟩ :=
    ClassicalDiagonalTorusCoordinatesR7.exists_primal_coordinates L F D lower t
  let ξ := positiveRoot F L p ψ h hh hp
  let a : Fin D.n → ℤ := fun i => exponent F L p ψ h hh hp (s i)
  let b : Fin D.n → ℤ :=
    latticeCoefficient F L p ψ h hh hp (Fin D.n) D.permutation (signedCard F D.graph) s
  have hlattice : ∀ i, signedCard F D.graph *
      a ((diagonalPair F L D lower).permutation i) - a i = (h : ℤ) * b i + 0 := by
    intro i
    simpa only [a, b, add_zero, diagonalPair] using
      lattice_relation F L p ψ h hh hp (Fin D.n) D.permutation
        (signedCard F D.graph) s hs i
  have hfun : (fun i => (s i).val) = (fun i => ξ.val ^ a i) := by
    funext i
    exact (exponent_value F L p ψ h hh hp (s i)).symm
  have hσroot : σ.val.val = ProjGenLinGroup.mk
      ((diagonalPair F L D lower).dualConjugator *
        ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) (fun i => ξ.val ^ a i) *
          (diagonalPair F L D lower).dualConjugator⁻¹) := by
    simpa only [diagonalPair, one_mul, inv_one, mul_one, hfun] using hσ
  have htroot : t.val.val = (diagonalPair F L D lower).primalConjugator *
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u *
        (diagonalPair F L D lower).primalConjugator⁻¹ := by
    simpa only [diagonalPair, one_mul, inv_one, mul_one] using htu
  have hc := hEval D lower (diagonalPair F L D lower) h ξ.val a b 0 u σ t hh hp
    (positiveRoot_psi F L p ψ h hh hp) hlattice hσroot htroot hprod
  refine ⟨u, htu, hprod, hu, hc.trans ?_⟩
  exact (SourceTorusCycleProductPairingR7.pairing_product (Fin D.n) D.permutation
    (signedCard F D.graph) F L p ψ φ hφ hQ h hh hp s hs u hu).symm

end Feit.ClassicalDiagonalToralEvaluationR7
