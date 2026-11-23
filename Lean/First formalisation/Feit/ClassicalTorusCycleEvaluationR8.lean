import Feit.ClassicalTorusCoordinatesR8
import Feit.ClassicalToralDualityEvaluationInterfaceR7
import Feit.SourceTorusCycleProductPairingR7

/-! Evaluation of the registered intrinsic toral character for an actual
possibly non-diagonal TorusPair. Primal coordinates, determinant one and
cycle fixedness are derived. The generic dual-coordinate square is explicit;
no toral DL-column or original Green-series comparison is supplied. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ClassicalTorusCycleEvaluationR8
open Matrix ClassicalBlockRationalDLInterfaceR7
open ClassicalToralDualityEvaluationInterfaceR7 SourceTorusExponentCoordinatesR7
open SourcePermutationCyclePairingR7 BoundedPermutationOrbitsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p ψ)
  (hEval : ToralDualityEvaluationInput F L p ψ U)
  (D : BlockDatum F L) (lower : Bool) (T : TorusPair F L D lower)
  (φ : MulAut Lˣ) (hφ : ∀ x, φ x = x ^ signedCard F D.graph)
  (hQ : ((signedCard F D.graph : ℤ) : L) = 0)

local instance orbitFintype : Fintype (Orbits T.permutation) := Fintype.ofFinite _

include hEval in
theorem exists_cycle_evaluation (h : ℕ) (hh : 0 < h) (hp : h.Coprime p)
    (s : Fin D.n → rootsOfUnity h L)
    (hs : ∀ i, (s (T.permutation i)).val ^ signedCard F D.graph = (s i).val)
    (σ : dualTorusPoints F L D lower T)
    (hσ : σ.val.val = ProjGenLinGroup.mk
      (T.dualConjugator * ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n)
        (fun i => (s i).val) * T.dualConjugator⁻¹))
    (t : torusPoints F L D lower T) :
    ∃ u : Fin D.n → Lˣ,
      t.val.val = T.primalConjugator * ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u *
        T.primalConjugator⁻¹ ∧
      (∏ i, u i) = 1 ∧
      ∃ hu : ∀ i, u (T.permutation i) = u i ^ signedCard F D.graph,
      U.dualCharacter D lower T σ t =
        ∏ o : Orbits T.permutation, SourceScalarTorusPairingR4.pairing L p
          (SourceFiniteFieldConventionR5.torsionConvention F L p ψ)
          φ (signedCard F D.graph) hφ hQ (Function.minimalPeriod T.permutation o.out)
          (FinitePermutationCycleProductR7.minimalPeriod_pos (Fin D.n) T.permutation o)
          (dualPoint (Fin D.n) T.permutation (signedCard F D.graph) L φ hφ
            (fun i => (s i).val) hs (Function.minimalPeriod T.permutation o.out)
            o.out Function.iterate_minimalPeriod)
          (primalPoint (Fin D.n) T.permutation (signedCard F D.graph) L φ hφ
            u hu (Function.minimalPeriod T.permutation o.out)
            o.out Function.iterate_minimalPeriod) := by
  obtain ⟨u, htu, hprod, hu⟩ :=
    ClassicalTorusCoordinatesR8.exists_primal_coordinates F L D lower T t
  let ξ := positiveRoot F L p ψ h hh hp
  let a : Fin D.n → ℤ := fun i => exponent F L p ψ h hh hp (s i)
  let b : Fin D.n → ℤ :=
    latticeCoefficient F L p ψ h hh hp (Fin D.n) T.permutation (signedCard F D.graph) s
  have hlattice : ∀ i, signedCard F D.graph * a (T.permutation i) - a i =
      (h : ℤ) * b i + 0 := by
    intro i
    simpa only [a, b, add_zero] using
      lattice_relation F L p ψ h hh hp (Fin D.n) T.permutation
        (signedCard F D.graph) s hs i
  have hfun : (fun i => (s i).val) = (fun i => ξ.val ^ a i) := by
    funext i
    exact (exponent_value F L p ψ h hh hp (s i)).symm
  have hσroot : σ.val.val = ProjGenLinGroup.mk
      (T.dualConjugator * ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n)
        (fun i => ξ.val ^ a i) * T.dualConjugator⁻¹) := by
    simpa only [hfun] using hσ
  have hc := hEval D lower T h ξ.val a b 0 u σ t hh hp
    (positiveRoot_psi F L p ψ h hh hp) hlattice hσroot htu hprod
  refine ⟨u, htu, hprod, hu, hc.trans ?_⟩
  exact (SourceTorusCycleProductPairingR7.pairing_product (Fin D.n) T.permutation
    (signedCard F D.graph) F L p ψ φ hφ hQ h hh hp s hs u hu).symm

end Feit.ClassicalTorusCycleEvaluationR8
