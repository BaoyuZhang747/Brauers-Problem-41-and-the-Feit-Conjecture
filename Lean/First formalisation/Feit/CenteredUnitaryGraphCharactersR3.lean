import Feit.CenteredUnitaryGraphGroupsR3
import Feit.CenteredUnitaryCorrectedCharactersR3

/-! Actual theta and eta invariance for the corrected inverse-transpose
graph automorphism of the original signed finite unitary groups. The proof
uses the derived field/graph identity on actual GU and the fact that its
quadratic Frobenius fixes the base field. No graph-character equation or
abstract independence of graph and field generators is assumed. -/

noncomputable section
namespace Feit.CenteredUnitaryGraphCharactersR3
open CenteredUnitaryGraphGroupsR3 CenteredUnitaryFiltrationR2
open CenteredUnitaryThetaRadicalR3 QuadraticFiniteFieldTraceOneR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem theta_invariant (u : CenteredUnitaryTraceHomR2.second F K hquad lengths) :
    CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths
      (graphFiltration F K hquad lengths 2 (by decide) u) =
        CenteredUnitaryTraceCharacterR3.theta p F K hquad lengths u :=
  CenteredUnitaryCorrectedCharactersR3.theta_invariant F K hquad lengths
    (sigma F K hquad).toRingEquiv p (AlgEquiv.refl : F ≃ₐ[ZMod p] F)
    (fun a => (sigma F K hquad).commutes a) u

theorem eta_invariant (u : upper F K hquad lengths) :
    CenteredUnitaryHeisenbergR3.eta F K hquad lengths p
      (graphFiltration F K hquad lengths 1 (by decide) u) =
        CenteredUnitaryHeisenbergR3.eta F K hquad lengths p u :=
  CenteredUnitaryCorrectedCharactersR3.eta_invariant F K hquad lengths
    (sigma F K hquad).toRingEquiv p (AlgEquiv.refl : F ≃ₐ[ZMod p] F)
    (fun a => (sigma F K hquad).commutes a) u

/-- Literal matrix graph formula and the same original eta, in one
statement; the witness is the already constructed actual automorphism. -/
theorem exists_graph_automorphism_preserving_eta :
    ∃ a : MulAut (upper F K hquad lengths),
      (∀ u, (a u).val = graphConjugator F K hquad lengths *
        MatrixGraphFrobeniusR3.inverseTranspose u.val *
          (graphConjugator F K hquad lengths)⁻¹) ∧
      (∀ u, CenteredUnitaryHeisenbergR3.eta F K hquad lengths p (a u) =
        CenteredUnitaryHeisenbergR3.eta F K hquad lengths p u) := by
  refine ⟨graphFiltration F K hquad lengths 1 (by decide), ?_, ?_⟩
  · intro u
    rw [graphFiltration_val, graphUnits_apply]
  · exact eta_invariant F K hquad lengths p

end Feit.CenteredUnitaryGraphCharactersR3
