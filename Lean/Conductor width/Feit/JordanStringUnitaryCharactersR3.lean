import Feit.JordanStringHermitianReindexR3
import Feit.CenteredUnitaryHeisenbergR3

/-! Actual unitary theta and eta transport under reordering equal strings.
The descended F-valued trace is identified by injectivity of F → K; no extra
trace K/F and no character-equality premise are introduced. -/

noncomputable section
namespace Feit.JordanStringUnitaryCharactersR3
open CenteredJordanSumR2 JordanStringMatrixReindexR3 JordanStringHermitianReindexR3
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (lengths : S → ℕ) (lengths' : T → ℕ) (e : T ≃ S)
    (hlen : ∀ t, lengths' t = lengths (e t))

abbrev upperEquiv : upper F K hquad lengths' ≃* upper F K hquad lengths :=
  unitaryFiltrationEquiv F K hquad lengths lengths' e hlen 1 (by decide)

theorem normal_mem_iff (u : upper F K hquad lengths') :
    upperEquiv F K hquad lengths lengths' e hlen u ∈ normal F K hquad lengths ↔
      u ∈ normal F K hquad lengths' :=
  filtration_mem_iff F K hquad lengths lengths' e hlen 2 (by decide) u.val

def normalEquiv : normal F K hquad lengths' ≃* normal F K hquad lengths :=
  FiniteHeisenbergIsomorphismR3.restriction _ _ (upperEquiv F K hquad lengths lengths' e hlen)
    (normal_mem_iff F K hquad lengths lengths' e hlen)

theorem normalTraceHom_transport (v : normal F K hquad lengths') :
    normalTraceHom F K hquad lengths (normalEquiv F K hquad lengths lengths' e hlen v) =
      normalTraceHom F K hquad lengths' v := by
  apply Multiplicative.toAdd.injective
  apply (algebraMap F K).injective
  rw [algebraMap_normalTraceHom, algebraMap_normalTraceHom]
  exact trace_shift_sub_one K lengths lengths' e hlen v.val.val

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem theta_transport (v : normal F K hquad lengths') :
    theta F K hquad lengths p (normalEquiv F K hquad lengths lengths' e hlen v) =
      theta F K hquad lengths' p v := by
  change FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F
      (normalTraceHom F K hquad lengths (normalEquiv F K hquad lengths lengths' e hlen v)) =
    FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F (normalTraceHom F K hquad lengths' v)
  rw [normalTraceHom_transport]

theorem eta_transport (u : upper F K hquad lengths') :
    eta F K hquad lengths p (upperEquiv F K hquad lengths lengths' e hlen u) =
      eta F K hquad lengths' p u :=
  FiniteHeisenbergIsomorphismR3.compatible_characters_apply
    (normal F K hquad lengths') (normal F K hquad lengths)
    (upperEquiv F K hquad lengths lengths' e hlen)
    (normal_mem_iff F K hquad lengths lengths' e hlen)
    (theta F K hquad lengths' p) (theta F K hquad lengths p)
    (theta_transport F K hquad lengths lengths' e hlen p)
    (theta_invariant F K hquad lengths' p) (commutator_mem_normal F K hquad lengths')
    (theta_radical F K hquad lengths' p)
    (theta_invariant F K hquad lengths p) (commutator_mem_normal F K hquad lengths)
    (theta_radical F K hquad lengths p) u

end Feit.JordanStringUnitaryCharactersR3
