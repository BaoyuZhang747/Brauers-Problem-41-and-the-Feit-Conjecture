import Feit.OddDOriginalProjectorLineR59
import Feit.OrdinarySelectedPairInertiaR6

/-! Small native compositions for the original y=0 SAME-character caller.
The caller must supply these hypotheses from its single canonical-beta choice
and actual regular-times-pair factorization. Neither factor is assumed to fix
the character, and the pair factor need not act on the ambient rho. These
lemmas do not replace the regular factor by an element of N. -/
noncomputable section
set_option Elab.async false
open scoped Classical
namespace Feit.OddDOriginalY0CharacterFixedFactorsR69
open IsotypicStabilizerTraceR2

/-- The reverse implication needed by the actual one-dimensional projector:
degree one and a line force the literal restriction pairing to be one. -/
theorem pairing_one_of_line
    {A V : Type} [Group A] [Finite A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : Representation ℂ A V) (U : Subgroup A) (theta : Irr U)
    (hdegree : theta.degree = 1)
    (hline : Module.finrank ℂ (space R U theta) = 1) :
    characterInnerProduct (theta : U → ℂ) (R.character ∘ U.subtype) = 1 := by
  letI : Fintype U := Fintype.ofFinite U
  have ht := trace_eq_projector_trace R U theta 1
  simp only [Representation.char_one, map_one, ← Module.End.mul_eq_comp, one_mul] at ht
  have hp := IsotypicCharacterProjectorR2.trace_operator
    theta.realization.representation (R.comp U.subtype)
  have hthetaCharacter : theta.realization.representation.character = (theta : U → ℂ) :=
    theta.realization_character
  rw [hthetaCharacter, Irr.apply_one, hdegree, Nat.cast_one, one_mul] at hp
  change (Module.finrank ℂ (space R U theta) : ℂ) =
    LinearMap.trace ℂ V (projector R U theta) at ht
  change LinearMap.trace ℂ V (projector R U theta) =
    characterInnerProduct (theta : U → ℂ) (R.character ∘ U.subtype) at hp
  rw [hline, Nat.cast_one] at ht
  exact (ht.trans hp).symm

/-- A character-fixed automorphism, factored by the actual regular envelope
and literal pair stabilizer, has both factors character-fixed. The ambient
rho packet and its single positive projector identify the pair translate. -/
theorem character_fixed_factors
    {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (rho : Irr G) (chi : Irr N)
    (hchi : Irr.LiesAbove N.subtype chi rho)
    (U : Subgroup N) (theta : Irr U) (hdegree : theta.degree = 1)
    (hrhoLine : Module.finrank ℂ
      (space (rho.realization.representation.comp N.subtype) U theta) = 1)
    (hchiLine : Module.finrank ℂ (space chi.realization.representation U theta) = 1)
    (alpha : MulAut N) (hAlpha : Irr.automorphism alpha chi = chi)
    (aReg : G) (bPair : EmbeddedPairAutomorphismsR3.pairStabilizer U theta)
    (hfactor : alpha = MulAut.conjNormal aReg * (bPair : MulAut N)) :
    Irr.automorphism (MulAut.conjNormal aReg) chi = chi ∧
    Irr.automorphism (bPair : MulAut N) chi = chi := by
  have hmove : Irr.automorphism (bPair : MulAut N) chi =
      Irr.automorphism (MulAut.conjNormal aReg⁻¹) chi := by
    have h := congrArg (Irr.automorphism (MulAut.conjNormal aReg⁻¹)) hAlpha
    rw [hfactor, ← Irr.automorphism_mul] at h
    simpa only [map_inv, inv_mul_cancel_left] using h
  have hbelongs : Irr.LiesAbove N.subtype
      (Irr.automorphism (bPair : MulAut N) chi) rho := by
    change characterInnerProduct (Irr.automorphism (bPair : MulAut N) chi : N → ℂ)
      ((rho : G → ℂ) ∘ N.subtype) ≠ 0
    rw [hmove, OrdinaryCliffordOrbitR3.pairing_conjugate]
    exact hchi
  have hmult : characterInnerProduct (theta : U → ℂ)
      ((chi : N → ℂ) ∘ U.subtype) = 1 := by
    have hchiCharacter : chi.realization.representation.character = (chi : N → ℂ) :=
      chi.realization_character
    simpa only [hchiCharacter] using
      pairing_one_of_line chi.realization.representation U theta hdegree hchiLine
  have hmultB : characterInnerProduct (theta : U → ℂ)
      ((Irr.automorphism (bPair : MulAut N) chi : N → ℂ) ∘ U.subtype) = 1 :=
    (OrdinarySelectedPairInertiaR6.pairing_automorphism U theta chi
      (bPair : MulAut N) bPair.property).trans hmult
  have hlineB : Module.finrank ℂ
      (space (Irr.automorphism (bPair : MulAut N) chi).realization.representation
        U theta) = 1 := by
    have hpairCharacter :
        (Irr.automorphism (bPair : MulAut N) chi).realization.representation.character =
          (Irr.automorphism (bPair : MulAut N) chi : N → ℂ) :=
      (Irr.automorphism (bPair : MulAut N) chi).realization_character
    have h := finrank_space
      (Irr.automorphism (bPair : MulAut N) chi).realization.representation U theta
      (by simpa only [hpairCharacter] using hmultB)
    exact h.trans hdegree
  obtain ⟨xi, _, _, hunique⟩ :=
    OddDOriginalProjectorLineR59.exists_unique_projector_line N.subtype rho U theta hrhoLine
  have hPair : Irr.automorphism (bPair : MulAut N) chi = chi :=
    (hunique _ hbelongs (by rw [hlineB]; exact Nat.zero_lt_one)).trans
      (hunique _ hchi (by rw [hchiLine]; exact Nat.zero_lt_one)).symm
  refine ⟨?_, hPair⟩
  simpa only [hfactor, Irr.automorphism_mul, hPair] using hAlpha

end Feit.OddDOriginalY0CharacterFixedFactorsR69
