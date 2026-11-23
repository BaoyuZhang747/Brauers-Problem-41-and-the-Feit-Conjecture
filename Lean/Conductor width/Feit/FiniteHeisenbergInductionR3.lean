import Feit.FiniteHeisenbergCharacterR2
import Feit.InducedRepresentation

/-! Literal finite-group induction of the proved Heisenberg character.
The actual embedded normal subgroup and the same linear character are used
on both sides. This proves the normalization compared with Taylor 5.13--5.16;
it does not identify the induced representation with an algebraic GGGR. -/

noncomputable section
namespace Feit.FiniteHeisenbergInductionR3
open scoped BigOperators commutatorElement

variable {G : Type*} [Group G] [Finite G] (U : Subgroup G)
    (N : Subgroup U) [N.Normal] (θ : N →* ℂˣ)

/-- The literal copy of N inside the ambient finite group. -/
abbrev ambientNormal : Subgroup G := N.map U.subtype

def normalEquiv : N ≃* ambientNormal U N :=
  N.equivMapOfInjective U.subtype Subtype.val_injective

/-- The original line, transported through the actual inclusion image. -/
def ambientLine : ambientNormal U N →* ℂˣ :=
  θ.comp (normalEquiv U N).symm.toMonoidHom

variable (hinv : ∀ u : U, ∀ n : N, θ (conjugationAction N u n) = θ n)
    (hcomm : ∀ u v : U, ⁅u, v⁆ ∈ N)
    (hradical : ∀ u : U, u ∉ N → ∃ v : U, θ ⟨⁅u, v⁆, hcomm u v⟩ ≠ 1)

local notation "η" => FiniteHeisenbergCharacterR2.character N θ hinv hcomm hradical

/-- The values of the actual Heisenberg character compare the two literal
induction summands in the same ambient group. -/
theorem summand (g x : G) :
    inductionSummand U (fun u => η u) g x = ((η).degree : ℂ) *
      inductionSummand (ambientNormal U N) (fun n => (ambientLine U N θ n : ℂ)) g x := by
  classical
  unfold inductionSummand
  split_ifs with hU hN hN
  · let v : N := (normalEquiv U N).symm ⟨x⁻¹ * g * x, hN⟩
    have hv : ((v : U) : G) = x⁻¹ * g * x :=
      congrArg Subtype.val ((normalEquiv U N).apply_symm_apply ⟨_, hN⟩)
    have hsub : (⟨x⁻¹ * g * x, hU⟩ : U) = (v : U) := Subtype.ext hv.symm
    rw [hsub]
    exact FiniteHeisenbergCharacterR2.character_on_normal N θ hinv hcomm hradical v
  · have hnot : (⟨x⁻¹ * g * x, hU⟩ : U) ∉ N := by
      intro h
      exact hN ⟨⟨_, hU⟩, h, rfl⟩
    simpa only [mul_zero] using
      FiniteHeisenbergCharacterR2.character_off_normal N θ hinv hcomm hradical _ hnot
  · obtain ⟨v, _, hv⟩ := hN
    exact False.elim (hU (hv ▸ v.property))
  · simp

/-- Exact normalization of the actual induced character. The degree is
positive and its square is the subgroup index, both proved for η. -/
theorem induced (g : G) :
    inducedCharacterFunction U (fun u => η u) g = ((η).degree : ℂ)⁻¹ *
      inducedCharacterFunction (ambientNormal U N) (fun n => (ambientLine U N θ n : ℂ)) g := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hd : ((η).degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (η).degree_pos.ne'
  have hN : (Nat.card (ambientNormal U N) : ℂ) ≠ 0 := induction_denominator_ne_zero _
  have hc : (η).degree ^ 2 * Nat.card (ambientNormal U N) = Nat.card U := by
    rw [← Nat.card_congr (normalEquiv U N).toEquiv,
      FiniteHeisenbergCharacterR2.character_degree_sq N θ hinv hcomm hradical,
      N.index_mul_card]
  have hc' : ((η).degree : ℂ) ^ 2 * (Nat.card (ambientNormal U N) : ℂ) = (Nat.card U : ℂ) :=
    by exact_mod_cast hc
  have hcoeff : (Nat.card U : ℂ)⁻¹ * ((η).degree : ℂ) =
      ((η).degree : ℂ)⁻¹ * (Nat.card (ambientNormal U N) : ℂ)⁻¹ := by
    rw [← hc']
    field_simp [hd, hN]
    <;> ring
  unfold inducedCharacterFunction
  simp_rw [summand U N θ hinv hcomm hradical]
  rw [← Finset.mul_sum, ← mul_assoc, hcoeff]
  ring

/-- The equality also describes the character of the actual induced
equivariant-function representation, not merely an unverified class function. -/
theorem inducedRepresentation_character [Fintype G] :
    (finiteInducedRepresentation U (η).realization.representation).character =
      fun g => ((η).degree : ℂ)⁻¹ *
        inducedCharacterFunction (ambientNormal U N) (fun n => (ambientLine U N θ n : ℂ)) g := by
  rw [finiteInducedRepresentation_character]
  change inducedCharacterFunction U (η).realization.character = _
  rw [Irr.realization_character]
  funext g
  exact induced U N θ hinv hcomm hradical g

end Feit.FiniteHeisenbergInductionR3
