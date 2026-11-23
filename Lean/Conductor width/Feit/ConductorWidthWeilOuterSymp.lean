import Feit.ConductorWidthWeilOuter
import Feit.ConductorWidthWeilSymplectic

/-! The constructed outer lift is an element of the actual full symplectic
group. Its square is literal vector negation and its conjugation induces
the original unitary graph automorphism. -/

noncomputable section
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]

theorem sympAction_injective : Function.Injective (sympAction q) := by
  intro g h he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  exact congrArg (fun f : MulAut (Heisenberg q) => (f (lift q v)).vector) he

def outerSymp : Symp q := ⟨outerVector q, symplectic_outerVector q⟩

@[simp] theorem sympAction_outer : sympAction q (outerSymp q) = outerAutomorphism q := by
  apply MulEquiv.ext
  intro a
  rfl

def symplecticNegation : Symp q := ⟨LinearEquiv.neg (ZMod q), by
  intro v w
  change symplectic q (-v) (-w) = symplectic q v w
  simp⟩

@[simp] theorem sympAction_negation : sympAction q (symplecticNegation q) = parity q := by
  apply MulEquiv.ext
  intro a
  rfl

theorem outerSymp_square : (outerSymp q) ^ 2 = symplecticNegation q := by
  apply sympAction_injective q
  rw [map_pow, sympAction_outer, sympAction_negation, outerAutomorphism_square]

theorem symplecticNegation_square : (symplecticNegation q) ^ 2 = 1 := by
  apply sympAction_injective q
  rw [map_pow, map_one, sympAction_negation, parity_square]

theorem symplecticNegation_central (g : Symp q) :
    symplecticNegation q * g = g * symplecticNegation q := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  exact (g.val.map_neg v).symm

theorem outerSymp_order (hq : Admissible q) : orderOf (outerSymp q) = 4 := by
  rw [← orderOf_injective (sympAction q) (sympAction_injective q), sympAction_outer]
  exact outerAutomorphism_order q hq

theorem outerSymp_conjugation (g : GU3 q) :
    outerSymp q * unitarySymp q g * (outerSymp q)⁻¹ = unitarySymp q (graphGeneral q g) := by
  apply sympAction_injective q
  rw [map_mul, map_mul, map_inv, sympAction_outer, sympAction_unitary, sympAction_unitary,
    outerAutomorphism_conjugation]

theorem outerSymp_special_conjugation (g : SU3 q) :
    outerSymp q * unitarySymp q (specialInclusion q g) * (outerSymp q)⁻¹ =
      unitarySymp q (specialInclusion q (graphInvolution q g)) := by
  rw [outerSymp_conjugation, graphGeneral_specialInclusion]

end Feit.ConductorWidthWeil
