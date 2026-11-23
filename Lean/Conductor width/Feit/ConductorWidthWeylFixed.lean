import Feit.ConductorWidthWeylBasis
import Feit.ComplexCharacterConjugation

/-! Conjugation permutes the actual full Weyl basis. Hence the product of
the character at an element and its inverse is the number of fixed vectors.
This determines the magnitude; it deliberately does not assert a sign. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.ConductorWidthWeil

theorem trace_of_basis_map {I M : Type*} [Fintype I]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (b : Module.Basis I ℂ M) (T : Module.End ℂ M) (e : I → I)
    (hT : ∀ i, T (b i) = b (e i)) :
    LinearMap.trace ℂ M T = (Fintype.card {i : I // e i = i} : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Fintype.card_subtype]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, hT,
    Module.Basis.repr_self, Finsupp.single_apply]
  simpa only [eq_comm] using (Finset.sum_boole (R := ℂ) (fun i : I => e i = i) Finset.univ)

variable {F E A V : Type*} [Field F] [AddCommGroup E] [Module F E] [Fintype E]
  [Group A] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem weyl_character_product
    (B : E →ₗ[F] E →ₗ[F] F) (halt : ∀ v, B v v = 0)
    (ψ : AddChar F ℂ) (W : E → Module.End ℂ V)
    (hW : ∀ v w, W v * W w = ψ ((2 : F)⁻¹ * B v w) • W (v + w))
    (d : ℕ) (hd : 0 < d)
    (htrace : ∀ v, LinearMap.trace ℂ V (W v) = if v = 0 then (d : ℂ) else 0)
    (hcard : Fintype.card E = d ^ 2) (hdim : Module.finrank ℂ V = d)
    (R : Representation ℂ A V) (g : A) (e : E → E)
    (hcov : ∀ v, R g * W v = W (e v) * R g) :
    R.character g⁻¹ * R.character g = (Fintype.card {v : E // e v = v} : ℂ) := by
  let b := weylBasis B halt ψ W hW d hd htrace hcard hdim
  rw [← Representation.char_linHom]
  change LinearMap.trace ℂ (Module.End ℂ V) ((R.linHom R) g) = _
  apply trace_of_basis_map b _ e
  intro v
  simp only [b, weylBasis_apply, Representation.linHom_apply, ← Module.End.mul_eq_comp]
  rw [← mul_assoc, hcov, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem weyl_character_normSq [Finite A]
    (B : E →ₗ[F] E →ₗ[F] F) (halt : ∀ v, B v v = 0)
    (ψ : AddChar F ℂ) (W : E → Module.End ℂ V)
    (hW : ∀ v w, W v * W w = ψ ((2 : F)⁻¹ * B v w) • W (v + w))
    (d : ℕ) (hd : 0 < d)
    (htrace : ∀ v, LinearMap.trace ℂ V (W v) = if v = 0 then (d : ℂ) else 0)
    (hcard : Fintype.card E = d ^ 2) (hdim : Module.finrank ℂ V = d)
    (R : Representation ℂ A V) (g : A) (e : E → E)
    (hcov : ∀ v, R g * W v = W (e v) * R g) :
    (Complex.normSq (R.character g) : ℂ) =
      (Fintype.card {v : E // e v = v} : ℂ) := by
  have h := weyl_character_product B halt ψ W hW d hd htrace hcard hdim R g e hcov
  rw [ComplexCharacterConjugation.character_inv] at h
  simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def] using h

end Feit.ConductorWidthWeil
