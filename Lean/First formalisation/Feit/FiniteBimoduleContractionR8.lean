import Feit.VirtualFiberProductSource

/-! The exact inverse-right-action convention for a finite bimodule trace.
Contraction multiplies by beta(m), not its conjugate. Its chi multiplicity is
the product-group pairing with chi times conjugate(beta). -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FiniteBimoduleContractionR8
variable {N M : Type} [Group N] [Group M] [Finite N] [Finite M]

def contract (t : N×M → ℂ) (beta : M → ℂ) (n : N) : ℂ := by
  let : Fintype M := Fintype.ofFinite M
  exact (Nat.card M:ℂ)⁻¹ * ∑ m : M, t (n,m)*beta m

theorem pairing (t : N×M → ℂ) (chi : N → ℂ) (beta : M → ℂ) :
    characterInnerProduct chi (contract t beta)=
      characterInnerProduct (fun x : N×M => chi x.1*beta x.2⁻¹) t := by
  let : Fintype N := Fintype.ofFinite N
  let : Fintype M := Fintype.ofFinite M
  unfold characterInnerProduct contract
  rw [Subsingleton.elim (Fintype.ofFinite (N×M)) (inferInstance : Fintype (N×M))]
  change (Nat.card N:ℂ)⁻¹ * (∑ n : N,
    ((Nat.card M:ℂ)⁻¹ * ∑ m : M,t (n,m)*beta m)*chi n⁻¹) =
    (Nat.card (N×M):ℂ)⁻¹ * ∑ x : N×M,t x*(chi x.1⁻¹*beta (x.2⁻¹)⁻¹)
  simp only [inv_inv, Fintype.sum_prod_type,
    Nat.card_prod, Nat.cast_mul, mul_inv_rev]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  ring

theorem pairing_conjugate (t : N×M → ℂ) (chi : Irr N) (beta : Irr M) :
    characterInnerProduct (chi:N→ℂ) (contract t (beta:M→ℂ))=
      characterInnerProduct (fun x : N×M => chi x.1*star (beta x.2)) t := by
  simpa only [VirtualFiberProduct.irr_inv] using pairing t (chi:N→ℂ) (beta:M→ℂ)

theorem pairing_of_contraction (t : N×M → ℂ) (chi : Irr N) (beta : Irr M)
    (f : N → ℂ) (h : contract t (beta:M→ℂ)=f) :
    characterInnerProduct (fun x : N×M => chi x.1*star (beta x.2)) t=
      characterInnerProduct (chi:N→ℂ) f := by
  rw [← pairing_conjugate, h]
end Feit.FiniteBimoduleContractionR8
