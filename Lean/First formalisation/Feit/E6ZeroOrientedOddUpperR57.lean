import Feit.E7DiagonalPairOriginalUpperR44
import Feit.OddDualityTheorem

/-! The original odd-period oriented E6 upper character on the literal cyclic
ambient group. The actual commuting graph duality extends by the existing
semidirect-product equivalence. Odd duality chooses ONE upper with exactly
the original cubic field. The pure lift has its actual order; this does not
identify the nonpure lift used in the even-period Lang construction. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E6ZeroOrientedOddUpperR57
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open E7DiagonalPairOriginalUpperR44 CharacterExtensions

variable {N : Type} [Group N] [Fintype N] (phi beta : MulAut N)
    (hcomm : Commute beta phi)

def ambientDuality : MulAut (Ambient phi) :=
  SemidirectProduct.congr beta (MulEquiv.refl (Subgroup.zpowers phi)) (by
    intro q
    ext n
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp q.property
    have he := congrArg (fun a : MulAut N => a n) (hcomm.zpow_right z).eq
    change beta ((q : MulAut N) n) = (q : MulAut N) (beta n)
    simpa only [hz, MulAut.mul_apply] using he)

theorem normal_map :
    (normal phi).map (ambientDuality phi beta hcomm).toMonoidHom = normal phi := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨(ambientDuality phi beta hcomm).symm x, ?_,
      (ambientDuality phi beta hcomm).apply_symm_apply x⟩
    exact hx

theorem quotient_fixed (x : Ambient phi) :
    QuotientGroup.mk' (normal phi) (ambientDuality phi beta hcomm x) =
      QuotientGroup.mk' (normal phi) x := by
  apply (quotientEquiv phi).injective
  rfl

theorem exists_original_cubic_upper
    (rho : OrdinaryIrreducibleCharacter N)
    (hfield : rho.field = cyclotomicField 3)
    (hinv : ∀ n, rho.character (phi n) = rho.character n)
    (hdual : ∀ n, rho.character (beta n) = star (rho.character n))
    (f : ℕ) (hodd : Odd f) (horder : orderOf phi = f)
    (hA : BrauerRealisationInput (Ambient phi)) :
    ∃ X : CharacterExtensions (normal phi) (embedded phi rho),
      (∀ n : N, X.val (SemidirectProduct.inl n) = rho.character n) ∧
      X.val.field = cyclotomicField 3 ∧
      (∀ x : Ambient phi, X.val (ambientDuality phi beta hcomm x) = star (X.val x)) ∧
      generatorElement phi ^ f = 1 := by
  have ho : Odd (Nat.card (Ambient phi ⧸ normal phi)) := by
    rw [quotient_card, horder]
    exact hodd
  have hd : ∀ n : normal phi,
      embedded phi rho (subgroupAut (normal phi) (ambientDuality phi beta hcomm)
        (normal_map phi beta hcomm) n) = star (embedded phi rho n) := by
    intro n
    change rho.character (beta n.val.left) = star (rho.character n.val.left)
    exact hdual n.val.left
  obtain ⟨X, hXdual, hXfield, _⟩ := CharacterExtensions.odd_duality
    (normal phi) (embedded phi rho) ho hA
    (embedded_invariant phi rho hinv) (ambientDuality phi beta hcomm)
    (normal_map phi beta hcomm) hd (quotient_fixed phi beta hcomm)
  refine ⟨X, ?_, ?_, hXdual, ?_⟩
  · intro n
    exact X.property (normalEquiv phi n)
  · exact hXfield.trans ((embedded_field phi rho).trans hfield)
  · rw [← horder, ← B3FaithfulSemidirectR44.generator_order phi]
    exact pow_orderOf_eq_one (generatorElement phi)

end Feit.E6ZeroOrientedOddUpperR57
