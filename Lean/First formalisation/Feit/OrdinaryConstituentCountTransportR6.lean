import Feit.VirtualFiberProductTransport

/-! Actual restriction constituents are transported through a commuting
square of group equivalences. The comparison is proved from finite character
pairings, not supplied as a character or constituent-count hypothesis. -/

noncomputable section
namespace Feit.OrdinaryConstituentCountTransportR6

variable {A B G H : Type} [Group A] [Group B] [Group G] [Group H]
  [Finite A] [Finite B]

theorem liesAbove_of_square (e : A ≃* B) (E : G ≃* H)
    (i : A →* G) (j : B →* H) (hsquare : ∀ x, E (i x) = j (e x))
    (chi : Irr B) (rho : Irr H) :
    Irr.LiesAbove i (VirtualFiberProduct.pullbackIrr e chi)
      (VirtualFiberProduct.pullbackIrr E rho) ↔ Irr.LiesAbove j chi rho := by
  have hchi : (VirtualFiberProduct.pullbackIrr e chi : A → ℂ) =
      fun x => chi (e x) := funext (VirtualFiberProduct.pullbackIrr_apply e chi)
  have hrho : (VirtualFiberProduct.pullbackIrr E rho : G → ℂ) ∘ i =
      fun x => rho (j (e x)) := by
    funext x
    simp only [Function.comp_apply, VirtualFiberProduct.pullbackIrr_apply, hsquare]
  unfold Irr.LiesAbove
  rw [hchi, hrho]
  have hp := VirtualFiberProduct.pairing_comp_equiv e (chi : B → ℂ) ((rho : H → ℂ) ∘ j)
  constructor
  · intro hn hz
    exact hn (hp.trans hz)
  · intro hn hz
    exact hn (hp.symm.trans hz)

private def irrEquiv (e : A ≃* B) : Irr B ≃ Irr A where
  toFun := VirtualFiberProduct.pullbackIrr e
  invFun := VirtualFiberProduct.pullbackIrr e.symm
  left_inv chi := by
    apply Irr.ext
    intro x
    simp
  right_inv chi := by
    apply Irr.ext
    intro x
    simp

def constituentsEquiv (e : A ≃* B) (E : G ≃* H)
    (i : A →* G) (j : B →* H) (hsquare : ∀ x, E (i x) = j (e x))
    (rho : Irr H) :
    {theta : Irr A // Irr.LiesAbove i theta (VirtualFiberProduct.pullbackIrr E rho)} ≃
      {theta : Irr B // Irr.LiesAbove j theta rho} :=
  ((irrEquiv e).subtypeEquiv (fun chi =>
    (liesAbove_of_square e E i j hsquare chi rho).symm)).symm

theorem constituents_card_of_square (e : A ≃* B) (E : G ≃* H)
    (i : A →* G) (j : B →* H) (hsquare : ∀ x, E (i x) = j (e x))
    (rho : Irr H) :
    Nat.card {theta : Irr A // Irr.LiesAbove i theta (VirtualFiberProduct.pullbackIrr E rho)} =
      Nat.card {theta : Irr B // Irr.LiesAbove j theta rho} :=
  Nat.card_congr (constituentsEquiv e E i j hsquare rho)

end Feit.OrdinaryConstituentCountTransportR6
