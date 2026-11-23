import Feit.FiniteTensorDecomposition
import Feit.VirtualFiberProductTransport

/-! Actual irreducible external product functions from the already proved
tensor irreducibility. These retain their literal factor values. -/

noncomputable section
namespace Feit.OrdinaryExternalProductIrrR6
variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

def product (chi : Irr G) (eta : Irr H) : Irr (G×H) :=
  Irr.ofOrdinary (chi.realization.externalTensor eta.realization)

@[simp] theorem product_apply (chi : Irr G) (eta : Irr H) (g : G) (h : H) :
    product chi eta (g,h)=chi g*eta h := by
  change (chi.realization.externalTensor eta.realization).character (g,h)=_
  rw [OrdinaryIrreducibleCharacter.externalTensor_character,
    chi.realization_character,eta.realization_character]

@[simp] theorem product_degree (chi : Irr G) (eta : Irr H) :
    (product chi eta).degree=chi.degree*eta.degree := by
  have he := product_apply chi eta 1 1
  change product chi eta 1=chi 1*eta 1 at he
  rw [Irr.apply_one,Irr.apply_one,Irr.apply_one] at he
  exact_mod_cast he

end Feit.OrdinaryExternalProductIrrR6
