import Feit.SignedCharacterCoordinatesR6

/-! Transfer between two genuine finite bases indexed by the same actual
irreducible characters and signs. Coordinates and evaluation commute with
the explicit basis transfer; no characteristic-map compatibility is input. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SignedCharacterCoordinateTransferR6
open SignedCharacterCoordinatesR6

variable {G I J V W : Type} [Group G] [Finite G] [Fintype I] [Fintype J]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (b : Module.Basis I ℂ V) (c : Module.Basis J ℂ W) (e : I ≃ J)

def transfer : V →ₗ[ℂ] W := b.constr ℂ (fun i => c (e i))

@[simp] theorem transfer_basis (i : I) : transfer b c e (b i)=c (e i) :=
  b.constr_basis ℂ (fun j => c (e j)) i

theorem transfer_inverse (P : V) : transfer c b e.symm (transfer b c e P)=P := by
  have hh : (transfer c b e.symm).comp (transfer b c e) = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply,transfer_basis,Equiv.symm_apply_apply,LinearMap.id_apply]
  exact congrArg (fun f : V →ₗ[ℂ] V => f P) hh

variable (rho : I → Irr G) (sigma : J → Irr G) (eps : I → ℂ) (delta : J → ℂ)
  (hrho : ∀i,sigma (e i)=rho i) (heps : ∀i,delta (e i)=eps i)

theorem evaluation_basis (i : I) : evaluation b rho eps (b i)=fun g => eps i*rho i g := by
  funext g
  simp [evaluation,Finsupp.single_apply]

include hrho heps in
theorem evaluation_transfer (P : V) :
    evaluation c sigma delta (transfer b c e P)=evaluation b rho eps P := by
  have hh : (evaluation c sigma delta).comp (transfer b c e) = evaluation b rho eps := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,transfer_basis,evaluation_basis,evaluation_basis,hrho,heps]
  exact congrArg (fun f : V →ₗ[ℂ] (G → ℂ) => f P) hh

include hrho heps in
theorem transfer_coordinates (f : G → ℂ) :
    transfer b c e (coordinates b rho eps f)=coordinates c sigma delta f := by
  change transfer b c e (∑i,(eps i*characterInnerProduct (rho i) f) • b i) =
    ∑j,(delta j*characterInnerProduct (sigma j) f) • c j
  rw [map_sum]
  simp only [map_smul,transfer_basis]
  rw [← Equiv.sum_comp e]
  simp only [hrho,heps]

end Feit.SignedCharacterCoordinateTransferR6
