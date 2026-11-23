import Feit.MarkedLinearLeviDomainR6
import Feit.MarkedLinearStandardProjectionR6

/-! Literal block reindexing transports the actual coefficient and corrected
graph character actions. The graph correction is removed by conjugacy of
the same irreducible character. -/

noncomputable section
namespace Feit.MarkedLinearAmbientDomainR6
open MarkedLinearParabolicGeometryR6 MarkedLinearStandardProjectionR6
open MatrixGraphFrobeniusR3

variable (F : Type) [Field F] (l v n : ℕ) (hsize : 2*l+v=n)

theorem ambientEquiv_coefficients (tau : F ≃+* F) (g : ambient F l v) :
    ambientEquiv F l v n hsize (coefficients tau g) =
      coefficients tau (ambientEquiv F l v n hsize g) := by
  apply Units.ext
  rfl

theorem ambientEquiv_inverseTranspose (g : ambient F l v) :
    ambientEquiv F l v n hsize (inverseTranspose g) =
      inverseTranspose (ambientEquiv F l v n hsize g) := by
  apply Units.ext
  rfl

theorem pullback_coefficients (tau : F ≃+* F) (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) :
    VirtualFiberProduct.pullbackIrr (ambientEquiv F l v n hsize)
      (Irr.automorphism (coefficients tau) rho) =
    Irr.automorphism (coefficients tau)
      (VirtualFiberProduct.pullbackIrr (ambientEquiv F l v n hsize) rho) := by
  apply Irr.ext
  intro g
  obtain ⟨g,rfl⟩ := (coefficients tau).surjective g
  rw [Irr.automorphism_apply,MulEquiv.symm_apply_apply,
    VirtualFiberProduct.pullbackIrr_apply,VirtualFiberProduct.pullbackIrr_apply,
    ambientEquiv_coefficients,Irr.automorphism_apply,MulEquiv.symm_apply_apply]

theorem pullback_graph (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) :
    VirtualFiberProduct.pullbackIrr (ambientEquiv F l v n hsize)
      (Irr.automorphism inverseTranspose rho) =
    Irr.automorphism (MarkedLinearGraphAutomorphismR6.graph F l v)
      (VirtualFiberProduct.pullbackIrr (ambientEquiv F l v n hsize) rho) := by
  apply Irr.ext
  intro g
  obtain ⟨g,rfl⟩ := (MarkedLinearGraphAutomorphismR6.graph F l v).surjective g
  rw [Irr.automorphism_apply,MulEquiv.symm_apply_apply,
    VirtualFiberProduct.pullbackIrr_apply,VirtualFiberProduct.pullbackIrr_apply,
    MarkedLinearGraphAutomorphismR6.graph_conjugation,map_mul,map_mul,map_inv,
    Irr.apply_conj,ambientEquiv_inverseTranspose,Irr.automorphism_apply,
    MulEquiv.symm_apply_apply]

end Feit.MarkedLinearAmbientDomainR6
