import Feit.ScalarGraphOrbitWeightsR6

/-! Literal affine field actions and graph inversion on weighted support.
Their scalar commutator belongs to the FULL weighted scalar stabilizer,
proved from the two actual multiplicity invariances. No quotient covariance
or preservation conclusion is a premise. -/

noncomputable section
open scoped Classical
namespace Feit.WeightedAffineGraphActionsR6
open WeightedScalarStabilizerR6

variable {G : Type*} [CommGroup G] (w : G → ℕ) (sigma : MulAut G) (c : G)

def affine : Equiv.Perm G where
  toFun x := c*sigma x
  invFun y := sigma.symm (c⁻¹*y)
  left_inv x := by simp
  right_inv y := by simp

theorem affine_apply (x : G) : affine sigma c x=c*sigma x := rfl

theorem affine_ratio (x y : G) :
    (affine sigma c x)⁻¹*affine sigma c y=sigma (x⁻¹*y) := by
  simp [affine,map_mul,map_inv,mul_comm,mul_left_comm,mul_assoc]

variable (hfield : ∀x,w (c*sigma x)=w x)
include hfield

theorem sigma_stabilizer (b : G) : sigma b∈stabilizer w ↔ b∈stabilizer w := by
  constructor
  · intro hb x
    have he : c*sigma (b*x)=sigma b*(c*sigma x) := by rw [map_mul]; ac_rfl
    calc
      w (b*x)=w (c*sigma (b*x)) := (hfield _).symm
      _=w (sigma b*(c*sigma x)) := congrArg w he
      _=w (c*sigma x) := hb _
      _=w x := hfield x
  · intro hb y
    obtain ⟨x,rfl⟩ := (affine sigma c).surjective y
    have he : sigma b*(c*sigma x)=c*sigma (b*x) := by rw [map_mul]; ac_rfl
    change w (sigma b*(c*sigma x))=w (c*sigma x)
    calc
      _=w (c*sigma (b*x)) := congrArg w he
      _=w (b*x) := hfield _
      _=w x := hb x
      _=w (c*sigma x) := (hfield x).symm

theorem affine_rel_iff (x y : G) :
    (affine sigma c x)⁻¹*affine sigma c y∈stabilizer w ↔ x⁻¹*y∈stabilizer w := by
  rw [affine_ratio,sigma_stabilizer w sigma c hfield]

variable (z : G)

def commutatorScalar : G := c^2*sigma z*z⁻¹

omit hfield in
theorem affine_graph_ratio (x : G) :
    affine sigma c (z*x⁻¹)=commutatorScalar sigma c z*(z*(affine sigma c x)⁻¹) := by
  simp [affine,commutatorScalar,map_mul,map_inv,pow_two,mul_comm,mul_left_comm,mul_assoc]

variable (hgraph : ∀x,w (z*x⁻¹)=w x)
include hgraph

theorem commutator_mem : commutatorScalar sigma c z∈stabilizer w := by
  intro y
  obtain ⟨x,hx⟩ := (affine sigma c).surjective (z*y⁻¹)
  have hy : z*(affine sigma c x)⁻¹=y := by rw [hx]; simp
  calc
    w (commutatorScalar sigma c z*y)=
        w (commutatorScalar sigma c z*(z*(affine sigma c x)⁻¹)) := by rw [hy]
    _=w (affine sigma c (z*x⁻¹)) := congrArg w (affine_graph_ratio sigma c z x).symm
    _=w (z*x⁻¹) := hfield _
    _=w x := hgraph _
    _=w (affine sigma c x) := (hfield _).symm
    _=w (z*(affine sigma c x)⁻¹) := (hgraph _).symm
    _=w y := congrArg w hy

theorem graph_affine_rel (x : G) :
    (affine sigma c (z*x⁻¹))⁻¹*(z*(affine sigma c x)⁻¹)∈stabilizer w := by
  rw [affine_graph_ratio]
  have he : (commutatorScalar sigma c z*(z*(affine sigma c x)⁻¹))⁻¹*
      (z*(affine sigma c x)⁻¹)=(commutatorScalar sigma c z)⁻¹ := by
    simp [mul_comm,mul_left_comm,mul_assoc]
  rw [he]
  exact (stabilizer w).inv_mem (commutator_mem w sigma c hfield z hgraph)

end Feit.WeightedAffineGraphActionsR6
