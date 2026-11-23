import Feit.WeightedAffineGraphActionsR6

/-! Two literal multiplicity-preserving affine maps whose linear parts
commute have scalar commutator in the FULL weighted stabilizer. This is
an input-free quotient-action fact, not commutation of index permutations. -/
noncomputable section
namespace Feit.WeightedAffineCommutatorR7
open WeightedScalarStabilizerR6 WeightedAffineGraphActionsR6

variable {G : Type*} [CommGroup G] (w : G → ℕ)
  (sigma tau : MulAut G) (c d : G)

def commutatorScalar : G := (c*sigma d)*(d*tau c)⁻¹

include w in
theorem composition_weight (hc : ∀x,w (c*sigma x)=w x) (hd : ∀x,w (d*tau x)=w x) (x : G) :
    w (affine sigma c (affine tau d x))=w x := (hc _).trans (hd x)

theorem commutator_equation (hcomm : Commute sigma tau) (x : G) :
    affine sigma c (affine tau d x)=
      commutatorScalar sigma tau c d * affine tau d (affine sigma c x) := by
  have he : sigma (tau x)=tau (sigma x) := congrArg (fun a : MulAut G => a x) hcomm.eq
  simp only [affine_apply,map_mul,commutatorScalar,he]
  group

include w in
theorem commutator_mem (hc : ∀x,w (c*sigma x)=w x) (hd : ∀x,w (d*tau x)=w x)
    (hcomm : Commute sigma tau) : commutatorScalar sigma tau c d∈stabilizer w := by
  intro y
  obtain ⟨x,rfl⟩ := ((affine sigma c).trans (affine tau d)).surjective y
  change w (commutatorScalar sigma tau c d * affine tau d (affine sigma c x))=
    w (affine tau d (affine sigma c x))
  rw [←commutator_equation sigma tau c d hcomm x]
  exact (composition_weight w sigma tau c d hc hd x).trans
    (composition_weight w tau sigma d c hd hc x).symm

theorem composition_rel (hc : ∀x,w (c*sigma x)=w x) (hd : ∀x,w (d*tau x)=w x)
    (hcomm : Commute sigma tau) (x : G) :
    (affine sigma c (affine tau d x))⁻¹*affine tau d (affine sigma c x)∈stabilizer w := by
  rw [commutator_equation sigma tau c d hcomm x]
  have he : (commutatorScalar sigma tau c d * affine tau d (affine sigma c x))⁻¹*
      affine tau d (affine sigma c x)=(commutatorScalar sigma tau c d)⁻¹ := by
    simp [mul_comm,mul_left_comm,mul_assoc]
  rw [he]
  exact (stabilizer w).inv_mem (commutator_mem w sigma tau c d hc hd hcomm)

end Feit.WeightedAffineCommutatorR7
