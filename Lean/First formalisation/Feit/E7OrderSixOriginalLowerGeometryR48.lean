import Feit.E7OrderSixOriginalLowerLineR48

/-! Literal original lower group from the manuscript torus coordinates.
The structural normal-membership formula says the actor is one and x=y^2;
it is the actual quotient-coordinate dictionary, not an assumed matched
pair or character field. Injectivity of the original subgroup map then
constructs its exact normal intersection and properness from commutativity.
The Lie-theoretic SL3/torus embedding and full centralizer dictionary remain
precise original source inputs. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalLowerGeometryR48
open CyclicAutomorphismAmbient E7OrderSixOriginalLowerLineR48
variable {A G C : Type} [Group A] [CommGroup G] [CommGroup C]
  [Finite G] [Finite C] (N : Subgroup A)
  (phi : MulAut (G × (C × C))) (i : Ambient phi →* A)
  (hi : Function.Injective i)
  (hNormal : ∀ w : Ambient phi, i w ∈ N ↔ w.right=1 ∧ w.left.2.1=w.left.2.2^2)

def normalMap : G × C →* A :=
  i.comp ((SemidirectProduct.inl : G × (C × C) →* Ambient phi).comp normalCoordinates)

theorem normalMap_apply (g : G) (c : C) :
    normalMap phi i (g,c)=i (SemidirectProduct.inl (g,c^2,c)) := rfl

include hi in
theorem normalMap_injective : Function.Injective (normalMap phi i) := by
  intro x y he
  have hh := hi he
  have hl := congrArg (fun w : Ambient phi => w.left) hh
  exact Prod.ext (congrArg (fun w : G × (C × C) => w.1) hl) (congrArg (fun w : G × (C × C) => w.2.2) hl)

include hNormal in
theorem normalMap_range : (normalMap phi i).range=N ⊓ i.range := by
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨(hNormal _).mpr ⟨rfl,rfl⟩,?_⟩
    exact ⟨SemidirectProduct.inl (normalCoordinates x),rfl⟩
  · rintro ⟨ha,⟨w,rfl⟩⟩
    obtain ⟨hr,hxy⟩ := (hNormal w).mp ha
    refine ⟨(w.left.1,w.left.2.2),congrArg i ?_⟩
    apply SemidirectProduct.ext
    · exact Prod.ext rfl (Prod.ext hxy.symm rfl)
    · exact hr.symm

/-- Both original normal coordinates survive in the actual intersection. -/
def normalEquiv : G × C ≃* (N ⊓ i.range : Subgroup A) :=
  (MonoidHom.ofInjective (normalMap_injective phi i hi)).trans
    (MulEquiv.subgroupCongr (normalMap_range N phi i hNormal))

theorem normalEquiv_value (x : G × C) :
    (normalEquiv N phi i hi hNormal x : A)=normalMap phi i x := rfl

include hi hNormal in
theorem original_lower_proper (hnoncomm : ¬ IsMulCommutative N) : N ⊓ i.range<N := by
  apply lt_of_le_of_ne inf_le_left
  intro he
  apply hnoncomm
  refine ⟨⟨fun x y => ?_⟩⟩
  have hx : (x : A) ∈ (normalMap phi i).range := by
    rw [normalMap_range N phi i hNormal,he]
    exact x.property
  have hy : (y : A) ∈ (normalMap phi i).range := by
    rw [normalMap_range N phi i hNormal,he]
    exact y.property
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  apply Subtype.ext
  change (x : A)*(y : A)=(y : A)*(x : A)
  rw [← hu,← hv,← map_mul,← map_mul,mul_comm]

variable (scalar : Subgroup.centralizer (N : Set A) →* C)
  (hScalar : ∀ z : Subgroup.centralizer (N : Set A),
    i (SemidirectProduct.inl (1,1,scalar z))=(z : A))

include hScalar in
theorem original_centralizer_in_lower : Subgroup.centralizer (N : Set A) ≤ i.range := by
  intro z hz
  exact ⟨SemidirectProduct.inl (1,1,scalar ⟨z,hz⟩),hScalar ⟨z,hz⟩⟩

end Feit.E7OrderSixOriginalLowerGeometryR48
