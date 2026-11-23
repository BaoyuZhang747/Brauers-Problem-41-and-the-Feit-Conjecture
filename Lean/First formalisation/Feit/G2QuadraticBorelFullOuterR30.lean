import Feit.G2QuadraticTorusFixedCharacterR30
import Feit.G2OriginalScalarMatchedPairR28

/-! The chosen quadratic Borel character extends over the full cyclic outer
group. The restricted action is tied to the original ambient action by its
literal subgroup inclusion. No quotient by the action kernel is taken. -/
noncomputable section
namespace Feit.G2QuadraticBorelFullOuterR30
open CyclicAutomorphismAmbient

def lineStabilizer {B : Type*} [Group B] (theta : B →* ℂˣ) :
    Subgroup (MulAut B) where
  carrier := {a | ∀ b, theta (a b) = theta b}
  one_mem' := by intro b; rfl
  mul_mem' := by
    intro a b ha hb x
    exact (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    simpa using (ha (a⁻¹ x)).symm

theorem full_outer_invariant {S : Type*} [Group S]
    (phi : MulAut S) (B : Subgroup S)
    (rho : Subgroup.zpowers phi →* MulAut B) (theta : B →* ℂˣ)
    (hgenerator : ∀ b, theta (rho (generatorAut phi) b) = theta b)
    (e : Subgroup.zpowers phi) (b : B) : theta (rho e b) = theta b := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp e.property
  have he : generatorAut phi ^ k = e := Subtype.ext hk
  have hrho : rho e ∈ Subgroup.zpowers (rho (generatorAut phi)) := by
    apply Subgroup.mem_zpowers_iff.mpr
    exact ⟨k, by rw [← map_zpow, he]⟩
  exact (Subgroup.zpowers_le_of_mem (H := lineStabilizer theta) hgenerator hrho) b

def extension {S : Type*} [Group S]
    (phi : MulAut S) (B : Subgroup S)
    (rho : Subgroup.zpowers phi →* MulAut B) (theta : B →* ℂˣ)
    (hgenerator : ∀ b, theta (rho (generatorAut phi) b) = theta b) :
    B ⋊[rho] Subgroup.zpowers phi →* ℂˣ where
  toFun x := theta x.left
  map_one' := theta.map_one
  map_mul' x y := by
    change theta (x.left * rho x.right y.left) = theta x.left * theta y.left
    rw [map_mul, full_outer_invariant phi B rho theta hgenerator]

theorem extension_normal {S : Type*} [Group S]
    (phi : MulAut S) (B : Subgroup S)
    (rho : Subgroup.zpowers phi →* MulAut B) (theta : B →* ℂˣ)
    (hgenerator : ∀ b, theta (rho (generatorAut phi) b) = theta b) (b : B) :
    extension phi B rho theta hgenerator (SemidirectProduct.inl b) = theta b := rfl

theorem extension_outer {S : Type*} [Group S]
    (phi : MulAut S) (B : Subgroup S)
    (rho : Subgroup.zpowers phi →* MulAut B) (theta : B →* ℂˣ)
    (hgenerator : ∀ b, theta (rho (generatorAut phi) b) = theta b)
    (e : Subgroup.zpowers phi) :
    extension phi B rho theta hgenerator (SemidirectProduct.inr e) = 1 := theta.map_one

def inclusion {S : Type*} [Group S]
    (phi : MulAut S) (B : Subgroup S) (rho : Subgroup.zpowers phi →* MulAut B)
    (hcov : ∀ e b, (rho e b : S) = e.val (b : S)) :
    B ⋊[rho] Subgroup.zpowers phi →* Ambient phi :=
  SemidirectProduct.map B.subtype (MonoidHom.id _) (by
    intro e
    apply MonoidHom.ext
    exact hcov e)

theorem inclusion_injective {S : Type*} [Group S]
    (phi : MulAut S) (B : Subgroup S) (rho : Subgroup.zpowers phi →* MulAut B)
    (hcov : ∀ e b, (rho e b : S) = e.val (b : S)) :
    Function.Injective (inclusion phi B rho hcov) := by
  intro x y h
  apply SemidirectProduct.ext
  · apply Subtype.ext
    exact congrArg SemidirectProduct.left h
  · exact congrArg (fun z : Ambient phi => z.right) h

theorem inclusion_range {S : Type*} [Group S]
    (phi : MulAut S) (B : Subgroup S) (rho : Subgroup.zpowers phi →* MulAut B)
    (hcov : ∀ e b, (rho e b : S) = e.val (b : S)) (x : Ambient phi) :
    x ∈ (inclusion phi B rho hcov).range ↔ x.left ∈ B := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.left.property
  · intro hx
    refine ⟨⟨⟨x.left, hx⟩, x.right⟩, ?_⟩
    apply SemidirectProduct.ext <;> rfl

theorem extension_rational {S : Type*} [Group S]
    (phi : MulAut S) (B : Subgroup S)
    (rho : Subgroup.zpowers phi →* MulAut B) (theta : B →* ℂˣ)
    (hgenerator : ∀ b, theta (rho (generatorAut phi) b) = theta b)
    (hsq : ∀ b, theta b ^ 2 = 1) (x : B ⋊[rho] Subgroup.zpowers phi) :
    ∃ c : ℚ, (extension phi B rho theta hgenerator x : ℂ) = (c : ℂ) :=
  G2QuadraticTorusFixedCharacterR30.quadratic_values_rational theta hsq x.left

end Feit.G2QuadraticBorelFullOuterR30
