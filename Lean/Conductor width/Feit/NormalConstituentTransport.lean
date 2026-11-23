import Feit.ModularCliffordRestriction

/-!
# Transport of actual normal constituent isomorphisms

Ambient operators give semilinear transport for normal-group scalars. Conjugating
both sides of an actual normal-module isomorphism therefore gives another
normal-module isomorphism. These are literal maps, not character criteria.
-/

noncomputable section
namespace Feit.NormalConstituentTransport

open Feit.NormalSubmoduleConjugation

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (N : Subgroup G) [N.Normal] (σ : Representation K G V)

set_option backward.isDefEq.respectTransparency false in
/-- The actual ambient operator on a normal submodule and its image. -/
def move (g : G) (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) :
    S ≃ₗ[K] conjugate N σ g S :=
  LinearEquiv.ofBijective
    { toFun := fun x => ⟨σ g x.val, ⟨x.val, x.property, rfl⟩⟩
      map_add' := by intro x y; apply Subtype.ext; exact map_add (σ g) x.val y.val
      map_smul' := by intro a x; apply Subtype.ext; exact map_smul (σ g) a x.val }
    ⟨by
      intro x y h
      apply Subtype.ext
      have h' := congrArg (fun z : conjugate N σ g S => σ g⁻¹ z.val) h
      change σ g⁻¹ (σ g x.val) = σ g⁻¹ (σ g y.val) at h'
      simpa only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply] using h',
     by
      intro y
      obtain ⟨x, hx, he⟩ := y.property
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩

@[simp] theorem move_val (g : G)
    (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) (x : S) :
    (move N σ g S x).val = σ g x.val := rfl

/-- The transported map twists normal-group scalars by actual conjugation. -/
theorem move_single (g : G)
    (S : Submodule (MonoidAlgebra K N) (NormalModule N σ)) (n : N) (a : K) (x : S) :
    move N σ g S (MonoidAlgebra.single n a • x) =
      MonoidAlgebra.single (MulAut.conjNormal g n) a • move N σ g S x := by
  apply Subtype.ext
  have hx := Representation.single_smul (σ.comp N.subtype) a n x.val
  have hy := Representation.single_smul (σ.comp N.subtype) a
    (MulAut.conjNormal g n) (move N σ g S x).val
  change (MonoidAlgebra.single n a • x).val = a • σ (n : G) x.val at hx
  change (MonoidAlgebra.single (MulAut.conjNormal g n) a • move N σ g S x).val =
    a • σ (g * (n : G) * g⁻¹) (σ g x.val) at hy
  rw [hy, move_val, hx]
  rw [map_smul]
  have hh : g * (n : G) = (g * (n : G) * g⁻¹) * g := by group
  calc
    _ = a • σ (g * (n : G)) x.val := by rw [map_mul]; rfl
    _ = a • σ ((g * (n : G) * g⁻¹) * g) x.val :=
      congrArg (fun h : G => a • σ h x.val) hh
    _ = _ := by rw [map_mul]; rfl

/-- An actual normal-module equivalence transported on both sides. -/
def conjugateEquiv (g : G)
    {S T : Submodule (MonoidAlgebra K N) (NormalModule N σ)}
    (e : S ≃ₗ[MonoidAlgebra K N] T) :
    conjugate N σ g S ≃ₗ[MonoidAlgebra K N] conjugate N σ g T := by
  let F := (move N σ g S).symm.trans ((e.restrictScalars K).trans (move N σ g T))
  refine { F.toAddEquiv with map_smul' := ?_ }
  intro r v
  change F (r • v) = r • F v
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs => simp only [add_smul, map_add, hr, hs]
  | single n a =>
      obtain ⟨x, rfl⟩ := (move N σ g S).surjective v
      let n' : N := MulAut.conjNormal g⁻¹ n
      have hn : MulAut.conjNormal g n' = n := by
        apply Subtype.ext
        change g * (g⁻¹ * (n : G) * (g⁻¹)⁻¹) * g⁻¹ = n
        group
      rw [← hn, ← move_single]
      simp only [F, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.restrictScalars_apply]
      change move N σ g T (e (MonoidAlgebra.single n' a • x)) =
        MonoidAlgebra.single (MulAut.conjNormal g n') a • move N σ g T (e x)
      rw [map_smul, move_single]

end Feit.NormalConstituentTransport
