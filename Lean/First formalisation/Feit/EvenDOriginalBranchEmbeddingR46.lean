import Feit.EvenDOriginalVirtualMatchedR44
import Feit.SelectorStabilizerGeometryR2

/-! Embed each original A2/A3 semidirect construction in the SAME literal
full character stabilizer in Aut(S), after its chosen inner conjugation.
The map is the actual action Int(s)b, not a supplied group isomorphism.
Centre-freeness and the original outer complement derive injectivity. Both
branches have exactly the same embedded S, even after different conjugators.
No complement of the full lower pair stabilizer is imposed. -/

noncomputable section
set_option Elab.async false
namespace Feit.EvenDOriginalBranchEmbeddingR46
open SelectorStabilizerGeometryR2

variable {S B : Type} [Group S] [Group B] (a : B →* MulAut S)

/-- The actual original semidirect action. -/
def action : S ⋊[a] B →* MulAut S :=
  (MulAut.congr (EvenDOriginalAmbientFibreR44.normalEquiv a).symm).toMonoidHom.comp
    (conjugationAction (EvenDOriginalAmbientFibreR44.normal a))

theorem action_apply (x : S ⋊[a] B) (s : S) :
    action a x s=x.left * a x.right s * x.left⁻¹ := by
  change (x * SemidirectProduct.inl s * x⁻¹).left=_
  simp [SemidirectProduct.mul_left,SemidirectProduct.inv_left,mul_assoc]

theorem action_eq (x : S ⋊[a] B) :
    action a x=MulAut.conj x.left * a x.right := by
  ext s
  exact action_apply a x s

theorem action_inl (s : S) : action a (SemidirectProduct.inl s)=MulAut.conj s := by
  rw [action_eq]
  simp

/-- Faithfulness is proved from the already checked original centralizer
calculation, so no injective-action conclusion is a new source input. -/
theorem action_injective (hcentre : Subgroup.center S=⊥)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1) :
    Function.Injective (action a) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  have hker : (action a).ker=
      Subgroup.centralizer (EvenDOriginalAmbientFibreR44.normal a : Set (S ⋊[a] B)) := by
    rw [← conjugationAction_ker]
    ext x
    change MulAut.congr (EvenDOriginalAmbientFibreR44.normalEquiv a).symm
        (conjugationAction (EvenDOriginalAmbientFibreR44.normal a) x)=1 ↔
      conjugationAction (EvenDOriginalAmbientFibreR44.normal a) x=1
    exact (MulAut.congr (EvenDOriginalAmbientFibreR44.normalEquiv a).symm).map_eq_one_iff
  rw [hker]
  exact EvenDOriginalVirtualMatchedR44.centralizer_eq_bot a hcentre houter

variable (chi : Irr S)

abbrev fullAmbient := automorphisms chi
abbrev fullNormal : Subgroup (fullAmbient chi) :=
  (innerAutomorphisms S).subgroupOf (fullAmbient chi)

/-- Every original inner automorphism lies in the same full stabilizer. -/
def inner : S →* fullAmbient chi :=
  (MulAut.conj : S →* MulAut S).codRestrict (fullAmbient chi)
    (fun s => inner_le_automorphisms chi ⟨s,rfl⟩)

variable (hchi : ∀ z s, chi (a z s)=chi s)

/-- Source conjugation by c acts on the same literal full actor. -/
def embedding (c : S) : S ⋊[a] B →* fullAmbient chi :=
  (MulAut.conj (inner chi c)).toMonoidHom.comp
    ((action a).codRestrict (fullAmbient chi) (fun x => by
      apply (Irr.automorphism_eq_self_iff _ chi).mpr
      intro s
      rw [action_apply,chi.apply_conj]
      exact hchi x.right s))

theorem embedding_inl (c s : S) :
    embedding a chi hchi c (SemidirectProduct.inl s)=inner chi (c*s*c⁻¹) := by
  apply Subtype.ext
  change MulAut.conj c * action a (SemidirectProduct.inl s) * (MulAut.conj c)⁻¹=
    MulAut.conj (c*s*c⁻¹)
  rw [action_inl,map_mul,map_mul,map_inv]

theorem embedding_injective (c : S) (hcentre : Subgroup.center S=⊥)
    (houter : ∀ z, a z ∈ (MulAut.conj : S →* MulAut S).range → z=1) :
    Function.Injective (embedding a chi hchi c) := by
  intro x y h
  apply action_injective a hcentre houter
  exact congrArg Subtype.val ((MulAut.conj (inner chi c)).injective h)

/-- The images of all branch normals coincide with the SAME original inner
S in the full stabilizer; no normal-subgroup identification is postulated. -/
theorem original_normal_image (c : S) :
    (EvenDOriginalAmbientFibreR44.normal a).map (embedding a chi hchi c)=
      fullNormal chi := by
  apply le_antisymm
  · rintro y ⟨x,hx,rfl⟩
    obtain ⟨s,hs⟩ := (EvenDOriginalAmbientFibreR44.normalEquiv a).surjective ⟨x,hx⟩
    have hs' : SemidirectProduct.inl s=x := congrArg Subtype.val hs
    rw [← hs',embedding_inl]
    exact ⟨c*s*c⁻¹,rfl⟩
  · intro y hy
    obtain ⟨s,hs⟩ := hy
    refine ⟨SemidirectProduct.inl (c⁻¹*s*c),rfl,?_⟩
    rw [embedding_inl]
    have heq : c*(c⁻¹*s*c)*c⁻¹=s := by simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]
    rw [heq]
    exact Subtype.ext hs

end Feit.EvenDOriginalBranchEmbeddingR46
