import Feit.FinitePairedExtensionR7
import Feit.PairedSourceExtensionR7

/-! Actual finite corrected-word groups, with their literal action image.
The rational subgroup is the comap of the SAME algebraic M. This is a
special-group action construction, not a regular overgroup or series claim. -/
noncomputable section
namespace Feit.FinitePairedWordGroupsR7
open EmbeddedAutomorphismPairsR7 FinitePairedExtensionR7
variable {G H : Type*} [Group G] [Group H] (j : H→*G)

def inner (M : Subgroup G) : Subgroup (MulAut H) :=
  (M.comap j).map MulAut.conj

def B00 (M : Subgroup G) (t : pairs j) (z : H) : Subgroup (MulAut H) :=
  inner j M⊔Subgroup.zpowers (MulAut.conj z*finiteAction j t)

def B0 (M : Subgroup G) (a t : pairs j) (y z : H) : Subgroup (MulAut H) :=
  B00 j M t z⊔Subgroup.zpowers (MulAut.conj y*finiteAction j a)

theorem action_inner (M : Subgroup G) :
    ((M.comap j).map (SemidirectProduct.inl : H→*FiniteExtension j)).map (action j)=inner j M := by
  rw [Subgroup.map_map]
  apply congrArg (fun f : H→*MulAut H => (M.comap j).map f)
  apply MonoidHom.ext
  exact action_inl j

theorem action_middle (M : Subgroup G) (t r : pairs j) (z : H)
    (hr : finiteAction j r=1) :
    (TwoStepWordExtensionR7.middle ((M.comap j).map (SemidirectProduct.inl : H→*FiniteExtension j))
      (⟨z,t⟩ : FiniteExtension j) (⟨1,r⟩ : FiniteExtension j)).map (action j)=B00 j M t z := by
  rw [TwoStepWordExtensionR7.middle,Subgroup.map_sup,action_inner,MonoidHom.map_closure]
  simp only [Set.image_insert_eq,Set.image_singleton,action_element,hr,map_one,one_mul]
  rw [←Set.singleton_union,Subgroup.closure_union]
  simp only [←Subgroup.zpowers_eq_closure,Subgroup.zpowers_one_eq_bot,sup_bot_eq]
  rfl

theorem action_upper (M : Subgroup G) (a t r : pairs j) (y z : H)
    (hr : finiteAction j r=1) :
    (TwoStepWordExtensionR7.upper ((M.comap j).map (SemidirectProduct.inl : H→*FiniteExtension j))
      (⟨z,t⟩ : FiniteExtension j) (⟨1,r⟩ : FiniteExtension j)
      (⟨y,a⟩ : FiniteExtension j)).map (action j)=B0 j M a t y z := by
  rw [TwoStepWordExtensionR7.upper,Subgroup.map_sup,action_middle j M t r z hr,
    MonoidHom.map_zpowers,action_element]
  rfl

theorem inclusion_inner (M : Subgroup G) :
    ((M.comap j).map (SemidirectProduct.inl : H→*FiniteExtension j)).map (inclusion j)=
      PairedSourceExtensionR7.embedded j ((M.comap j).map j) := by
  simp only [PairedSourceExtensionR7.embedded,Subgroup.map_map]
  congr 1

theorem field_image {Q : Type*} [Group Q] (pi : MulAut H→*Q)
    (hinner : ∀v : H,pi (MulAut.conj v)=1) (M : Subgroup G)
    (a t : pairs j) (y z : H) (ht : pi (finiteAction j t)=1) :
    (B0 j M a t y z).map pi=Subgroup.zpowers (pi (finiteAction j a)) := by
  have hi : (inner j M).map pi=⊥ := by
    apply (Subgroup.map_eq_bot_iff _).mpr
    rintro x ⟨v,hv,rfl⟩
    exact hinner v
  rw [B0,B00,Subgroup.map_sup,Subgroup.map_sup,hi,MonoidHom.map_zpowers,
    MonoidHom.map_zpowers,map_mul,map_mul,hinner,hinner,ht,one_mul,one_mul,
    Subgroup.zpowers_one_eq_bot,bot_sup_eq,bot_sup_eq]

end Feit.FinitePairedWordGroupsR7
