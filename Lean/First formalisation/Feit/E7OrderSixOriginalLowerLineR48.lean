import Feit.CyclicCarrierValueField
import Feit.CyclicAutomorphismCharacters

/-! The faithful order-six lower line on the manuscript coordinates.
The normal embedding is (c,t) -> (c,t^2,t); the scalar torus is
(1,1,t). A primitive value at c_b forces the exact normal field K,
while the central character has order dividing b and is field-fixed.
The retained semidirect lift extends the line with actor value one.
Original torus/SL3 embedding, disjointness and properness remain structural
source obligations; no Lie-group conclusion is asserted by coordinates alone. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalLowerLineR48
open CyclicAutomorphismAmbient CyclicCarrierValueField

variable {G C : Type} [Group G] [CommGroup C] [Finite G] [Finite C]
  (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (b : ℕ) (hb : 0 < b) (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) b)
  (horder : orderOf g=b) (lambda : C →* ℂˣ)
  (hlambda : ∀ c : C, (lambda c : ℂ)^b=1)

/-- The literal normal torus coordinate x=y^2. -/
def normalCoordinates : G × C →* G × (C × C) :=
  (MonoidHom.id G).prodMap ((powMonoidHom (α := C) 2).prod (MonoidHom.id C))

def baseLine : G × (C × C) →* ℂˣ :=
  (cyclicLine g hg zeta hzeta horder).coprod (lambda.comp (MonoidHom.snd C C))

theorem baseLine_apply (c : G) (x y : C) :
    baseLine g hg b zeta hzeta horder lambda (c,x,y)=
      cyclicLine g hg zeta hzeta horder c * lambda y := rfl

include hb hlambda in
theorem normal_line_field :
    characterField (fun x : G × C =>
      (baseLine g hg b zeta hzeta horder lambda (normalCoordinates x) : ℂ))=cyclotomicField b := by
  have he : (baseLine g hg b zeta hzeta horder lambda).comp normalCoordinates=
      (cyclicLine g hg zeta hzeta horder).coprod lambda := rfl
  have hL : characterField (fun c : C => (lambda c : ℂ)) ≤ cyclotomicField b :=
    characterField_le_iff.mpr (fun c => mem_cyclotomicField_of_pow_eq_one (hlambda c))
  change characterField (fun x => (((baseLine g hg b zeta hzeta horder lambda).comp normalCoordinates) x : ℂ))=_
  rw [he,coprod_field,cyclicLine_field g hg hb zeta hzeta horder]
  exact sup_eq_left.mpr hL

variable (phi : MulAut (G × (C × C))) (p : ℕ)
  (hphi : ∀ x : G × (C × C), phi x=(x.1,x.2.1^p,x.2.2^p))
  (hfixed : ∀ c : C, lambda (c^p)=lambda c)

include hphi hfixed in
theorem base_line_fixed (x : G × (C × C)) :
    baseLine g hg b zeta hzeta horder lambda (phi x)=
      baseLine g hg b zeta hzeta horder lambda x := by
  rw [hphi]
  change cyclicLine g hg zeta hzeta horder x.1 * lambda (x.2.2^p)=
    cyclicLine g hg zeta hzeta horder x.1 * lambda x.2.2
  rw [hfixed]

local notation "normalIn" => (SemidirectProduct.inl : G × (C × C) →* Ambient phi)
local notation "actorIn" => (SemidirectProduct.inr : Subgroup.zpowers phi →* Ambient phi)

include hphi hfixed in
private theorem exists_invariant_lift :
    ∃ Y : Ambient phi →* ℂˣ, ∀ a : Ambient phi,
      Y a=baseLine g hg b zeta hzeta horder lambda a.left := by
  let ell := baseLine g hg b zeta hzeta horder lambda
  let chi := Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofLinearCharacter ell)
  have hchi (x : G × (C × C)) : chi x=(ell x : ℂ) :=
    OrdinaryIrreducibleCharacter.ofLinearCharacter_character ell x
  have hchiF : ∀ x, chi (phi x)=chi x := by
    intro x
    rw [hchi,hchi]
    exact congrArg Units.val (base_line_fixed g hg b zeta hzeta horder lambda phi p hphi hfixed x)
  have hinv (a : Subgroup.zpowers phi) (x : G × (C × C)) : ell (a.val x)=ell x := by
    apply Units.ext
    simpa only [hchi] using character_zpowers_invariant phi chi hchiF a x
  have hcompat (a : Subgroup.zpowers phi) :
      ell.comp a.val.toMonoidHom=(MulAut.conj ((1 : Subgroup.zpowers phi →* ℂˣ) a)).toMonoidHom.comp ell := by
    apply MonoidHom.ext
    intro x
    simpa only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MonoidHom.one_apply,
      MulAut.conj_apply,one_mul,inv_one,mul_one] using hinv a x
  let Y : Ambient phi →* ℂˣ := SemidirectProduct.lift ell (1 : Subgroup.zpowers phi →* ℂˣ) hcompat
  have hY (a : Ambient phi) : Y a=ell a.left := by
    change ell a.left * (1 : Subgroup.zpowers phi →* ℂˣ) a.right=ell a.left
    simp
  exact ⟨Y,hY⟩

include hb hlambda hphi hfixed in
theorem original_lower_line :
    ∃ Y : Ambient phi →* ℂˣ,
      (∀ c : G, ∀ x y : C, Y (normalIn (c,x,y))=
        cyclicLine g hg zeta hzeta horder c * lambda y) ∧
      (∀ a : Subgroup.zpowers phi, Y (actorIn a)=1) ∧
      (∀ c : C, Y (normalIn (1,1,c))=lambda c) ∧
      Y (normalIn (g,1,1))=zeta ∧
      characterField (fun x : G × C => (Y (normalIn (normalCoordinates (G := G) (C := C) x)) : ℂ))=
        cyclotomicField b ∧
      characterField (fun a : Ambient phi => (Y a : ℂ)) ≤ cyclotomicField b := by
  let ell := baseLine g hg b zeta hzeta horder lambda
  obtain ⟨Y,hY⟩ := exists_invariant_lift g hg b zeta hzeta horder lambda phi p hphi hfixed
  refine ⟨Y,?_,?_,?_,?_,?_,?_⟩
  · intro c x y
    rw [hY]
    rfl
  · intro a
    rw [hY]
    exact ell.map_one
  · intro c
    rw [hY]
    change cyclicLine g hg zeta hzeta horder 1 * lambda c=lambda c
    rw [map_one,one_mul]
  · rw [hY]
    change cyclicLine g hg zeta hzeta horder g * lambda 1=zeta
    rw [cyclicLine_generator,map_one,mul_one]
  · simp only [hY]
    exact normal_line_field g hg b hb zeta hzeta horder lambda hlambda
  · apply characterField_le_iff.mpr
    intro a
    rw [hY]
    change (cyclicLine g hg zeta hzeta horder a.left.1 : ℂ) *
      (lambda a.left.2.2 : ℂ) ∈ cyclotomicField b
    apply IntermediateField.mul_mem
    · rw [← cyclicLine_field g hg hb zeta hzeta horder]
      exact mem_characterField (fun x => (cyclicLine g hg zeta hzeta horder x : ℂ)) _
    · exact mem_cyclotomicField_of_pow_eq_one (hlambda _)

end Feit.E7OrderSixOriginalLowerLineR48
