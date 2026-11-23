import Feit.E7OrderSixOriginalLowerGeometryR48

/-! The actual faithful order-six lower line on the original subgroup image.
The coordinate line is constructed internally, then transported through the
same injective torus/SL3 map. Its exact normal field, full field bound and
central scalar survive on the literal original intersection. The original
embedding, quotient-membership and centralizer coordinate dictionaries are
precise structural source inputs; no matched-pair or field output is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalLowerTransportR48
open CyclicAutomorphismAmbient E7OrderSixOriginalLowerLineR48 CyclicCarrierValueField

variable {A G C : Type} [Group A] [CommGroup G] [CommGroup C]
  [Finite G] [Finite C]
  (phi : MulAut (G × (C × C))) (i : Ambient phi →* A) (hi : Function.Injective i)

def lineOnRange (Y0 : Ambient phi →* ℂˣ) : i.range →* ℂˣ :=
  Y0.comp (MonoidHom.ofInjective hi).symm.toMonoidHom

theorem lineOnRange_apply (Y0 : Ambient phi →* ℂˣ) (w : Ambient phi) :
    lineOnRange phi i hi Y0 ⟨i w,⟨w,rfl⟩⟩=Y0 w := by
  change Y0 ((MonoidHom.ofInjective hi).symm ((MonoidHom.ofInjective hi) w))=Y0 w
  rw [MulEquiv.symm_apply_apply]

variable (N : Subgroup A)
  (hNormal : ∀ w : Ambient phi, i w ∈ N ↔ w.right=1 ∧ w.left.2.1=w.left.2.2^2)
  (hnoncomm : ¬ IsMulCommutative N)
  (scalar : Subgroup.centralizer (N : Set A) →* C)
  (hScalar : ∀ z : Subgroup.centralizer (N : Set A),
    i (SemidirectProduct.inl (1,1,scalar z))=(z : A))
  (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (b : ℕ) (hb : 0<b) (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) b)
  (horder : orderOf g=b) (lambda : C →* ℂˣ)
  (hlambda : ∀ c : C, (lambda c : ℂ)^b=1)
  (p : ℕ) (hphi : ∀ x : G × (C × C), phi x=(x.1,x.2.1^p,x.2.2^p))
  (hfixed : ∀ c : C, lambda (c^p)=lambda c)

include hi hNormal hnoncomm hScalar hb hlambda hphi hfixed in
theorem original_lower_on_image :
    ∃ hC : Subgroup.centralizer (N : Set A) ≤ i.range,
      ∃ Y : i.range →* ℂˣ,
        N ⊓ i.range<N ∧
        characterField (fun m : (N ⊓ i.range : Subgroup A) =>
          (Y ⟨m,m.property.2⟩ : ℂ))=cyclotomicField b ∧
        characterField (fun h : i.range => (Y h : ℂ))≤cyclotomicField b ∧
        (∀ z : Subgroup.centralizer (N : Set A), Y ⟨z,hC z.property⟩=lambda (scalar z)) ∧
        (∀ c : G, ∀ x y : C,
          Y ⟨i (SemidirectProduct.inl (c,x,y)),⟨SemidirectProduct.inl (c,x,y),rfl⟩⟩=
            cyclicLine g hg zeta hzeta horder c * lambda y) := by
  let Y0 := Classical.choose
    (original_lower_line g hg b hb zeta hzeta horder lambda hlambda phi p hphi hfixed)
  have hY0 := Classical.choose_spec
    (original_lower_line g hg b hb zeta hzeta horder lambda hlambda phi p hphi hfixed)
  obtain ⟨hbase,hactor,hscalar,hprimitive,hnormal,hfull⟩ := hY0
  let Y := lineOnRange phi i hi Y0
  let eM := E7OrderSixOriginalLowerGeometryR48.normalEquiv N phi i hi hNormal
  have hv (x : G × C) : Y ⟨(eM x).val,(eM x).property.2⟩=
      Y0 (SemidirectProduct.inl (normalCoordinates (G := G) (C := C) x)) := by
    exact lineOnRange_apply phi i hi Y0 _
  have hnormalY : characterField (fun m : (N ⊓ i.range : Subgroup A) =>
      (Y ⟨m,m.property.2⟩ : ℂ))=cyclotomicField b := by
    have he := characterField_comp_eq_of_surjective
      (fun m : (N ⊓ i.range : Subgroup A) => (Y ⟨m,m.property.2⟩ : ℂ)) eM eM.surjective
    have hf : ((fun m : (N ⊓ i.range : Subgroup A) => (Y ⟨m,m.property.2⟩ : ℂ)) ∘ eM)=
        fun x : G × C => (Y0 (SemidirectProduct.inl (normalCoordinates (G := G) (C := C) x)) : ℂ) :=
      funext (fun x => congrArg Units.val (hv x))
    rw [hf] at he
    exact he.symm.trans hnormal
  have hfullY : characterField (fun h : i.range => (Y h : ℂ))≤cyclotomicField b := by
    change characterField ((fun w : Ambient phi => (Y0 w : ℂ)) ∘ (MonoidHom.ofInjective hi).symm)≤_
    rw [characterField_comp_eq_of_surjective _ _ (MonoidHom.ofInjective hi).symm.surjective]
    exact hfull
  have hC := E7OrderSixOriginalLowerGeometryR48.original_centralizer_in_lower N phi i scalar hScalar
  refine ⟨hC,Y,E7OrderSixOriginalLowerGeometryR48.original_lower_proper N phi i hi hNormal hnoncomm,
    hnormalY,hfullY,?_,?_⟩
  · intro z
    have he : (⟨z,hC z.property⟩ : i.range)=
        ⟨i (SemidirectProduct.inl (1,1,scalar z)),⟨SemidirectProduct.inl (1,1,scalar z),rfl⟩⟩ :=
      Subtype.ext (hScalar z).symm
    rw [he]
    exact (lineOnRange_apply phi i hi Y0 _).trans (hscalar (scalar z))
  · intro c x y
    exact (lineOnRange_apply phi i hi Y0 _).trans (hbase c x y)

end Feit.E7OrderSixOriginalLowerTransportR48
