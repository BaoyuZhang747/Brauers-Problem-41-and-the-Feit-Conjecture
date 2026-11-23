import Feit.HomogeneousLangTranslationActionR8
import Feit.GroupSchemeTranslationNaturalityR8
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.GroupTheory.SemidirectProduct

/-! Actual finite translation and rotation actions on the raw Lang inverse
image. Every equality is a scheme-morphism equality; no quotient variety or
action detected only on points is used. The final application supplies the
literal product group, constant radical and coordinate rotation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.F4RawLangActionR35

section Pullback
variable {C : Type*} [Category C] {X U Z : C} (f : X ⟶ Z) (g : U ⟶ Z)
  [HasPullback f g] {H : Type*} [Group H]
  (a : H →* Aut X) (b : H →* Aut U) (c : H →* Aut Z)
  (ha : ∀ h, f ≫ (c h).hom = (a h).hom ≫ f)
  (hb : ∀ h, g ≫ (c h).hom = (b h).hom ≫ g)

def pullbackAction : H →* Aut (pullback f g) where
  toFun h := by
    letI : IsIso (a h).hom := Iso.isIso_hom (a h)
    letI : IsIso (b h).hom := Iso.isIso_hom (b h)
    letI : IsIso (c h).hom := Iso.isIso_hom (c h)
    exact asIso (pullback.map f g f g (a h).hom (b h).hom (c h).hom (ha h) (hb h))
  map_one' := by
    apply Aut.ext
    change pullback.map f g f g (a 1).hom (b 1).hom (c 1).hom (ha 1) (hb 1) = 𝟙 _
    apply pullback.hom_ext
    · rw [pullback.map, pullback.lift_fst, Category.id_comp, map_one]
      change pullback.fst f g ≫ 𝟙 X = pullback.fst f g
      exact Category.comp_id _
    · rw [pullback.map, pullback.lift_snd, Category.id_comp, map_one]
      change pullback.snd f g ≫ 𝟙 U = pullback.snd f g
      exact Category.comp_id _
  map_mul' h k := by
    apply Aut.ext
    change pullback.map f g f g (a (h*k)).hom (b (h*k)).hom (c (h*k)).hom (ha (h*k)) (hb (h*k)) =
      pullback.map f g f g (a k).hom (b k).hom (c k).hom (ha k) (hb k) ≫
        pullback.map f g f g (a h).hom (b h).hom (c h).hom (ha h) (hb h)
    rw [pullback.map_comp]
    simp only [map_mul, Aut.Aut_mul_def]
    rfl

theorem pullbackAction_fst (h : H) :
    (pullbackAction f g a b c ha hb h).hom ≫ pullback.fst f g =
      pullback.fst f g ≫ (a h).hom := pullback.lift_fst _ _ _
end Pullback

open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
variable (k : Type) [Field k]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

variable {G U : Grp (Over (Spec (CommRingCat.of k)))}
  (i : U ⟶ G) (F : G ⟶ G)

def langMap : G.X ⟶ G.X := (𝟙 G.X)⁻¹ * F.hom.hom

theorem lang_translation (a b : base k ⟶ G.X)
    (ha : a ≫ F.hom.hom = a) (hb : b ≫ F.hom.hom = b) :
    SchemeGroupTranslationsR8.translate k G a b ≫ langMap k F =
      langMap k F ≫ SchemeGroupTranslationsR8.translate k G b b := by
  simp only [langMap, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id]
  rw [GroupSchemeTranslationNaturalityR8.fixed k F a b ha hb]
  rw [SchemeGroupTranslationsR8.translate_point, SchemeGroupTranslationsR8.translate_point]
  unfold SchemeGroupTranslationsR8.translate
  group

theorem lang_automorphism (c : Aut G) (hc : c.hom ≫ F = F ≫ c.hom) :
    c.hom.hom.hom ≫ langMap k F = langMap k F ≫ c.hom.hom.hom := by
  have h := congrArg (fun z : G ⟶ G => z.hom.hom) hc
  change c.hom.hom.hom ≫ F.hom.hom = F.hom.hom ≫ c.hom.hom.hom at h
  simp only [langMap, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id,
    MonObj.mul_comp, GrpObj.inv_comp, Category.id_comp]
  rw [h]

variable {N M : Type} [Group N] [Group M]
  (a : N →* (base k ⟶ G.X)) (b : M →* (base k ⟶ G.X))
  (v : M →* Aut U)
  (hv : ∀ m, Normalizes k (i:=i) (b m) (v m).hom)
  (ha : ∀ n, a n ≫ F.hom.hom = a n) (hb : ∀ m, b m ≫ F.hom.hom = b m)

def normalAction : (N × M) →* Aut (pullback (langMap k F) i.hom.hom) :=
  pullbackAction (langMap k F) i.hom.hom
    ((SchemeGroupTranslationsR8.action k G).comp (a.prodMap b))
    ((Functor.mapAut U (Grp.forget (Over (Spec (CommRingCat.of k))))).comp (v.comp (MonoidHom.snd N M)))
    ((SchemeGroupTranslationsR8.action k G).comp ((b.comp (MonoidHom.snd N M)).prod
      (b.comp (MonoidHom.snd N M))))
    (fun x => (lang_translation k F (a x.1) (b x.2) (ha x.1) (hb x.2)).symm)
    (fun x => by
      change i.hom.hom ≫ SchemeGroupTranslationsR8.translate k G (b x.2) (b x.2) =
        (v x.2).hom.hom.hom ≫ i.hom.hom
      rw [SchemeGroupTranslationsR8.translate_point]
      exact (hv x.2).symm)

theorem normalAction_fst (x : N × M) :
    (normalAction k i F a b v hv ha hb x).hom ≫ pullback.fst (langMap k F) i.hom.hom =
      pullback.fst (langMap k F) i.hom.hom ≫
        SchemeGroupTranslationsR8.translate k G (a x.1) (b x.2) :=
  pullbackAction_fst _ _ _ _ _ _ _ x

variable {K : Type} [Group K] (c : K →* Aut G) (u : K →* Aut U)
  (hu : ∀ z, i ≫ (c z).hom = (u z).hom ≫ i)
  (hc : ∀ z, (c z).hom ≫ F = F ≫ (c z).hom)

def automorphismAction : K →* Aut (pullback (langMap k F) i.hom.hom) :=
  pullbackAction (langMap k F) i.hom.hom
    ((Functor.mapAut G (Grp.forget (Over (Spec (CommRingCat.of k))))).comp c)
    ((Functor.mapAut U (Grp.forget (Over (Spec (CommRingCat.of k))))).comp u)
    ((Functor.mapAut G (Grp.forget (Over (Spec (CommRingCat.of k))))).comp c)
    (fun z => (lang_automorphism k F (c z) (hc z)).symm)
    (fun z => congrArg (fun q : U ⟶ G => q.hom.hom) (hu z))

theorem automorphismAction_fst (z : K) :
    (automorphismAction k i F c u hu hc z).hom ≫ pullback.fst (langMap k F) i.hom.hom =
      pullback.fst (langMap k F) i.hom.hom ≫ (c z).hom.hom.hom :=
  pullbackAction_fst _ _ _ _ _ _ _ z

variable [Mono i.hom.hom] (phi : K →* MulAut (N × M))
  (hca : ∀ z x, a ((phi z x).1) = a x.1 ≫ (c z).hom.hom.hom)
  (hcb : ∀ z x, b ((phi z x).2) = b x.2 ≫ (c z).hom.hom.hom)

include hca hcb in
theorem action_covariance (z : K) :
    (normalAction k i F a b v hv ha hb).comp (phi z).toMonoidHom =
      (MulAut.conj (automorphismAction k i F c u hu hc z)).toMonoidHom.comp
        (normalAction k i F a b v hv ha hb) := by
  apply MonoidHom.ext
  intro x
  change normalAction k i F a b v hv ha hb (phi z x) =
    automorphismAction k i F c u hu hc z * normalAction k i F a b v hv ha hb x *
      (automorphismAction k i F c u hu hc z)⁻¹
  apply eq_mul_inv_iff_mul_eq.mpr
  apply Aut.ext
  apply (cancel_mono (pullback.fst (langMap k F) i.hom.hom)).mp
  change ((automorphismAction k i F c u hu hc z).hom ≫
      (normalAction k i F a b v hv ha hb (phi z x)).hom) ≫ _ =
    ((normalAction k i F a b v hv ha hb x).hom ≫
      (automorphismAction k i F c u hu hc z).hom) ≫ _
  conv_lhs =>
    rw [Category.assoc, normalAction_fst, ← Category.assoc, automorphismAction_fst]
  conv_rhs =>
    rw [Category.assoc, automorphismAction_fst, ← Category.assoc, normalAction_fst]
  simp only [Category.assoc]
  congr 1
  rw [hca, hcb]
  exact (GroupSchemeTranslationNaturalityR8.natural k (c z).hom (a x.1) (b x.2)).symm

/-- The literal finite semidirect action, including both translations and rotation. -/
def action : ((N × M) ⋊[phi] K) →* Aut (pullback (langMap k F) i.hom.hom) :=
  SemidirectProduct.lift (normalAction k i F a b v hv ha hb)
    (automorphismAction k i F c u hu hc)
    (action_covariance k i F a b v hv ha hb c u hu hc phi hca hcb)

theorem action_on_raw (x : (N × M) ⋊[phi] K) :
    (action k i F a b v hv ha hb c u hu hc phi hca hcb x).hom ≫
        pullback.fst (langMap k F) i.hom.hom =
      pullback.fst (langMap k F) i.hom.hom ≫ (c x.right).hom.hom.hom ≫
        SchemeGroupTranslationsR8.translate k G (a x.left.1) (b x.left.2) := by
  change ((automorphismAction k i F c u hu hc x.right).hom ≫
    (normalAction k i F a b v hv ha hb x.left).hom) ≫ _ = _
  rw [Category.assoc, normalAction_fst, ← Category.assoc, automorphismAction_fst,
    Category.assoc]

end Feit.F4RawLangActionR35
