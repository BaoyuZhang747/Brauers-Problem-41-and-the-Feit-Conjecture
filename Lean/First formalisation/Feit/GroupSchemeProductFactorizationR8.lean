import Feit.GroupSchemeFiniteProductGeometryR8
import Feit.GroupSchemeProductNormalizerR8

/-! Exact factorization through product group inclusions on every test
scheme, and invariance under an actual domain reparametrization. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeProductFactorizationR8
open HomogeneousQuotientFiniteProductR8 GroupSchemeFiniteProductGeometryR8
variable (k D : Type) [Field k] [Fintype D]
local instance overFiniteLimits : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
variable (G H : D → Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G d)

theorem product_factor_iff (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ (∏ᶜ G).X) :
    (∃a : T ⟶ (∏ᶜ H).X,a ≫ (inclusion k D G H i).hom.hom=g) ↔
    ∀d,∃x : T ⟶ (H d).X,x ≫ (i d).hom.hom=g ≫ (Pi.π G d).hom.hom := by
  have hi (d : D) : (inclusion k D G H i).hom.hom ≫ (Pi.π G d).hom.hom=
      (Pi.π H d).hom.hom ≫ (i d).hom.hom :=
    congrArg (fun f=>f.hom.hom) (inclusion_projection k D G H i d)
  constructor
  · rintro ⟨a,ha⟩ d
    refine ⟨a ≫ (Pi.π H d).hom.hom,?_⟩
    rw [Category.assoc,←hi,←Category.assoc,ha]
  · intro h
    choose x hx using h
    let a := Pi.lift x ≫ (overIso k D H).inv
    have hp (d : D) : a ≫ (Pi.π H d).hom.hom=x d := by
      rw [←overIso_projection k D H d]
      simp only [a,Category.assoc,Iso.inv_hom_id_assoc,Pi.lift_π]
    refine ⟨a,?_⟩
    apply GroupSchemeProductNormalizerR8.underlying_hom_ext k D G
    intro d
    rw [Category.assoc,hi,←Category.assoc,hp,hx]

theorem post_iso_factor_iff {C : Type*} [Category C] {T X Y Z : C}
    (i : X ⟶ Y) (e : Y ≅ Z) (g : T ⟶ Z) :
    (∃x : T ⟶ X,x ≫ i ≫ e.hom=g) ↔ ∃x : T ⟶ X,x ≫ i=g ≫ e.inv := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,?_⟩
    have h := congrArg (fun f=>f ≫ e.inv) hx
    simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using h
  · rintro ⟨x,hx⟩
    refine ⟨x,?_⟩
    rw [←Category.assoc,hx]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem pre_iso_factor_iff {C : Type*} [Category C] {T X Y : C}
    (i : X ⟶ Y) (e : X ≅ X) (g : T ⟶ Y) :
    (∃x : T ⟶ X,x ≫ e.hom ≫ i=g) ↔ ∃x : T ⟶ X,x ≫ i=g := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x ≫ e.hom,by simpa only [Category.assoc] using hx⟩
  · rintro ⟨x,hx⟩
    refine ⟨x ≫ e.inv,?_⟩
    simpa only [Category.assoc,Iso.inv_hom_id_assoc] using hx

theorem head_factor_iff {G H : Grp (Over (Spec (CommRingCat.of k)))}
    (j : H ⟶ G) (sigma : Aut G) (u : Aut H)
    (hs : j ≫ sigma.inv=u.inv ≫ j)
    (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    (∃x : T ⟶ H.X,x ≫ (j ≫ sigma.inv).hom.hom=g) ↔
      ∃x : T ⟶ H.X,x ≫ j.hom.hom=g := by
  have h : (j ≫ sigma.inv).hom.hom=u.inv.hom.hom ≫ j.hom.hom :=
    congrArg (fun f=>f.hom.hom) hs
  rw [h]
  exact pre_iso_factor_iff j.hom.hom
    ((Grp.forget (Over (Spec (CommRingCat.of k)))).mapIso u.symm) g

end Feit.GroupSchemeProductFactorizationR8
