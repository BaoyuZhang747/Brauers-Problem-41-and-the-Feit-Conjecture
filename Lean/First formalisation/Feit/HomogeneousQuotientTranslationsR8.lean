import Feit.SchemeGroupTranslationsR8

/-! Two-sided scheme translations descend through an actual homogeneous
quotient from a literal subgroup-conjugation square. These are structural
lemmas for specified maps; no normalization of a final manuscript subgroup
is assumed. Equality is proved by the quotient universal property, not by
surjectivity on arbitrary-algebra points.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientTranslationsR8
open AlgebraicSchemeActionR8 AlgebraicSchemeOrbitMapR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
universe u
variable (k : Type u) [Field k]
variable {G H : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G}

def Normalizes (b : base k ⟶ G.X) (s : H ⟶ H) : Prop :=
  s.hom.hom ≫ i.hom.hom =
    (baseMap k H.X ≫ b) * i.hom.hom * (baseMap k H.X ≫ b)⁻¹

theorem normalizes_point (b : base k ⟶ G.X) (s : H ⟶ H)
    (hs : Normalizes k (i:=i) b s) (T : Over (Spec (CommRingCat.of k))) (h : T ⟶ H.X) :
    (h ≫ s.hom.hom) ≫ i.hom.hom =
      (baseMap k T ≫ b) * (h ≫ i.hom.hom) * (baseMap k T ≫ b)⁻¹ := by
  have he := congrArg (fun f => h ≫ f) hs
  simpa only [Category.assoc,MonObj.comp_mul,GrpObj.comp_inv,
    baseMap_natural_assoc] using he

theorem normalizes_one : Normalizes k (i:=i) (1 : base k ⟶ G.X) (𝟙 H) := by
  simp [Normalizes,Grp.id_hom_hom,MonObj.comp_one]

theorem normalizes_inv (b : base k ⟶ G.X) (s : CategoryTheory.Aut H)
    (hs : Normalizes k (i:=i) b s.hom) : Normalizes k (i:=i) b⁻¹ s.inv := by
  have he := normalizes_point k b s.hom hs H.X s.inv.hom.hom
  have hi : (s.inv.hom.hom ≫ s.hom.hom.hom) ≫ i.hom.hom = i.hom.hom := by
    rw [← Grp.comp_hom_hom,s.inv_hom_id,Grp.id_hom_hom,Category.id_comp]
  rw [hi] at he
  change s.inv.hom.hom ≫ i.hom.hom = _
  simp only [GrpObj.comp_inv,inv_inv]
  calc
    s.inv.hom.hom ≫ i.hom.hom =
        (baseMap k H.X ≫ b)⁻¹ *
          ((baseMap k H.X ≫ b) * (s.inv.hom.hom ≫ i.hom.hom) *
            (baseMap k H.X ≫ b)⁻¹) * (baseMap k H.X ≫ b) := by group
    _ = (baseMap k H.X ≫ b)⁻¹ * i.hom.hom * (baseMap k H.X ≫ b) :=
      congrArg (fun f => (baseMap k H.X ≫ b)⁻¹ * f * (baseMap k H.X ≫ b)) he.symm

variable (Q : QuotientData k G H i)

theorem translate_invariant (a b : base k ⟶ G.X) (s : H ⟶ H)
    (hs : Normalizes k (i:=i) b s) :
    rightMultiply k G H i ≫ (SchemeGroupTranslationsR8.translate k G a b ≫ Q.quotientMap) =
      (prod.fst : G.X ⨯ H.X ⟶ G.X) ≫
        (SchemeGroupTranslationsR8.translate k G a b ≫ Q.quotientMap) := by
  change ((prod.fst * (prod.snd ≫ i.hom.hom)) ≫
    SchemeGroupTranslationsR8.translate k G a b) ≫ Q.quotientMap = _
  rw [← Category.assoc,SchemeGroupTranslationsR8.translate_point,
    SchemeGroupTranslationsR8.translate_point]
  have he : (baseMap k (G.X ⨯ H.X) ≫ a) *
      (prod.fst * (prod.snd ≫ i.hom.hom)) * (baseMap k (G.X ⨯ H.X) ≫ b)⁻¹ =
      ((baseMap k (G.X ⨯ H.X) ≫ a) * prod.fst *
        (baseMap k (G.X ⨯ H.X) ≫ b)⁻¹) *
        ((prod.snd ≫ s.hom.hom) ≫ i.hom.hom) := by
    rw [normalizes_point k b s hs]
    group
  rw [he]
  exact right_invariant_points k Q (G.X ⨯ H.X) _ (prod.snd ≫ s.hom.hom)

def translate (a b : base k ⟶ G.X) (s : H ⟶ H)
    (hs : Normalizes k (i:=i) b s) : Q.quotient ⟶ Q.quotient :=
  descend k Q Q.quotient (SchemeGroupTranslationsR8.translate k G a b ≫ Q.quotientMap)
    (translate_invariant k Q a b s hs)

theorem translate_fac (a b : base k ⟶ G.X) (s : H ⟶ H)
    (hs : Normalizes k (i:=i) b s) :
    Q.quotientMap ≫ translate k Q a b s hs =
      SchemeGroupTranslationsR8.translate k G a b ≫ Q.quotientMap :=
  descend_fac k Q Q.quotient _ (translate_invariant k Q a b s hs)

theorem translate_point (a b : base k ⟶ G.X) (s : H ⟶ H)
    (hs : Normalizes k (i:=i) b s) (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    (g ≫ Q.quotientMap) ≫ translate k Q a b s hs =
      ((baseMap k T ≫ a) * g * (baseMap k T ≫ b)⁻¹) ≫ Q.quotientMap := by
  rw [Category.assoc,translate_fac,← Category.assoc,SchemeGroupTranslationsR8.translate_point]

theorem translate_one (s : H ⟶ H) (hs : Normalizes k (i:=i) (1 : base k ⟶ G.X) s) :
    translate k Q 1 1 s hs = 𝟙 Q.quotient := by
  apply hom_ext k Q Q.quotient
  rw [translate_fac,SchemeGroupTranslationsR8.translate_one,Category.id_comp,Category.comp_id]

theorem translate_comp (a b c d : base k ⟶ G.X) (s t v : H ⟶ H)
    (hs : Normalizes k (i:=i) b s) (ht : Normalizes k (i:=i) d t)
    (hv : Normalizes k (i:=i) (d*b) v) :
    translate k Q a b s hs ≫ translate k Q c d t ht =
      translate k Q (c*a) (d*b) v hv := by
  apply hom_ext k Q Q.quotient
  rw [← Category.assoc,translate_fac,Category.assoc,translate_fac,
    ← Category.assoc,SchemeGroupTranslationsR8.translate_comp,translate_fac]

end Feit.HomogeneousQuotientTranslationsR8
