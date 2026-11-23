import Feit.SchemeImageAutomorphismR8
import Feit.AlgebraicHomogeneousQuotientStatementR8
import Feit.SchemeAutomorphismRestrictionR8

/-! Schematic-image covariance for actual group schemes. A specified closed
image inherits an actual group automorphism from an equivariant source map.
The group laws follow through the monic inclusion. Families are coherent by
uniqueness, not by an additional choice-compatibility premise. -/

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.GroupSchemeImageAutomorphismR8
universe v u

private theorem factor_isMonHom {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]
    {M N G : Grp D} (j : N ⟶ G) [Mono j.hom.hom] (a : M ⟶ G)
    (f : M.X ⟶ N.X) (hf : f ≫ j.hom.hom = a.hom.hom) : IsMonHom f := by
  constructor
  · apply (cancel_mono j.hom.hom).mp
    simpa only [Category.assoc,hf,IsMonHom.one_hom]
  · apply (cancel_mono j.hom.hom).mp
    calc
      (μ[M.X] ≫ f) ≫ j.hom.hom = μ[M.X] ≫ a.hom.hom := by rw [Category.assoc,hf]
      _ = (a.hom.hom ⊗ₘ a.hom.hom) ≫ μ[G.X] := IsMonHom.mul_hom _
      _ = (f ⊗ₘ f) ≫ μ[N.X] ≫ j.hom.hom := by
        rw [IsMonHom.mul_hom (f := j.hom.hom),←Category.assoc,tensorHom_comp_tensorHom,hf]
      _ = ((f ⊗ₘ f) ≫ μ[N.X]) ≫ j.hom.hom := by simp only [Category.assoc]

variable (k : Type u) [Field k]
variable {G H V : Grp (Over (Spec (CommRingCat.of k)))} (f : H ⟶ G) (j : V ⟶ G)
variable [IsClosedImmersion j.hom.hom.left]
variable (hf : f.hom.hom.left.ker = j.hom.hom.left.ker)
variable (a : G ≅ G) (s : H ≅ H) (hs : f ≫ a.hom = s.hom ≫ f)

def schemeIso {A B : Grp (Over (Spec (CommRingCat.of k)))} (e : A ≅ B) :
    A.X.left ≅ B.X.left :=
  (Over.forget (Spec (CommRingCat.of k))).mapIso
    ((Grp.forget (Over (Spec (CommRingCat.of k)))).mapIso e)

include hs in
private theorem underlying_square :
    f.hom.hom.left ≫ (schemeIso k a).hom = (schemeIso k s).hom ≫ f.hom.hom.left :=
  congrArg (fun g => g.hom.hom.left) hs

def restrictedSchemeIso : V.X.left ≅ V.X.left :=
  SchemeImageAutomorphismR8.automorphism f.hom.hom.left j.hom.hom.left hf
    (schemeIso k a) (schemeIso k s) (underlying_square k f a s hs)

theorem restrictedSchemeIso_square :
    (restrictedSchemeIso k f j hf a s hs).hom ≫ j.hom.hom.left =
      j.hom.hom.left ≫ a.hom.hom.hom.left :=
  SchemeImageAutomorphismR8.automorphism_square f.hom.hom.left j.hom.hom.left hf
    (schemeIso k a) (schemeIso k s) (underlying_square k f a s hs)

def overIso : V.X ≅ V.X :=
  Over.isoMk (restrictedSchemeIso k f j hf a s hs) (by
    calc
      (restrictedSchemeIso k f j hf a s hs).hom ≫ V.X.hom =
          (restrictedSchemeIso k f j hf a s hs).hom ≫ (j.hom.hom.left ≫ G.X.hom) :=
        congrArg (fun g => (restrictedSchemeIso k f j hf a s hs).hom ≫ g) j.hom.hom.w.symm
      _ = (j.hom.hom.left ≫ a.hom.hom.hom.left) ≫ G.X.hom := by
        rw [←Category.assoc,restrictedSchemeIso_square]
      _ = V.X.hom := by rw [Category.assoc,a.hom.hom.hom.w,j.hom.hom.w])

theorem overIso_square : (overIso k f j hf a s hs).hom ≫ j.hom.hom =
    j.hom.hom ≫ a.hom.hom.hom := by
  apply Over.OverMorphism.ext
  exact restrictedSchemeIso_square k f j hf a s hs

theorem inclusion_mono_over : Mono j.hom.hom := by
  constructor
  intro T x y h
  apply Over.OverMorphism.ext
  apply (cancel_mono j.hom.hom.left).mp
  exact congrArg (fun g => g.left) h

theorem inclusion_mono : Mono j := by
  letI := inclusion_mono_over k j
  constructor
  intro T x y h
  apply Grp.hom_ext
  apply (cancel_mono j.hom.hom).mp
  exact congrArg (fun g => g.hom.hom) h

def automorphism : V ≅ V := by
  letI := inclusion_mono_over k j
  letI := factor_isMonHom j (j ≫ a.hom) (overIso k f j hf a s hs).hom
    (overIso_square k f j hf a s hs)
  exact Grp.mkIso (overIso k f j hf a s hs) (IsMonHom.one_hom _) (IsMonHom.mul_hom _)

theorem automorphism_square : (automorphism k f j hf a s hs).hom ≫ j = j ≫ a.hom := by
  apply Grp.hom_ext
  exact overIso_square k f j hf a s hs

theorem automorphism_unique (b : V ≅ V) (hb : b.hom ≫ j = j ≫ a.hom) :
    b = automorphism k f j hf a s hs := by
  letI := inclusion_mono k j
  apply Iso.ext
  apply (cancel_mono j).mp
  exact hb.trans (automorphism_square k f j hf a s hs).symm

variable {B : Type*} [Group B]

def action (a : B →* CategoryTheory.Aut G) (s : B → CategoryTheory.Aut H)
    (hs : ∀ b, f ≫ (a b).hom = (s b).hom ≫ f) : B →* CategoryTheory.Aut V := by
  letI := inclusion_mono k j
  exact SchemeAutomorphismRestrictionR8.action j a
    (fun b => ⟨automorphism k f j hf (a b) (s b) (hs b),
      (automorphism_square k f j hf (a b) (s b) (hs b)).symm⟩)

theorem action_square (a : B →* CategoryTheory.Aut G) (s : B → CategoryTheory.Aut H)
    (hs : ∀ b, f ≫ (a b).hom = (s b).hom ≫ f) (b : B) :
    j ≫ (a b).hom = (action k f j hf a s hs b).hom ≫ j := by
  letI := inclusion_mono k j
  exact SchemeAutomorphismRestrictionR8.action_square j a
    (fun b => ⟨automorphism k f j hf (a b) (s b) (hs b),
      (automorphism_square k f j hf (a b) (s b) (hs b)).symm⟩) b

end Feit.GroupSchemeImageAutomorphismR8
