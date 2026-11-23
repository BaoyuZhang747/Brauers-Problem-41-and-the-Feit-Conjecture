import Feit.SpecialLinearConjugateAmbientSchemeR8
import Feit.SchemeAutomorphismRestrictionR8

/-! Restriction to the same conjugated equality-weight Levi scheme.
Literal preservation over every test algebra supplies a factorization at the
universal affine point. Monicity then proves the group laws and uniqueness.
No restriction morphism or compatibility square is supplied as an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearLeviRestrictionR8
universe v u

private theorem factor_isMonHom {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D]
    {M N G : Grp D} (j : N ⟶ G) [Mono j.hom.hom] (a : M ⟶ G)
    (f : M.X ⟶ N.X) (hf : f ≫ j.hom.hom = a.hom.hom) : IsMonHom f := by
  constructor
  · apply (cancel_mono j.hom.hom).mp
    simpa only [Category.assoc,hf,IsMonHom.one_hom]
  · apply (cancel_mono j.hom.hom).mp
    calc
      (μ[M.X] ≫ f) ≫ j.hom.hom = μ[M.X] ≫ a.hom.hom := by
        rw [Category.assoc,hf]
      _ = (a.hom.hom ⊗ₘ a.hom.hom) ≫ μ[G.X] := IsMonHom.mul_hom _
      _ = (f ⊗ₘ f) ≫ μ[N.X] ≫ j.hom.hom := by
        rw [IsMonHom.mul_hom (f := j.hom.hom),←Category.assoc,
          tensorHom_comp_tensorHom,hf]
      _ = ((f ⊗ₘ f) ≫ μ[N.X]) ≫ j.hom.hom := by simp only [Category.assoc]

open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerSchemeR6
open SpecialLinearWeightBlocksR6 SpecialLinearAmbientSchemeR6
open GeneralLinearInnerSchemeR7
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (C : Matrix.GeneralLinearGroup I K)
local instance specialCommRing : CommRing (SpecialRing K I w) := inferInstance
local instance specialAlgebra : Algebra K (SpecialRing K I w) := inferInstance

theorem inclusion_mono_over : Mono (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom := by
  letI := SpecialLinearConjugateAmbientSchemeR8.inclusion_isClosedImmersion K I w C
  constructor
  intro Z f g h
  apply Over.OverMorphism.ext
  apply (cancel_mono (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom.left).mp
  exact congrArg (fun k => k.left) h

theorem inclusion_mono : Mono (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C) := by
  letI := inclusion_mono_over K I w C
  constructor
  intro Z f g h
  apply Grp.hom_ext
  apply (cancel_mono (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom).mp
  simpa only [Grp.comp_hom_hom] using congrArg (fun k => k.hom.hom) h

def Preserves (a : End (specialGroup K I (fun _ => 0))) : Prop :=
  ∀ (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X),
    (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I C A)).symm
      (ambientPointEquiv K I A
        (f ≫ (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom ≫ a.hom.hom)) ∈
      specialCentralizer I w A

private theorem exists_underlying (a : End (specialGroup K I (fun _ => 0)))
    (ha : Preserves K I w C a) :
    ∃ f : (specialGroup K I w).X ⟶ (specialGroup K I w).X,
      f ≫ (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom =
        (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom ≫ a.hom.hom := by
  let A : CommAlgCat.{u} K := CommAlgCat.of K (SpecialRing K I w)
  let p : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X := 𝟙 _
  obtain ⟨f,hf⟩ := (SpecialLinearConjugateAmbientSchemeR8.factors_iff K I w C A
    (p ≫ (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom ≫ a.hom.hom)).mpr
      (ha A p)
  exact ⟨f,by simpa only [p,Category.id_comp] using hf⟩

def underlyingRestriction (a : End (specialGroup K I (fun _ => 0)))
    (ha : Preserves K I w C a) : (specialGroup K I w).X ⟶ (specialGroup K I w).X :=
  Classical.choose (exists_underlying K I w C a ha)

theorem underlyingRestriction_square (a : End (specialGroup K I (fun _ => 0)))
    (ha : Preserves K I w C a) :
    underlyingRestriction K I w C a ha ≫
      (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom =
    (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom ≫ a.hom.hom :=
  Classical.choose_spec (exists_underlying K I w C a ha)

def restrict (a : End (specialGroup K I (fun _ => 0))) (ha : Preserves K I w C a) :
    End (specialGroup K I w) := by
  letI := inclusion_mono_over K I w C
  letI := factor_isMonHom (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C)
    (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C ≫ a)
    (underlyingRestriction K I w C a ha) (underlyingRestriction_square K I w C a ha)
  exact Grp.homMk (underlyingRestriction K I w C a ha)

theorem restrict_square (a : End (specialGroup K I (fun _ => 0)))
    (ha : Preserves K I w C a) :
    restrict K I w C a ha ≫ SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C =
      SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C ≫ a :=
  Grp.hom_ext _ _ (underlyingRestriction_square K I w C a ha)

theorem restrict_unique (a : End (specialGroup K I (fun _ => 0)))
    (ha : Preserves K I w C a) (b : End (specialGroup K I w))
    (hb : b ≫ SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C =
      SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C ≫ a) :
    b = restrict K I w C a ha := by
  letI := inclusion_mono K I w C
  apply (cancel_mono (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C)).mp
  exact hb.trans (restrict_square K I w C a ha).symm

theorem preserves_of_square (a : End (specialGroup K I (fun _ => 0)))
    (b : End (specialGroup K I w))
    (hb : b ≫ SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C =
      SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C ≫ a) :
    Preserves K I w C a := by
  intro A f
  apply (SpecialLinearConjugateAmbientSchemeR8.factors_iff K I w C A _).mp
  refine ⟨f ≫ b.hom.hom,?_⟩
  have h := congrArg (fun k => k.hom.hom) hb
  simpa only [Grp.comp_hom_hom,Category.assoc] using congrArg (fun k => f ≫ k) h

theorem preserves_iff (a : End (specialGroup K I (fun _ => 0))) :
    Preserves K I w C a ↔ ∃ b : End (specialGroup K I w),
      b ≫ SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C =
        SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C ≫ a := by
  constructor
  · intro ha
    exact ⟨restrict K I w C a ha,restrict_square K I w C a ha⟩
  · rintro ⟨b,hb⟩
    exact preserves_of_square K I w C a b hb

theorem restrict_point_square (a : End (specialGroup K I (fun _ => 0)))
    (ha : Preserves K I w C a) (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (specialGroup K I w).X) :
    (f ≫ (restrict K I w C a ha).hom.hom) ≫
      (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom =
      (f ≫ (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom) ≫ a.hom.hom := by
  simpa only [Grp.comp_hom_hom,Category.assoc] using congrArg (fun k => f ≫ k.hom.hom)
    (restrict_square K I w C a ha)

def restrictIso (a : Aut (specialGroup K I (fun _ => 0)))
    (ha : Preserves K I w C a.hom) (hai : Preserves K I w C a.inv) :
    Aut (specialGroup K I w) where
  hom := restrict K I w C a.hom ha
  inv := restrict K I w C a.inv hai
  hom_inv_id := by
    letI := inclusion_mono K I w C
    apply (cancel_mono (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C)).mp
    rw [Category.assoc,restrict_square,←Category.assoc,restrict_square,
      Category.assoc,a.hom_inv_id,Category.comp_id,Category.id_comp]
  inv_hom_id := by
    letI := inclusion_mono K I w C
    apply (cancel_mono (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C)).mp
    rw [Category.assoc,restrict_square,←Category.assoc,restrict_square,
      Category.assoc,a.inv_hom_id,Category.comp_id,Category.id_comp]

theorem restrictIso_square (a : Aut (specialGroup K I (fun _ => 0)))
    (ha : Preserves K I w C a.hom) (hai : Preserves K I w C a.inv) :
    SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C ≫ a.hom =
      (restrictIso K I w C a ha hai).hom ≫
        SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C :=
  (restrict_square K I w C a.hom ha).symm

theorem mem_normalizer (a : Aut (specialGroup K I (fun _ => 0)))
    (ha : Preserves K I w C a.hom) (hai : Preserves K I w C a.inv) :
    a ∈ SchemeAutomorphismNormalizerR8.normalizer
      (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C) :=
  ⟨restrictIso K I w C a ha hai,restrictIso_square K I w C a ha hai⟩

end Feit.SpecialLinearLeviRestrictionR8
