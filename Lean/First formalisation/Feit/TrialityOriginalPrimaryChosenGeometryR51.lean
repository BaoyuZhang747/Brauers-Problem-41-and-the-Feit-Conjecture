import Feit.TrialityOriginalPrimaryAmbientR51
import Feit.TrialityOriginalCountedSchemeR51

/-! The original primary action and the SAME counted radical now produce
the primitive geometry together. Original rotated fixed-point coordinates,
parabolic/root dictionaries and universal quotient geometry remain precise
inputs; the ambient primary action, point covariance, fixedness, inner
intersection and radical/image restrictions are all constructed internally.
The lower primary group is its literal subgroup and need not split. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalPrimaryChosenGeometryR51
open AlgebraicSchemeActionR8 E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalComplementR45 CharacterExtensions
open TrialityOriginalPrimaryAmbientR51 TrialityOriginalCountedSchemeR51
open TrialityOriginalPrimarySchemeSourceR50

variable (k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  {S B : Type} [Group S] [Group B] [Finite S] [Finite B]
  (a : B →* MulAut S)
local instance : Finite (S ⋊[a] B) :=
  Finite.of_equiv (S × B) SemidirectProduct.equivProd.symm

variable (e : S →* (base k ⟶ G.X)) (actor : B →* Aut G)
  (hpoint : ∀ b s, e s ≫ (actor b).hom.hom.hom = e (a b s))
  (F : End G) (hfixed : ∀ s, e s ≫ F.hom.hom = e s)
  (hcomm : ∀ b, (actor b).hom ≫ F = F ≫ (actor b).hom)
  (H : Subgroup (S ⋊[a] B))
  (E3 : Subgroup ((S ⋊[a] B) ⧸ EvenDOriginalAmbientFibreR44.normal a))

include hfixed hcomm in
theorem original_primary_chosen_geometry
    (hcover : EvenDOriginalAmbientFibreR44.normal a ⊔ H = ⊤)
    (r f : ℕ) (hcard : Nat.card E3 = 3^r)
    {P Rad : Type} [Finite P]
    [MulAction (actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3) P]
    [MulAction (actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3) Rad]
    (hcount : Nat.card P = 32^f ∨ Nat.card P = 2^f)
    {Gpoints : Type} [Group Gpoints]
    (parabolic : P → Subgroup Gpoints) (hfaithful : Function.Injective parabolic)
    (iota : (actualNormal (EvenDOriginalAmbientFibreR44.normal a) E3).subgroupOf
      (actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3) →* Gpoints)
    (hcontains : ∀ (x : P) l, iota l ∈ parabolic x)
    (hinnerParabolic : ∀
      (l : (actualNormal (EvenDOriginalAmbientFibreR44.normal a) E3).subgroupOf
        (actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3)) (x : P),
      parabolic ((l : actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3) • x) =
        (parabolic x).map (MulAut.conj (iota l)).toMonoidHom)
    (radical : P → Rad)
    (hradical : ∀ (u : actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3) x,
      radical (u • x) = u • radical x)
    (D : LeviImages k G (X := Rad))
    (himage : ∀ b y, (D.inclusion (b • y)).hom.hom.left.ker =
      (D.inclusion y ≫ (primaryAmbient k G a e actor hpoint
        (actualUpper (EvenDOriginalAmbientFibreR44.normal a) E3)
        (actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3) b).hom).hom.hom.left.ker)
    (quotients : ∀ y : Rad, QuotientGeometry k G (D.group y) (D.inclusion y) F) :
    ∃ x : P,
      (∀ u : actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3, u • x = x) ∧
      (∀ u : actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3, u • radical x = radical x) ∧
      ∃ data : SchemeData k (actualNormal (EvenDOriginalAmbientFibreR44.normal a) E3)
        (actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3),
        data.G = G ∧ data.U = D.group (radical x) := by
  exact original_counted_scheme k (EvenDOriginalAmbientFibreR44.normal a) H E3
    hcover r f hcard hcount parabolic hfaithful iota hcontains hinnerParabolic
    radical hradical G D
    (primaryAmbient k G a e actor hpoint
      (actualUpper (EvenDOriginalAmbientFibreR44.normal a) E3)
      (actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3)) himage F
    (primary_commutes k G a e actor hpoint F hfixed hcomm
      (actualUpper (EvenDOriginalAmbientFibreR44.normal a) E3)
      (actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3)) quotients
    (primaryPoints k G a e (actualUpper (EvenDOriginalAmbientFibreR44.normal a) E3)
      (le_quotientPreimage (EvenDOriginalAmbientFibreR44.normal a) E3))
    (primary_covariance k G a e actor hpoint
      (actualUpper (EvenDOriginalAmbientFibreR44.normal a) E3)
      (le_quotientPreimage (EvenDOriginalAmbientFibreR44.normal a) E3)
      (actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3))
    (primary_fixed k G a e F hfixed
      (actualUpper (EvenDOriginalAmbientFibreR44.normal a) E3)
      (le_quotientPreimage (EvenDOriginalAmbientFibreR44.normal a) E3))
    (primary_inner k G a e actor hpoint
      (actualUpper (EvenDOriginalAmbientFibreR44.normal a) E3)
      (le_quotientPreimage (EvenDOriginalAmbientFibreR44.normal a) E3)
      (actualLower (EvenDOriginalAmbientFibreR44.normal a) H E3))

set_option pp.maxSteps 20000 in
#check original_primary_chosen_geometry
end Feit.TrialityOriginalPrimaryChosenGeometryR51
