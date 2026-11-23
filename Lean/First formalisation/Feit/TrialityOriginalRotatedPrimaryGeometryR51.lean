import Feit.TrialityOriginalEtaCyclicR51
import Feit.TrialityOriginalPrimaryChosenGeometryR51

/-! The original rotated group, field generator and fixed-point embedding
now supply the primary chosen geometry. The parabolic dictionary uses the
literal normal intersection in the same ambient geometric-point group.
Only the root incidence/count and universal quotient data remain inputs. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalRotatedPrimaryGeometryR51
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
open AlgebraicSchemeActionR8 E6O7AlgebraicSeriesPairR45
open GroupSchemeFixedPointActionR8 CyclicEndomorphismFixedR8
open TrialityCoprimeOriginalComplementR45 CharacterExtensions
open TrialityOriginalPrimaryAmbientR51 TrialityOriginalCountedSchemeR51
open TrialityOriginalPrimarySchemeSourceR50 TrialityOriginalPrimaryChosenGeometryR51
open TrialityOriginalRotatedPointsR51 TrialityOriginalEtaCyclicR51
variable (k : Type) [Field k] (r : ℕ)
  (G : Grp (Over (Spec (CommRingCat.of k)))) (tau : Aut G) (Fp : End G)
  (phi : MulAut (fixedPoints k (originalF k r G tau Fp)))
  (hphi : ∀ x, (phi x).val = x.val ≫ Fp.hom.hom)
  (htau : tau ^ 3 = 1)
variable [Finite (fixedPoints k (originalF k r G tau Fp))]
local instance : NeZero (3 * (r+1)) := ⟨by omega⟩
local instance : Finite ((fixedPoints k (originalF k r G tau Fp)) ⋊[(finiteAction k r G tau Fp phi hphi htau)] (Multiplicative (ZMod (3 * (r+1))))) :=
  Finite.of_equiv ((fixedPoints k (originalF k r G tau Fp)) × (Multiplicative (ZMod (3 * (r+1))))) SemidirectProduct.equivProd.symm
variable (H : Subgroup ((fixedPoints k (originalF k r G tau Fp)) ⋊[(finiteAction k r G tau Fp phi hphi htau)] (Multiplicative (ZMod (3 * (r+1)))))) (E3 : Subgroup (((fixedPoints k (originalF k r G tau Fp)) ⋊[(finiteAction k r G tau Fp phi hphi htau)] (Multiplicative (ZMod (3 * (r+1))))) ⧸ (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau))))

def originalLowerPoints : (actualNormal (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) E3).subgroupOf (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3) →* (base k ⟶ (product G (r+1)).X) :=
  (primaryPoints k (product G (r+1)) (finiteAction k r G tau Fp phi hphi htau) (originalEmbedding k r G tau Fp) (actualUpper (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) E3) (le_quotientPreimage (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) E3)).comp
    ((HomogeneousLangFiberProductActionR8.normalToN (actualNormal (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) E3) (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3)).comp
      (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv (actualNormal (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) E3) (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3)).toMonoidHom)

variable (hcomm : tau.hom ≫ Fp = Fp ≫ tau.hom)
include hcomm in
theorem original_rotated_primary_geometry
    (hcover : (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) ⊔ H = ⊤)
    (a3 : ℕ) (hcard : Nat.card E3 = 3^a3)
    {P Rad : Type} [Finite P] [MulAction (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3) P] [MulAction (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3) Rad]
    (hcount : Nat.card P = 32^(r+1) ∨ Nat.card P = 2^(r+1))
    (parabolic : P → Subgroup (base k ⟶ (product G (r+1)).X))
    (hfaithful : Function.Injective parabolic)
    (hcontains : ∀ (x : P) l,
      originalLowerPoints k r G tau Fp phi hphi htau H E3 l ∈ parabolic x)
    (hinnerParabolic : ∀ (l : (actualNormal (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) E3).subgroupOf (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3)) (x : P),
      parabolic ((l : (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3)) • x) =
        (parabolic x).map (MulAut.conj
          (originalLowerPoints k r G tau Fp phi hphi htau H E3 l)).toMonoidHom)
    (radical : P → Rad)
    (hradical : ∀ (u : (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3)) x, radical (u • x) = u • radical x)
    (D : LeviImages k (product G (r+1)) (X := Rad))
    (himage : ∀ b y, (D.inclusion (b • y)).hom.hom.left.ker =
      (D.inclusion y ≫ (primaryAmbient k (product G (r+1)) (finiteAction k r G tau Fp phi hphi htau) (originalEmbedding k r G tau Fp) (geometricAction k r G tau htau) (original_cyclic_point k r G tau Fp phi hphi htau) (actualUpper (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) E3) (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3) b).hom).hom.hom.left.ker)
    (quotients : ∀ y : Rad,
      QuotientGeometry k (product G (r+1)) (D.group y) (D.inclusion y) (originalPhi k r G tau Fp)) :
    ∃ x : P,
      (∀ u : (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3), u • x = x) ∧ (∀ u : (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3), u • radical x = radical x) ∧
      ∃ data : SchemeData k (actualNormal (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) E3) (actualLower (EvenDOriginalAmbientFibreR44.normal (finiteAction k r G tau Fp phi hphi htau)) H E3), data.G = (product G (r+1)) ∧ data.U = D.group (radical x) := by
  exact original_primary_chosen_geometry k (product G (r+1)) (finiteAction k r G tau Fp phi hphi htau) (originalEmbedding k r G tau Fp) (geometricAction k r G tau htau) (original_cyclic_point k r G tau Fp phi hphi htau)
    (originalPhi k r G tau Fp) (original_embedding_fixed k r G tau Fp)
    (original_cyclic_commutes k r G tau Fp htau hcomm) H E3 hcover a3 (r+1)
    hcard hcount parabolic hfaithful
    (originalLowerPoints k r G tau Fp phi hphi htau H E3)
    hcontains hinnerParabolic radical hradical D himage quotients

end Feit.TrialityOriginalRotatedPrimaryGeometryR51
