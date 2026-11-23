import Feit.E6O7GammaFixedLangRootR44
import Feit.HomogeneousConjugateLangR8
import Feit.GroupSchemeConjugateFixedEquivR10

/-! O7 uses the returned Lang witness h for ALL transported objects.
The selected Levi/radical inclusions are transported literally by Int(h).
Existing homogeneous conjugacy transports their Frobenius/graph squares;
existing scheme-fixed-point equivalence transports the original finite
group in both split and twisted cases. No arbitrary isomorphic replacement
or new character/Levi choice is made. The root-subgroup and rational-series
dictionaries must concern these same inclusions and this same h.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7SameWitnessLeviTransportR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8

variable (k : Type) [Field k]
  {G L U : Grp (Over (Spec (CommRingCat.of k)))}

theorem original_intertwines (psi : End G) (h : base k ⟶ G.X) :
    (innerHom k G h).hom ≫ (innerHom k G h).conj psi =
      psi ≫ (innerHom k G h).hom := by
  simp only [Iso.conj_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

theorem original_graph_intertwines (gamma : Aut G) (h : base k ⟶ G.X)
    (hh : pointAut k gamma h = h) :
    (innerHom k G h).hom ≫ gamma.hom = gamma.hom ≫ (innerHom k G h).hom := by
  have hc := E6O7GammaFixedLangRootR44.graph_inner_commute k G gamma h hh
  exact hc.eq

/-- The same chosen Levi inclusion is preserved by the corrected F0. -/
theorem levi_frobenius_square (iL : L ⟶ G) (psi : End G) (psiL : End L)
    (hL : iL ≫ psi = psiL ≫ iL) (h : base k ⟶ G.X) :
    (iL ≫ (innerHom k G h).hom) ≫ (innerHom k G h).conj psi =
      psiL ≫ (iL ≫ (innerHom k G h).hom) :=
  HomogeneousConjugateLangR8.conjugate_square k iL iL (innerHom k G h)
    psi ((innerHom k G h).conj psi) psiL hL (original_intertwines k psi h)

/-- Applies separately to the selected Levi and its gamma-stable radical. -/
theorem subgroup_graph_square (iU : U ⟶ G) (gamma : Aut G) (gammaU : Aut U)
    (hU : iU ≫ gamma.hom = gammaU.hom ≫ iU)
    (h : base k ⟶ G.X) (hh : pointAut k gamma h = h) :
    (iU ≫ (innerHom k G h).hom) ≫ gamma.hom =
      gammaU.hom ≫ (iU ≫ (innerHom k G h).hom) :=
  HomogeneousConjugateLangR8.conjugate_square k iU iU (innerHom k G h)
    gamma.hom gamma.hom gammaU.hom hU (original_graph_intertwines k gamma h hh)

theorem original_power_intertwines (psi F : End G) (h : base k ⟶ G.X) (m : ℕ)
    (hroot : ((innerHom k G h).conj psi)^m = F) :
    (innerHom k G h).hom ≫ F = (psi^m) ≫ (innerHom k G h).hom := by
  have he := original_intertwines k (psi^m) h
  rw [Iso.conj_pow, hroot] at he
  exact he

def splitFixedEquiv (psi F : End G) (h : base k ⟶ G.X) (m : ℕ)
    (hroot : ((innerHom k G h).conj psi)^m = F) :
    fixedPoints k (psi^m) ≃* fixedPoints k F :=
  TypeAProductConjugateFixedR10.schemeFixedEquiv k (innerHom k G h) (psi^m) F
    (original_power_intertwines k psi F h m hroot)

theorem splitFixedEquiv_value (psi F : End G) (h : base k ⟶ G.X) (m : ℕ)
    (hroot : ((innerHom k G h).conj psi)^m = F) (x : fixedPoints k (psi^m)) :
    (splitFixedEquiv k psi F h m hroot x).val = h * x.val * h⁻¹ :=
  innerEnd_point k G h x.val

theorem original_twisted_intertwines (psi F : End G) (gamma : Aut G)
    (h : base k ⟶ G.X) (hh : pointAut k gamma h = h) (m : ℕ)
    (hroot : ((innerHom k G h).conj psi)^m = F) :
    (innerHom k G h).hom ≫ ((Aut.toEnd G) gamma * F) =
      ((Aut.toEnd G) gamma * psi^m) ≫ (innerHom k G h).hom := by
  have hF := original_power_intertwines k psi F h m hroot
  have hg := original_graph_intertwines k gamma h hh
  change (innerHom k G h).hom ≫ (F ≫ gamma.hom) =
    ((psi^m) ≫ gamma.hom) ≫ (innerHom k G h).hom
  calc
    _ = ((innerHom k G h).hom ≫ F) ≫ gamma.hom := (Category.assoc _ _ _).symm
    _ = ((psi^m) ≫ (innerHom k G h).hom) ≫ gamma.hom := congrArg (fun f => f ≫ gamma.hom) hF
    _ = (psi^m) ≫ ((innerHom k G h).hom ≫ gamma.hom) := Category.assoc _ _ _
    _ = (psi^m) ≫ (gamma.hom ≫ (innerHom k G h).hom) := congrArg (fun f => (psi^m) ≫ f) hg
    _ = _ := (Category.assoc _ _ _).symm

def twistedFixedEquiv (psi F : End G) (gamma : Aut G)
    (h : base k ⟶ G.X) (hh : pointAut k gamma h = h) (m : ℕ)
    (hroot : ((innerHom k G h).conj psi)^m = F) :
    fixedPoints k ((Aut.toEnd G) gamma * psi^m) ≃*
      fixedPoints k ((Aut.toEnd G) gamma * F) :=
  TypeAProductConjugateFixedR10.schemeFixedEquiv k (innerHom k G h)
    ((Aut.toEnd G) gamma * psi^m) ((Aut.toEnd G) gamma * F)
    (original_twisted_intertwines k psi F gamma h hh m hroot)

theorem twistedFixedEquiv_value (psi F : End G) (gamma : Aut G)
    (h : base k ⟶ G.X) (hh : pointAut k gamma h = h) (m : ℕ)
    (hroot : ((innerHom k G h).conj psi)^m = F)
    (x : fixedPoints k ((Aut.toEnd G) gamma * psi^m)) :
    (twistedFixedEquiv k psi F gamma h hh m hroot x).val = h * x.val * h⁻¹ :=
  innerEnd_point k G h x.val

theorem twisted_root (psi F : End G) (gamma : Aut G) (hgamma : gamma * gamma = 1)
    (h : base k ⟶ G.X) (m : ℕ) (hroot : ((innerHom k G h).conj psi)^m = F) :
    ((innerHom k G h).conj psi)^m =
      (Aut.toEnd G) gamma * ((Aut.toEnd G) gamma * F) := by
  rw [hroot, ← mul_assoc, ← map_mul, hgamma, map_one, one_mul]

end Feit.E6O7SameWitnessLeviTransportR44
