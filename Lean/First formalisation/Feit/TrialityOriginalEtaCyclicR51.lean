import Feit.TrialityOriginalRotatedPointsR51
import Feit.CategoricalSkewAmbientActionR8
import Feit.FixedFrobeniusRestrictionR6

/-! The original eta has period 3f from the pinned triality relation,
with f=r+1. Its literal point square yields the same period for the
original finite field actor. The standard cyclic presentation then gives
both actions and their point/scheme squares for every field element. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalEtaCyclicR51
local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
open TrialityOriginalRotatedPointsR51 CyclicEndomorphismFixedR8
open GroupSchemeFixedPointActionR8 FixedFrobeniusRestrictionR6
open CategoricalSkewAmbientActionR8 FiniteProductAutomorphismActionR8
variable (k : Type) [Field k] (r : ℕ)
  (G : Grp (Over (Spec (CommRingCat.of k)))) (tau : Aut G)

def diagonalActor : Aut G →* Aut (product G (r+1)) :=
  action (fun _ : Fin (r+1) => G) (fun _ => MonoidHom.id (Aut G))

theorem eta_full_power :
    originalEta k r G tau ^ (r+1) = diagonalActor k r G tau.symm := by
  apply Aut.ext
  have hp := (underlyingHom (product G (r+1))).map_pow
    (originalEta k r G tau) (r+1)
  change (originalEta k r G tau ^ (r+1)).hom =
    (CategoricalSkewRotationR8.forward G tau.symm r ^ (r+1) : End _) at hp
  rw [hp, CategoricalSkewRotationR8.full_power]
  apply Pi.hom_ext
  intro i
  rw [SkewEndomorphismNaturalityR8.productMap_projection]
  exact (action_projection (fun _ : Fin (r+1) => G)
    (fun _ => MonoidHom.id (Aut G)) tau.symm i).symm

theorem eta_period (htau : tau ^ 3 = 1) :
    originalEta k r G tau ^ (3 * (r+1)) = 1 := by
  rw [Nat.mul_comm 3, pow_mul, eta_full_power, ← map_pow]
  have ht : tau⁻¹ ^ 3 = (1 : Aut G) := by
    rw [inv_pow, htau, inv_one]
  change diagonalActor k r G (tau⁻¹ ^ 3) = 1
  rw [ht, map_one]

variable (Fp : End G)
  (phi : MulAut (fixedPoints k (originalF k r G tau Fp)))
  (hphi : ∀ x, (phi x).val = x.val ≫ Fp.hom.hom)

include hphi in
theorem eta_power_point (n : ℕ) (x : fixedPoints k (originalF k r G tau Fp)) :
    originalEmbedding k r G tau Fp x ≫ (originalEta k r G tau ^ n).hom.hom.hom =
      originalEmbedding k r G tau Fp ((phi ^ n) x) := by
  induction n generalizing x with
  | zero =>
    change originalEmbedding k r G tau Fp x ≫ 𝟙 _ = originalEmbedding k r G tau Fp x
    exact Category.comp_id _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change originalEmbedding k r G tau Fp x ≫
      ((originalEta k r G tau).hom.hom.hom ≫
        (originalEta k r G tau ^ n).hom.hom.hom) =
      originalEmbedding k r G tau Fp ((phi ^ n) (phi x))
    rw [← Category.assoc, original_eta_point k r G tau Fp phi hphi, ih]

include hphi in
theorem phi_period (htau : tau ^ 3 = 1) : phi ^ (3 * (r+1)) = 1 := by
  apply MulEquiv.ext
  intro x
  apply original_embedding_injective k r G tau Fp
  have h := eta_power_point k r G tau Fp phi hphi (3 * (r+1)) x
  rw [eta_period k r G tau htau] at h
  exact h.symm.trans (Category.comp_id _)

def geometricAction (htau : tau ^ 3 = 1) :
    Multiplicative (ZMod (3 * (r+1))) →* Aut (product G (r+1)) :=
  cyclicHom (3 * (r+1)) (originalEta k r G tau) (eta_period k r G tau htau)

def finiteAction (htau : tau ^ 3 = 1) :
    Multiplicative (ZMod (3 * (r+1))) →*
      MulAut (fixedPoints k (originalF k r G tau Fp)) :=
  cyclicHom (3 * (r+1)) phi (phi_period k r G tau Fp phi hphi htau)

theorem original_cyclic_point (htau : tau ^ 3 = 1)
    (b : Multiplicative (ZMod (3 * (r+1))))
    (x : fixedPoints k (originalF k r G tau Fp)) :
    originalEmbedding k r G tau Fp x ≫ (geometricAction k r G tau htau b).hom.hom.hom =
      originalEmbedding k r G tau Fp (finiteAction k r G tau Fp phi hphi htau b x) := by
  letI : NeZero (3 * (r+1)) := ⟨by omega⟩
  have hb : Multiplicative.ofAdd (b.toAdd.val : ZMod (3 * (r+1))) = b :=
    congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val b.toAdd)
  rw [← hb]
  simp only [geometricAction, finiteAction, cyclicHom_nat]
  exact eta_power_point k r G tau Fp phi hphi b.toAdd.val x

theorem eta_power_commutes (hcomm : tau.hom ≫ Fp = Fp ≫ tau.hom) (n : ℕ) :
    (originalEta k r G tau ^ n).hom ≫ originalPhi k r G tau Fp =
      originalPhi k r G tau Fp ≫ (originalEta k r G tau ^ n).hom := by
  induction n with
  | zero =>
    change (𝟙 _) ≫ originalPhi k r G tau Fp = originalPhi k r G tau Fp ≫ (𝟙 _)
    simp only [Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [pow_succ]
    change ((originalEta k r G tau).hom ≫ (originalEta k r G tau ^ n).hom) ≫
      originalPhi k r G tau Fp =
        originalPhi k r G tau Fp ≫
          ((originalEta k r G tau).hom ≫ (originalEta k r G tau ^ n).hom)
    rw [Category.assoc, ih, ← Category.assoc,
      original_eta_commutes k r G tau Fp hcomm, Category.assoc]

theorem original_cyclic_commutes (htau : tau ^ 3 = 1)
    (hcomm : tau.hom ≫ Fp = Fp ≫ tau.hom)
    (b : Multiplicative (ZMod (3 * (r+1)))) :
    (geometricAction k r G tau htau b).hom ≫ originalPhi k r G tau Fp =
      originalPhi k r G tau Fp ≫ (geometricAction k r G tau htau b).hom := by
  letI : NeZero (3 * (r+1)) := ⟨by omega⟩
  have hb : Multiplicative.ofAdd (b.toAdd.val : ZMod (3 * (r+1))) = b :=
    congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val b.toAdd)
  rw [← hb]
  simp only [geometricAction, cyclicHom_nat]
  exact eta_power_commutes k r G tau Fp hcomm b.toAdd.val

end Feit.TrialityOriginalEtaCyclicR51
