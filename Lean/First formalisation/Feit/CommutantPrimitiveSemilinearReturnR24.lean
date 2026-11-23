import Feit.CommutantRangeExtensionR18
import Feit.SemilinearCommutantRealizationR22
import Feit.CyclicAutomorphismSemilinearReturnR16

/-! A coefficient response may move a primitive idempotent. Its literal range
map is followed by an equivalence of the already prescribed extensions in the
same simple component. No primitive idempotent is assumed coefficient-fixed. -/

noncomputable section
namespace Feit.CommutantPrimitiveSemilinearReturnR24
open Representation PrimitiveIdempotentR2 CyclicAutomorphismAmbient
open CyclicAutomorphismRepresentationR14 CommutantRangeExtensionR18

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (sigma : ℂ ≃+* ℂ)

local instance : RingHomInvPair sigma.toRingHom sigma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma
local instance : RingHomInvPair sigma.symm.toRingHom sigma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma

/-- Restrict the same response between two conjugate literal ranges. -/
def rangeTransport (S : V ≃ₛₗ[sigma.toRingHom] V)
    (e f : Module.End ℂ V) (h : ∀ x, S (e x) = f (S x)) :
    LinearMap.range e ≃ₛₗ[sigma.toRingHom] LinearMap.range f where
  toFun x := ⟨S x.val, by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨S y, (h y).symm.trans (congrArg S hy)⟩⟩
  invFun x := ⟨S.symm x.val, by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨S.symm y, ?_⟩
    apply S.injective
    rw [h, S.apply_symm_apply, S.apply_symm_apply]
    exact hy⟩
  left_inv x := Subtype.ext (S.symm_apply_apply x.val)
  right_inv x := Subtype.ext (S.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add S x.val y.val)
  map_smul' a x := Subtype.ext (map_smulₛₗ S a x.val)

theorem rangeTransport_apply (S : V ≃ₛₗ[sigma.toRingHom] V)
    (e f : Module.End ℂ V) (h : ∀ x, S (e x) = f (S x))
    (x : LinearMap.range e) :
    (rangeTransport sigma S e f h x : V) = S (x : V) := rfl

variable {G A : Type*} [Group G] [Finite G] [Ring A] [IsSimpleRing A]
  (rho : Representation ℂ G V)
  (Phi : A ≃+* IntertwiningMap rho rho)
  (C : (Module.End ℂ V)ˣ)
  (hcomm : ∀ a : IntertwiningMap rho rho, Commute C.val a.toLinearMap)
  (psi : MulAut G)
  (hcov : ∀ g, C.val * rho g * C.inv = rho (psi g))
  (hpow : C ^ orderOf psi = 1)

local notation "Ext" => extension rho C hcomm psi hcov hpow

/-- One fixed primitive extension has the same return, even when S moves p.
The auxiliary copy equivalence changes only the response, not the extension. -/
theorem exists_semilinear_return (p : A) (hp : IsPrimitive p)
    (S : V ≃ₛₗ[sigma.toRingHom] V)
    (hSrho : ∀ g x, S (rho g x) = rho g (S x))
    (nu : Ambient psi ⧸ normal psi →* ℂˣ)
    (hSC : ∀ x, S (C.val x) = (nu (generator psi) : ℂ) • C.val (S x)) :
    ∃ T : LinearMap.range (Phi p).toLinearMap ≃ₛₗ[sigma.toRingHom]
        LinearMap.range (Phi p).toLinearMap,
      ∀ a x, T ((Ext) (Phi p) a x) =
        (nu (QuotientGroup.mk' (normal psi) a) : ℂ) • (Ext) (Phi p) a (T x) := by
  let beta : A ≃+* A := Phi.trans
    ((SemilinearCommutantRealizationR22.commutantEquiv rho rho sigma S hSrho).trans
      Phi.symm)
  let q : A := beta p
  have hq : IsPrimitive q := hp.mapRingEquiv beta
  have hmove (x : V) : S (Phi p x) = Phi q (S x) := by
    change S (Phi p x) =
      Phi (Phi.symm (SemilinearCommutantRealizationR22.commutantEquiv
        rho rho sigma S hSrho (Phi p))) (S x)
    rw [Phi.apply_symm_apply,
      SemilinearCommutantRealizationR22.commutantEquiv_apply, S.symm_apply_apply]
  let U := rangeTransport sigma S (Phi p).toLinearMap (Phi q).toLinearMap hmove
  obtain ⟨u, hu, t, ht⟩ := exists_copy_equivalence
    rho C hcomm psi hcov hpow Phi q p hq hp
  let T := U.trans t.toLinearEquiv
  have hN (g : G) (x : LinearMap.range (Phi p).toLinearMap) :
      U ((Ext) (Phi p) (SemidirectProduct.inl g) x) =
        (Ext) (Phi q) (SemidirectProduct.inl g) (U x) := by
    rw [extension_inl, extension_inl]
    apply Subtype.ext
    exact hSrho g (x : V)
  have ha (x : LinearMap.range (Phi p).toLinearMap) :
      U ((Ext) (Phi p) (generatorElement psi) x) =
        (nu (generator psi) : ℂ) •
          (Ext) (Phi q) (generatorElement psi) (U x) := by
    apply Subtype.ext
    change S ((Ext) (Phi p) (generatorElement psi) x : V) =
      (nu (generator psi) : ℂ) •
        ((Ext) (Phi q) (generatorElement psi) (U x) : V)
    rw [extension_generator_apply, extension_generator_apply]
    exact hSC (x : V)
  refine ⟨T, ?_⟩
  apply CyclicAutomorphismSemilinearReturnR16.return_of_inl_generator
    psi sigma T nu ((Ext) (Phi p))
  · intro g x
    change t (U ((Ext) (Phi p) (SemidirectProduct.inl g) x)) =
      (Ext) (Phi p) (SemidirectProduct.inl g) (t (U x))
    rw [hN]
    exact LinearMap.congr_fun (t.isIntertwining' (SemidirectProduct.inl g)) (U x)
  · intro x
    change t (U ((Ext) (Phi p) (generatorElement psi) x)) =
      (nu (generator psi) : ℂ) • (Ext) (Phi p) (generatorElement psi) (t (U x))
    rw [ha, map_smul]
    exact congrArg (fun y => (nu (generator psi) : ℂ) • y)
      (LinearMap.congr_fun (t.isIntertwining' (generatorElement psi)) (U x))

end Feit.CommutantPrimitiveSemilinearReturnR24
