import Feit.HeckeScalarExtensionR18
import Feit.HeckeLocalCornerSemilinearR18

/-! Coefficient-field fixedness of the SAME normalized Hecke action.
Generator fixedness and fixed scalar coefficients imply fixedness of every
element defined over that field. The original scalar return then survives
the original local correction. No primitive projection is selected here. -/

noncomputable section
namespace Feit.HeckeCoefficientFieldCorrectionR24
open Representation HeckeScalarExtensionR18

variable {L K G V I : Type*} [Field L] [Field K] [Algebra L K]
  [Group G] [AddCommGroup V] [Module K V]
  (M : CoxeterMatrix I) (q : I → L) (rho : Representation K G V)
  (Phi : CoxeterHeckePresentationR2.Algebra K M
    (fun i => algebraMap L K (q i)) ≃ₐ[K] IntertwiningMap rho rho)

theorem coefficient_scalar (c : L) (x : V) :
    Phi (coefficientMap L K M q (algebraMap L _ c)) x =
      algebraMap L K c • x := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply L K _, Phi.commutes]
  rfl

theorem coefficient_commutes (sigma : K ≃+* K)
    (S : V →ₛₗ[sigma.toRingHom] V)
    (hscalar : ∀ c : L, sigma (algebraMap L K c) = algebraMap L K c)
    (hgen : ∀ i x, S (Phi (CoxeterHeckePresentationR2.generator K M
      (fun i => algebraMap L K (q i)) i) x) =
      Phi (CoxeterHeckePresentationR2.generator K M
        (fun i => algebraMap L K (q i)) i) (S x))
    (a : CoxeterHeckePresentationR2.Algebra L M q) (x : V) :
    S (Phi (coefficientMap L K M q a) x) =
      Phi (coefficientMap L K M q a) (S x) := by
  have h : ∀ x, S (Phi (coefficientMap L K M q a) x) =
      Phi (coefficientMap L K M q a) (S x) := by
    apply CoxeterHeckePresentationR2.generator_induction L M q
      (P := fun a => ∀ x, S (Phi (coefficientMap L K M q a) x) =
        Phi (coefficientMap L K M q a) (S x))
    · intro c x
      rw [coefficient_scalar, coefficient_scalar, S.map_smulₛₗ]
      change sigma (algebraMap L K c) • S x = algebraMap L K c • S x
      rw [hscalar]
    · intro i x
      rw [coefficientMap_generator]
      exact hgen i x
    · intro a b ha hb x
      simp only [map_add, IntertwiningMap.coe_add, Pi.add_apply]
      rw [ha, hb]
    · intro a b ha hb x
      simp only [map_mul, IntertwiningMap.mul_apply]
      rw [ha, hb]
  exact h x

theorem definedOver_commutes (sigma : K ≃+* K)
    (S : V →ₛₗ[sigma.toRingHom] V)
    (hscalar : ∀ c : L, sigma (algebraMap L K c) = algebraMap L K c)
    (hgen : ∀ i x, S (Phi (CoxeterHeckePresentationR2.generator K M
      (fun i => algebraMap L K (q i)) i) x) =
      Phi (CoxeterHeckePresentationR2.generator K M
        (fun i => algebraMap L K (q i)) i) (S x))
    (a : CoxeterHeckePresentationR2.Algebra K M (fun i => algebraMap L K (q i)))
    (ha : a ∈ Set.range (coefficientMap L K M q)) (x : V) :
    S (Phi a x) = Phi a (S x) := by
  obtain ⟨a0, rfl⟩ := ha
  exact coefficient_commutes M q rho Phi sigma S hscalar hgen a0 x

variable
  (e : CoxeterHeckePresentationR2.Algebra K M (fun i => algebraMap L K (q i)))
  (he : IsIdempotentElem e)
  (Q : (Module.End K V)ˣ)
  (delta : CoxeterHeckePresentationR2.Algebra K M (fun i => algebraMap L K (q i)) ≃ₐ[K]
    CoxeterHeckePresentationR2.Algebra K M (fun i => algebraMap L K (q i)))
  (hQ : ∀ a, Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
  (heL : e ∈ Set.range (coefficientMap L K M q))
  (hBL : B.val.val ∈ Set.range (coefficientMap L K M q))
  (sigma : K ≃+* K)

local instance : RingHomInvPair sigma.toRingHom sigma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma
local instance : RingHomInvPair sigma.symm.toRingHom sigma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma

include hBL in
/-- The coefficient-field premise fixes the actual supported B, so its corner
inverse preserves the SAME source scalar. All correction data precede sigma. -/
theorem correction_return (S : V ≃ₛₗ[sigma.toRingHom] V)
    (hscalar : ∀ c : L, sigma (algebraMap L K c) = algebraMap L K c)
    (hgen : ∀ i x, S (Phi (CoxeterHeckePresentationR2.generator K M
      (fun i => algebraMap L K (q i)) i) x) =
      Phi (CoxeterHeckePresentationR2.generator K M
        (fun i => algebraMap L K (q i)) i) (S x))
    (c : K) (hSQ : ∀ x, S (Q.val x) = c • Q.val (S x)) :
    let hE := definedOver_commutes M q rho Phi sigma S.toLinearMap hscalar hgen e heL
    let T := HeckeLocalCornerSemilinearR18.response rho Phi e sigma S hE
    let D := HeckeLocalCornerCorrectionR18.correction rho Phi e he Q delta hQ B hinner
    ∀ x, T (D.val x) = c • D.val (T x) := by
  dsimp only
  exact HeckeLocalCornerSemilinearR18.correction_return
    rho Phi e he sigma S
    (definedOver_commutes M q rho Phi sigma S.toLinearMap hscalar hgen e heL)
    Q delta hQ B hinner c hSQ
    (definedOver_commutes M q rho Phi sigma S.toLinearMap hscalar hgen B.val.val hBL)

end Feit.HeckeCoefficientFieldCorrectionR24
