import Feit.CommutantRangeIntertwiningR24
import Feit.CommutantPrimitiveSemilinearReturnR24
import Feit.SemilinearCharacterTransportR22

/-! Fixing the normal character suffices for return of a prescribed range
extension when its generator centralizes the full normal commutant. The
coefficient response may move the idempotent. Character equality supplies a
normal equivalence back, and full commutant centrality forces this equivalence
to respect the SAME generator. No simple ambient algebra, fixed idempotent,
matrix decomposition, or replacement extension is assumed. -/
noncomputable section
namespace Feit.CommutantCharacterFixedReturnR24
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CommutantRangeExtensionR18 CommutantPrimitiveSemilinearReturnR24

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (rho : Representation ℂ G V) (C : (Module.End ℂ V)ˣ)
  (hcomm : ∀ a : IntertwiningMap rho rho, Commute C.val a.toLinearMap)
  (psi : MulAut G) (p : IntertwiningMap rho rho) (hp : IsIdempotentElem p)
  (hirr : Representation.IsIrreducible (k := ℂ) (G := G)
    (V := p.range.toSubmodule) p.range.toRepresentation)
  (E : Representation ℂ (Ambient psi) (LinearMap.range p.toLinearMap))
  (hN : ∀ g, E (SemidirectProduct.inl g) = p.range.toRepresentation g)
  (hgen : ∀ x : LinearMap.range p.toLinearMap,
    (E (generatorElement psi) x : V) = C.val (x : V))
  (sigma : ℂ ≃+* ℂ)

local instance responseInvPair : RingHomInvPair sigma.toRingHom sigma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma
local instance responseInvPairSymm : RingHomInvPair sigma.symm.toRingHom sigma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma

include hcomm hp hirr hN hgen in
/-- The range, extension and quotient character are all prescribed before
the response. Only its normal character is required to be coefficient-fixed. -/
theorem exists_semilinear_return (S : V ≃ₛₗ[sigma.toRingHom] V)
    (hSrho : ∀ g x, S (rho g x) = rho g (S x))
    (nu : Ambient psi ⧸ normal psi →* ℂˣ)
    (hSC : ∀ x, S (C.val x) = (nu (generator psi) : ℂ) • C.val (S x))
    (hchar : ∀ g, sigma (p.range.toRepresentation.character g) =
      p.range.toRepresentation.character g) :
    ∃ T : LinearMap.range p.toLinearMap ≃ₛₗ[sigma.toRingHom]
        LinearMap.range p.toLinearMap,
      ∀ a x, T (E a x) =
        (nu (QuotientGroup.mk' (normal psi) a) : ℂ) • E a (T x) := by
  let beta := SemilinearCommutantRealizationR22.commutantEquiv rho rho sigma S hSrho
  let q : IntertwiningMap rho rho := beta p
  have hq : IsIdempotentElem q := hp.map beta
  have hmove (x : V) : S (p x) = q (S x) := by
    change S (p x) =
      SemilinearCommutantRealizationR22.commutantEquiv rho rho sigma S hSrho p (S x)
    rw [SemilinearCommutantRealizationR22.commutantEquiv_apply, S.symm_apply_apply]
  let U := rangeTransport sigma S p.toLinearMap q.toLinearMap hmove
  have hU (g : G) (x : LinearMap.range p.toLinearMap) :
      U (p.range.toRepresentation g x) = q.range.toRepresentation g (U x) := by
    apply Subtype.ext
    exact hSrho g (x : V)
  letI : Representation.IsIrreducible p.range.toRepresentation := hirr
  have hchars : p.range.toRepresentation.character = q.range.toRepresentation.character := by
    funext g
    exact ((SemilinearCharacterTransportR22.character_transport
      p.range.toRepresentation q.range.toRepresentation sigma U hU g).trans (hchar g)).symm
  obtain ⟨t0⟩ := Feit.nonempty_representationEquiv_of_character_eq_of_irreducible_left
    p.range.toRepresentation q.range.toRepresentation hchars
  let t := t0.symm
  let f : IntertwiningMap q.range.toRepresentation rho :=
    { toLinearMap := p.range.toSubmodule.subtype.comp t.toLinearMap
      isIntertwining' g := by
        apply LinearMap.ext
        intro x
        exact congrArg (fun y : p.range.toSubmodule => (y : V))
          (LinearMap.congr_fun (t.isIntertwining' g) x) }
  have ht (y : LinearMap.range q.toLinearMap) :
      C.val (t y : V) = (t ((rangeOperator rho C hcomm q).val y) : V) :=
    CommutantRangeIntertwiningR24.intertwines_rangeOperator rho C hcomm q hq f y
  have hUg (x : LinearMap.range p.toLinearMap) :
      U (E (generatorElement psi) x) =
        (nu (generator psi) : ℂ) • (rangeOperator rho C hcomm q).val (U x) := by
    apply Subtype.ext
    change S (E (generatorElement psi) x : V) =
      (nu (generator psi) : ℂ) • C.val (S (x : V))
    rw [hgen]
    exact hSC (x : V)
  let T := U.trans t.toLinearEquiv
  refine ⟨T, ?_⟩
  apply CyclicAutomorphismSemilinearReturnR16.return_of_inl_generator psi sigma T nu E
  · intro g x
    change t (U (E (SemidirectProduct.inl g) x)) =
      E (SemidirectProduct.inl g) (t (U x))
    exact (congrArg (fun y : LinearMap.range p.toLinearMap => t (U y))
      (LinearMap.congr_fun (hN g) x)).trans
        ((congrArg (fun y : LinearMap.range q.toLinearMap => t y) (hU g x)).trans
          ((LinearMap.congr_fun (t.isIntertwining' g) (U x)).trans
            (LinearMap.congr_fun (hN g) (t (U x))).symm))
  · intro x
    change t (U (E (generatorElement psi) x)) =
      (nu (generator psi) : ℂ) • E (generatorElement psi) (t (U x))
    have hlinear := t.toLinearEquiv.map_smul (nu (generator psi) : ℂ)
      ((rangeOperator rho C hcomm q).val (U x))
    have hvalue : t ((rangeOperator rho C hcomm q).val (U x)) =
        E (generatorElement psi) (t (U x)) := by
      apply Subtype.ext
      exact (ht (U x)).symm.trans (hgen (t (U x))).symm
    exact ((congrArg (fun y : LinearMap.range q.toLinearMap => t y) (hUg x)).trans
      hlinear).trans (congrArg
        (fun y : LinearMap.range p.toLinearMap => (nu (generator psi) : ℂ) • y) hvalue)

end Feit.CommutantCharacterFixedReturnR24
