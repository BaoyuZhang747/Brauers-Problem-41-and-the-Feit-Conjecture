import Feit.CoinducedCoefficientUnitsR13
import Feit.SemilinearBasisMatrixReturnR13

/-! Finite coordinates of the actual coefficient-field coinduced upper carrier.
The finite basis comes from its function-space submodule; one original lower
semilinear return gives one matrix and the same cochain for every upper operator. -/
noncomputable section
namespace Feit.CoinducedCoefficientMatrixR13
open CoinducedCoefficientUnitsR13 CoinducedSemilinearReturnR13
  SemilinearBasisMatrixReturnR13
open CoinducedAutomorphismTransportR13 (subgroupEquiv)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K G I H : Type*} [Field K] [Algebra K ℂ]
  [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Group H]

local instance subgroupFintype (S : Subgroup G) : Fintype S := Fintype.ofFinite _

variable (P Q L U W : Subgroup G)
  (ρP : Representation K P (I → K)) (ρQ : Representation K Q (I → K))
  (hLP : L ≤ P) (hLQ : L ≤ Q) (hUP : U ≤ P) (hWQ : W ≤ Q)
  (hnormU : L ≤ Subgroup.normalizer (U : Set G))
  (hnormW : L ≤ Subgroup.normalizer (W : Set G))
  (hfactorP : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = (l : G) * (u : G))
  (hfactorQ : ∀ p : Q, ∃ l : L, ∃ w : W, (p : G) = (l : G) * (w : G))
  (hcommon : ∀ l : L, ρP (Subgroup.inclusion hLP l) =
    ρQ (Subgroup.inclusion hLQ l))
  (hkernelP : ∀ u : U, ρP (Subgroup.inclusion hUP u) = 1)
  (hkernelQ : ∀ w : W, ρQ (Subgroup.inclusion hWQ w) = 1)
  (hWP : W ⊓ P = ⊥) (hLU : L ⊓ U = ⊥) (hLW : L ⊓ W = ⊥)
  (k : ℕ) (hk : 0 < k) (hU : Nat.card U = k ^ 2) (hW : Nat.card W = k ^ 2)
  [Representation.IsIrreducible (Representation.coind P.subtype
    (coordinateScalarExtension (algebraMap K ℂ) ρP))]
  (a : H →* MulAut G) (s : H →* Equiv.Perm Bool)
  (q : H → (Module.End K (I → K))ˣ)
  (hPP : ∀ h, s h false = false → P.map (a h).toMonoidHom = P)
  (hPQ : ∀ h, s h false = true → P.map (a h).toMonoidHom = Q)
  (hqPP : ∀ h (hs : s h false = false) (p : P) (v : (I → K)),
    (q h : Module.End K (I → K)) (ρP p v) =
      ρP (subgroupEquiv (a h) P P (hPP h hs) p) ((q h : Module.End K (I → K)) v))
  (hqPQ : ∀ h (hs : s h false = true) (p : P) (v : (I → K)),
    (q h : Module.End K (I → K)) (ρP p v) =
      ρQ (subgroupEquiv (a h) P Q (hPQ h hs) p) ((q h : Module.End K (I → K)) v))

local notation "Carrier" => Representation.coindV P.subtype ρP
local notation "Basis" => Module.finBasis K Carrier
local notation "UpperUnit" => upperUnit P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
  hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
  a s q hPP hPQ hqPP hqPQ

def upperMatrix (h : H) :
    (Matrix (Fin (Module.finrank K Carrier)) (Fin (Module.finrank K Carrier)) K)ˣ :=
  matrixUnit (Module.finBasis K Carrier).equivFun (UpperUnit h)

local notation "UpperMatrix" => upperMatrix P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
  hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
  a s q hPP hPQ hqPP hqPQ

theorem upperMatrix_apply (h : H) (f : Carrier) :
    (UpperMatrix h : Matrix _ _ K).mulVec ((Module.finBasis K Carrier).equivFun f) =
      (Module.finBasis K Carrier).equivFun ((UpperUnit h : Module.End K Carrier) f) :=
  matrixAlgEquiv_apply (Module.finBasis K Carrier).equivFun (UpperUnit h : Module.End K Carrier) f

theorem upperMatrix_one (hq : q 1 = 1) : UpperMatrix 1 = 1 := by
  unfold upperMatrix
  rw [upperUnit_one P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
    hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
    a s q hPP hPQ hqPP hqPQ hq, map_one]

theorem exists_shared_return (γ : K ≃+* K)
    (T : (I → K) ≃ₛₗ[RingHomClass.toRingHom γ] (I → K))
    (hT : ∀ p v, T (ρP p v) = ρP p (T v))
    (v : H → Kˣ)
    (hq : ∀ h x, T ((q h : Module.End K (I → K)) x) =
      (v h : K) • (q h : Module.End K (I → K)) (T x)) :
    ∃ S : (Matrix (Fin (Module.finrank K Carrier))
        (Fin (Module.finrank K Carrier)) K)ˣ, ∀ h,
      (S : Matrix _ _ K) * (UpperMatrix h : Matrix _ _ K).map γ =
        (v h : K) • ((UpperMatrix h : Matrix _ _ K) * (S : Matrix (Fin (Module.finrank K Carrier)) (Fin (Module.finrank K Carrier)) K)) := by
  exact exists_basis_return Basis γ (coindEquiv γ T P.subtype ρP hT)
    UpperUnit (fun h => (v h : K))
    (upperUnit_return P Q L U W ρP ρQ hLP hLQ hUP hWQ hnormU hnormW
      hfactorP hfactorQ hcommon hkernelP hkernelQ hWP hLU hLW k hk hU hW
      a s q hPP hPQ hqPP hqPQ γ T hT v hq)

end Feit.CoinducedCoefficientMatrixR13
