import Feit.OriginalParabolicPairActionR13
import Feit.OriginalParabolicCoefficientModelR13
import Feit.CoinducedCoefficientUnitsR13

/-! The original upper system over the SAME lower cyclotomic model. The
coefficient covariance on both parabolics is proved from the original model;
the normalized radical inverse is the actual coefficient-field equivalence. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalParabolicCoefficientUpperR13
open ParabolicLeviProjectionR13 OriginalParabolicCoefficientModelR13
  CoinducedAutomorphismTransportR13

variable {A V : Type} [Group A] [Fintype A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (N H : Subgroup A) [N.Normal]
  (τ : Representation ℂ (N.subgroupOf H) V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    τ.character (conjugationAction (N.subgroupOf H) h l) = τ.character l)
  (hB : BrauerRealisationInput (InvariantLowerFiniteCoverR13.Cover
    (N.subgroupOf H) τ hinv))
  (P Q U W : Subgroup N)
  (hLP : H.subgroupOf N ≤ P) (hLQ : H.subgroupOf N ≤ Q)
  (hUP : U ≤ P) (hWQ : W ≤ Q)
  (hLU : (H.subgroupOf N) ⊓ U = ⊥) (hLW : (H.subgroupOf N) ⊓ W = ⊥)
  (hfactorP : ∀ p : P, ∃ l : H.subgroupOf N, ∃ u : U, (p : N) = l * u)
  (hfactorQ : ∀ p : Q, ∃ l : H.subgroupOf N, ∃ w : W, (p : N) = l * w)
  [(U.subgroupOf P).Normal] [(W.subgroupOf Q).Normal]
  (hWP : W ⊓ P = ⊥) (k : ℕ) (hk : 0 < k)
  (hUcard : Nat.card U = k ^ 2) (hWcard : Nat.card W = k ^ 2)
  [Representation.IsIrreducible (Representation.coind P.subtype
    (coordinateScalarExtension (algebraMap cyclotomicClosure ℂ)
      (inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP
        (leviRepresentation H N τ hinv hB))))]

local instance subgroupFintype (S : Subgroup A) : Fintype S := Fintype.ofFinite _

local notation "K" => cyclotomicClosure
local notation "CV" => Fin (Module.finrank ℂ V) → K

local notation "RP" => inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP
  (leviRepresentation H N τ hinv hB)
local notation "RQ" => inflate Q (H.subgroupOf N) W hLQ hWQ hLW hfactorQ
  (leviRepresentation H N τ hinv hB)
local notation "Act" => OriginalParabolicPairActionR13.action N H
local notation "Lower" => InvariantLowerCoefficientOperatorsR13.operator
  (N.subgroupOf H) τ hinv hB

/-- The coefficient conditions required by the generic upper construction are
proved from the original lower projective system and literal Levi projections. -/
def upperUnit (s : H →* Equiv.Perm Bool)
    (hP : ∀ h, P.map (Act h).toMonoidHom = if s h false then Q else P)
    (hU : ∀ h, U.map (Act h).toMonoidHom = if s h false then W else U) :
    H → (Module.End K (Representation.coindV P.subtype RP))ˣ := by
  have hPP (h : H) (hs : s h false = false) : P.map (Act h).toMonoidHom = P := by
    simpa only [hs, Bool.false_eq_true, ↓reduceIte] using hP h
  have hPQ (h : H) (hs : s h false = true) : P.map (Act h).toMonoidHom = Q := by
    simpa only [hs, ↓reduceIte] using hP h
  have hUU (h : H) (hs : s h false = false) (x : N) (hx : x ∈ U) : Act h x ∈ U := by
    have hm : Act h x ∈ U.map (Act h).toMonoidHom := ⟨x, hx, rfl⟩
    simpa only [hU h, hs, Bool.false_eq_true, ↓reduceIte] using hm
  have hUW (h : H) (hs : s h false = true) (x : N) (hx : x ∈ U) : Act h x ∈ W := by
    have hm : Act h x ∈ U.map (Act h).toMonoidHom := ⟨x, hx, rfl⟩
    simpa only [hU h, hs, ↓reduceIte] using hm
  have hqPP (h : H) (hs : s h false = false) (p : P) (v : CV) :
      (Lower h : Module.End K CV) (RP p v) =
        RP (subgroupEquiv (Act h) P P (hPP h hs) p) ((Lower h : Module.End K CV) v) :=
    operator_inflate_covariance H N τ hinv hB P U P U hLP hUP hLU hfactorP
      hLP hUP hLU hfactorP h (hPP h hs) (hUU h hs) p v
  have hqPQ (h : H) (hs : s h false = true) (p : P) (v : CV) :
      (Lower h : Module.End K CV) (RP p v) =
        RQ (subgroupEquiv (Act h) P Q (hPQ h hs) p) ((Lower h : Module.End K CV) v) :=
    operator_inflate_covariance H N τ hinv hB P U Q W hLP hUP hLU hfactorP
      hLQ hWQ hLW hfactorQ h (hPQ h hs) (hUW h hs) p v
  exact CoinducedCoefficientUnitsR13.upperUnit P Q (H.subgroupOf N) U W RP RQ
    hLP hLQ hUP hWQ
    (le_trans hLP (Subgroup.le_normalizer_of_normal_subgroupOf hUP))
    (le_trans hLQ (Subgroup.le_normalizer_of_normal_subgroupOf hWQ))
    hfactorP hfactorQ
    (fun l => (inflate_levi P (H.subgroupOf N) U hLP hUP hLU hfactorP
      (leviRepresentation H N τ hinv hB) l).trans
        (inflate_levi Q (H.subgroupOf N) W hLQ hWQ hLW hfactorQ
          (leviRepresentation H N τ hinv hB) l).symm)
    (inflate_radical P (H.subgroupOf N) U hLP hUP hLU hfactorP (leviRepresentation H N τ hinv hB))
    (inflate_radical Q (H.subgroupOf N) W hLQ hWQ hLW hfactorQ (leviRepresentation H N τ hinv hB))
    hWP hLU hLW k hk hUcard hWcard Act s Lower hPP hPQ hqPP hqPQ

theorem upper_one (s : H →* Equiv.Perm Bool)
    (hP : ∀ h, P.map (Act h).toMonoidHom = if s h false then Q else P)
    (hU : ∀ h, U.map (Act h).toMonoidHom = if s h false then W else U) :
    upperUnit N H τ hinv hB P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
      hWP k hk hUcard hWcard s hP hU 1 = 1 := by
  unfold upperUnit
  apply CoinducedCoefficientUnitsR13.upperUnit_one
  exact InvariantLowerCoefficientOperatorsR13.operator_one (N.subgroupOf H) τ hinv hB

end Feit.OriginalParabolicCoefficientUpperR13
