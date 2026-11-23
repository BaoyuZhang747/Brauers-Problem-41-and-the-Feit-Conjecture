import Feit.OriginalParabolicPairActionR13
import Feit.OriginalParabolicCoefficientCovarianceR13
import Feit.CoinducedRadicalCentralScalarR13
import Feit.OriginalLowerCentralScalarR13

/-! The original lower projective system supplies the actual upper units on
the coinduced parabolic inflation. No upper system or coefficient covariance
is an input. The original unordered pair constructs the label action, and the
full original centralizer has the same scalar in the lower and upper systems. -/
noncomputable section
open scoped Classical
namespace Feit.OriginalParabolicUpperR13
open ParabolicLeviProjectionR13 OriginalParabolicCoefficientCovarianceR13
  InvariantCharacterIntertwiners CoinducedAutomorphismTransportR13
  CyclicIrreducibleExtension

variable {A V : Type} [Group A] [Fintype A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (N H : Subgroup A) [N.Normal]
  (τ : Representation ℂ (N.subgroupOf H) V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    τ.character (conjugationAction (N.subgroupOf H) h l) = τ.character l)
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
    (inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP (leviRepresentation H N τ)))]

local instance subgroupFintype (S : Subgroup A) : Fintype S := Fintype.ofFinite _

local notation "RP" => inflate P (H.subgroupOf N) U hLP hUP hLU hfactorP
  (leviRepresentation H N τ)
local notation "RQ" => inflate Q (H.subgroupOf N) W hLQ hWQ hLW hfactorQ
  (leviRepresentation H N τ)
local notation "Act" => OriginalParabolicPairActionR13.action N H
local notation "Lower" => projective (N.subgroupOf H) τ hinv

/-- The coefficient conditions required by the generic upper construction are
proved from the original lower projective system and literal Levi projections. -/
def upperUnit (s : H →* Equiv.Perm Bool)
    (hP : ∀ h, P.map (Act h).toMonoidHom = if s h false then Q else P)
    (hU : ∀ h, U.map (Act h).toMonoidHom = if s h false then W else U) :
    H → (Module.End ℂ (Representation.coindV P.subtype RP))ˣ := by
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
  have hqPP (h : H) (hs : s h false = false) (p : P) (v : V) :
      (Lower h : Module.End ℂ V) (RP p v) =
        RP (subgroupEquiv (Act h) P P (hPP h hs) p) ((Lower h : Module.End ℂ V) v) :=
    projective_inflate_covariance H N τ hinv P U P U hLP hUP hLU hfactorP
      hLP hUP hLU hfactorP h (hPP h hs) (hUU h hs) p v
  have hqPQ (h : H) (hs : s h false = true) (p : P) (v : V) :
      (Lower h : Module.End ℂ V) (RP p v) =
        RQ (subgroupEquiv (Act h) P Q (hPQ h hs) p) ((Lower h : Module.End ℂ V) v) :=
    projective_inflate_covariance H N τ hinv P U Q W hLP hUP hLU hfactorP
      hLQ hWQ hLW hfactorQ h (hPQ h hs) (hUW h hs) p v
  exact CoinducedRadicalGlueUnitsR13.upperUnit P Q (H.subgroupOf N) U W RP RQ
    hLP hLQ hUP hWQ
    (le_trans hLP (Subgroup.le_normalizer_of_normal_subgroupOf hUP))
    (le_trans hLQ (Subgroup.le_normalizer_of_normal_subgroupOf hWQ))
    hfactorP hfactorQ
    (fun l => (inflate_levi P (H.subgroupOf N) U hLP hUP hLU hfactorP
      (leviRepresentation H N τ) l).trans
        (inflate_levi Q (H.subgroupOf N) W hLQ hWQ hLW hfactorQ
          (leviRepresentation H N τ) l).symm)
    (inflate_radical P (H.subgroupOf N) U hLP hUP hLU hfactorP (leviRepresentation H N τ))
    (inflate_radical Q (H.subgroupOf N) W hLQ hWQ hLW hfactorQ (leviRepresentation H N τ))
    hWP hLU hLW k hk hUcard hWcard Act s Lower hPP hPQ hqPP hqPQ

theorem upperUnit_scalar (s : H →* Equiv.Perm Bool)
    (hP : ∀ h, P.map (Act h).toMonoidHom = if s h false then Q else P)
    (hU : ∀ h, U.map (Act h).toMonoidHom = if s h false then W else U)
    (h : H) (hs : s h false = false) (ha : Act h = 1)
    (z : ℂˣ) (hz : Lower h = scalarUnit z) :
    upperUnit N H τ hinv P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
      hWP k hk hUcard hWcard s hP hU h = scalarUnit z := by
  unfold upperUnit
  apply CoinducedRadicalCentralScalarR13.upperUnit_scalar
  · exact hs
  · exact ha
  · exact hz

/-- The pair action is constructed from the original pair permutation. The
same centralizer scalar is then derived for the actual lower and upper units. -/
theorem exists_pair_with_common_central_scalars
    (hp : ∀ h : H,
      (P.map (Act h).toMonoidHom = P ∧ U.map (Act h).toMonoidHom = U ∧
        Q.map (Act h).toMonoidHom = Q ∧ W.map (Act h).toMonoidHom = W) ∨
      (P.map (Act h).toMonoidHom = Q ∧ U.map (Act h).toMonoidHom = W ∧
        Q.map (Act h).toMonoidHom = P ∧ W.map (Act h).toMonoidHom = U))
    (hC : Subgroup.centralizer (N : Set A) ≤ H) :
    ∃ s : H →* Equiv.Perm Bool,
    ∃ hP : ∀ h, P.map (Act h).toMonoidHom = if s h false then Q else P,
    ∃ hU : ∀ h, U.map (Act h).toMonoidHom = if s h false then W else U,
      (∀ l : H.subgroupOf N, s ⟨((l : N) : A), l.property⟩ = 1) ∧
      ∀ c : Subgroup.centralizer (N : Set A), ∃ z : ℂˣ,
        Lower ⟨(c : A), hC c.property⟩ = scalarUnit z ∧
        upperUnit N H τ hinv P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
          hWP k hk hUcard hWcard s hP hU ⟨(c : A), hC c.property⟩ = scalarUnit z := by
  obtain ⟨s, hP, hU, hl, hc⟩ :=
    OriginalParabolicPairActionR13.exists_pair_action N H P Q U W hLP hUP hp
  refine ⟨s, hP, hU, hl, ?_⟩
  intro c
  obtain ⟨z, hz⟩ := OriginalLowerCentralScalarR13.exists_lower_scalar N H τ hinv hC c
  refine ⟨z, hz, ?_⟩
  apply upperUnit_scalar N H τ hinv P Q U W hLP hLQ hUP hWQ hLU hLW hfactorP hfactorQ
    hWP k hk hUcard hWcard s hP hU ⟨(c : A), hC c.property⟩ _ _ z hz
  · rw [hc _ c.property]
    rfl
  · exact OriginalParabolicPairActionR13.action_centralizer N H _ c.property

end Feit.OriginalParabolicUpperR13
