import Feit.OriginalOppositeParabolicRealizationR13
import Feit.CoinducedRadicalNormalizationR12

/-! The current manuscript opposite-parabolic lemma has only one properness
hypothesis. Derive the other properness and the Levi/radical disjointness
from its literal hypotheses, then reuse the retained original construction.
Both opposite intersections remain manuscript inputs. No old projective,
radical-sum or Galois-return proof is replayed. -/
noncomputable section
namespace Feit.OriginalOppositeParabolicManuscriptR48
open ParabolicLeviProjectionR13

section Elementary
variable {G : Type*} [Group G]

theorem levi_radical_disjoint (L U Q : Subgroup G)
    (hLQ : L ≤ Q) (hUQ : U ⊓ Q=⊥) : L ⊓ U=⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  have hm : x ∈ U ⊓ Q := ⟨hx.2,hLQ hx.1⟩
  rwa [hUQ] at hm

theorem opposite_proper [Finite G] (P Q L U W : Subgroup G)
    (hPproper : P<⊤) (hLP : L≤P) (hLQ : L≤Q) (hUP : U≤P) (hWQ : W≤Q)
    (hUQ : U ⊓ Q=⊥) (hWP : W ⊓ P=⊥)
    (hfactorP : ∀ p : P, ∃ l : L, ∃ u : U, (p : G)=l*u)
    (hfactorQ : ∀ q : Q, ∃ l : L, ∃ w : W, (q : G)=l*w)
    (hcard : Nat.card U=Nat.card W) : Q<⊤ := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hLU := levi_radical_disjoint L U Q hLQ hUQ
  have hLW := levi_radical_disjoint L W P hLP hWP
  have hP := CoinducedRadicalNormalizationR12.card_of_factorization P L U hLP hUP hLU hfactorP
  have hQ := CoinducedRadicalNormalizationR12.card_of_factorization Q L W hLQ hWQ hLW hfactorQ
  have he : Nat.card P=Nat.card Q := by rw [← hP,← hQ,hcard]
  apply lt_top_iff_ne_top.mpr
  intro hQtop
  have hQc : Nat.card Q=Nat.card G := by rw [hQtop,Subgroup.card_top]
  exact hPproper.ne (Subgroup.eq_top_of_card_eq P (he.trans hQc))
end Elementary

variable {A : Type} [Group A] [Fintype A]
  (N H : Subgroup A) [N.Normal] (θ : Irr (N.subgroupOf H))

local instance realizationIrreducible :
    Representation.IsIrreducible θ.realization.representation := θ.realization.irreducible
local instance realizationNonempty : Nonempty (Fin θ.realization.dimension) :=
  ⟨⟨0,θ.realization.degree_pos⟩⟩

variable
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    θ (conjugationAction (N.subgroupOf H) h l) = θ l)
  (hB : BrauerRealisationInput (InvariantLowerFiniteCoverR13.Cover
    (N.subgroupOf H) θ.realization.representation (OriginalOppositeParabolicRealizationR13.realization_invariant N H θ hinv)))
  (hNH : N ⊔ H = ⊤) (hC : Subgroup.centralizer (N : Set A) ≤ H)
  (P Q U W : Subgroup N)
  (hPproper : P < ⊤)
  (hLP : H.subgroupOf N ≤ P) (hLQ : H.subgroupOf N ≤ Q)
  (hUP : U ≤ P) (hWQ : W ≤ Q)
  (hfactorP : ∀ p : P, ∃ l : H.subgroupOf N, ∃ u : U, (p : N) = l * u)
  (hfactorQ : ∀ p : Q, ∃ l : H.subgroupOf N, ∃ w : W, (p : N) = l * w)
  [hUN : (U.subgroupOf P).Normal] [hWN : (W.subgroupOf Q).Normal]
  (hUQ : U ⊓ Q = ⊥) (hWP : W ⊓ P = ⊥)
  (k : ℕ) (hk : 0 < k) (hUcard : Nat.card U = k ^ 2) (hWcard : Nat.card W = k ^ 2)
  (hp : ∀ h : H,
    (P.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = P ∧
      U.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = U ∧
      Q.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = Q ∧
      W.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = W) ∨
    (P.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = Q ∧
      U.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = W ∧
      Q.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = P ∧
      W.map (OriginalParabolicPairActionR13.action N H h).toMonoidHom = U))
  (χ : Irr N)
  (hχ : (χ : N → ℂ) = inducedCharacterFunction P
    (fun p => θ (OrdinaryInductionPacketTotalR6.intersectionEquiv H N
      (projection P (H.subgroupOf N) U hLP hUP
        (levi_radical_disjoint (H.subgroupOf N) U Q hLQ hUQ) hfactorP p))))


include hinv hB hNH hC hPproper hLP hLQ hUP hWQ
  hfactorP hfactorQ hUN hWN hUQ hWP hk hUcard hWcard hp hχ in
theorem exists_original_realization :
    ∃ D : CyclotomicMatchedPairRealization N χ.realization (conjugationImage N),
      ∃ f : (N ⊓ H : Subgroup A) ≃* (D.normal ⊓ D.lower : Subgroup D.ambient),
        (∀ m, D.normalEquiv ⟨(f m).val, (f m).property.1⟩=⟨m.val,m.property.1⟩) ∧
        (∀ m, D.pair.alpha.character (f m)=
          θ ((CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N H).symm m)) := by
  have hLU := levi_radical_disjoint (H.subgroupOf N) U Q hLQ hUQ
  have hLW := levi_radical_disjoint (H.subgroupOf N) W P hLP hWP
  have hQproper := opposite_proper P Q (H.subgroupOf N) U W
    hPproper hLP hLQ hUP hWQ hUQ hWP hfactorP hfactorQ (hUcard.trans hWcard.symm)
  exact OriginalOppositeParabolicRealizationR13.exists_realization_with_original_intersection
    N H θ hinv hB hNH hC P Q U W hPproper hQproper hLP hLQ hUP hWQ hLU hLW
    hfactorP hfactorQ hUQ hWP k hk hUcard hWcard hp χ hχ

#check exists_original_realization
end Feit.OriginalOppositeParabolicManuscriptR48
