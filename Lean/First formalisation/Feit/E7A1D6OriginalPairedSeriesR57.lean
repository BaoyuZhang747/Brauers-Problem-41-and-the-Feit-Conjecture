import Feit.E7CentralLiftNonconjugacyR39
import Feit.OrdinaryTwistDeterminant

/-! Same-parameter ambient series separation. The original geometric
centralizer-lift argument is reused, then transported along the actual
finite-to-geometric homomorphism. Rational-series partition and central
linear twisting remain uniform published inputs on the actual finite group;
no inhabitant or geometric-to-rational surjectivity is inferred. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6OriginalPairedSeriesR57

/-- The published rational partition, restricted to semisimple parameters. -/
def RationalPartitionInput {G T : Type*} [Group G] [Group T]
    (semisimple : T → Prop) (series : T → Set (Irr G)) : Prop :=
  ∀ s t, semisimple s → semisimple t →
    ¬ IsConj s t → Disjoint (series s) (series t)

/-- The published central action on every semisimple rational series. -/
def CentralActionInput {G T : Type*} [Group G] [Group T]
    (semisimple : T → Prop) (series : T → Set (Irr G))
    (Z : Subgroup T) (duality : Z →* (G →* ℂˣ)) : Prop :=
  ∀ (z : Z) s, semisimple s →
    ∀ chi ∈ series s, chi.twist (duality z) ∈ series (z.val * s)

/-- An actual finite conjugator would give a forbidden geometric conjugator. -/
theorem original_not_isConj {T K H : Type*} [Group T] [Group K] [Group H]
    (i : T →* K) (pi : K →* H) (s z : T)
    (hker : ∀ x, pi x = 1 → x ∈ Subgroup.center K)
    (hlift : ∀ y, Commute y (pi (i s)) →
      ∃ m, Commute m (i s) ∧ pi m = y)
    (hz : pi (i z) = 1) (hne : i z ≠ 1) : ¬ IsConj s (z * s) := by
  intro h
  apply E7CentralLiftNonconjugacyR39.not_isConj_of_centralizer_lifts
    pi (i s) (i z) hker hlift hz hne
  obtain ⟨n, hn⟩ := isConj_iff.mp h
  apply isConj_iff.mpr
  refine ⟨i n, ?_⟩
  simpa only [map_mul, map_inv] using congrArg i hn

/-- Original series disjointness and the SAME quotient-line twist are derived
from uniform published rules and the actual geometric lift data. -/
theorem original_series_pair {G T K H : Type*}
    [Group G] [Group T] [Group K] [Group H]
    (i : T →* K) (pi : K →* H) (s : T) (Z : Subgroup T) (z : Z)
    (hker : ∀ x, pi x = 1 → x ∈ Subgroup.center K)
    (hlift : ∀ y, Commute y (pi (i s)) →
      ∃ m, Commute m (i s) ∧ pi m = y)
    (hz : pi (i z.val) = 1) (hne : i z.val ≠ 1)
    (semisimple : T → Prop) (series : T → Set (Irr G))
    (partition : RationalPartitionInput semisimple series)
    (duality : Z →* (G →* ℂˣ))
    (centralAction : CentralActionInput semisimple series Z duality)
    (hs : semisimple s) (hzs : semisimple (z.val * s))
    (S : Subgroup G) [S.Normal] (epsilon : G ⧸ S →* ℂˣ)
    (hline : duality z = epsilon.comp (QuotientGroup.mk' S)) :
    Disjoint (series s) (series (z.val * s)) ∧
      ∀ chi ∈ series s,
        chi.twist (epsilon.comp (QuotientGroup.mk' S)) ∈ series (z.val * s) := by
  refine ⟨partition s (z.val * s) hs hzs
    (original_not_isConj i pi s z.val hker hlift hz hne), ?_⟩
  intro chi hchi
  rw [← hline]
  exact centralAction z s hs chi hchi

end Feit.E7A1D6OriginalPairedSeriesR57
