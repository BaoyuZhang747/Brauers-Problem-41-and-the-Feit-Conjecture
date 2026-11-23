import Feit.G2IsolatedOriginalCasesR43

/-!
Original nonidentity isolated G2 application with the source boundaries
separated. Bonnafé Proposition 4.9/Table 1 gives the possible parameter
orders; the semisimple p-prime-order input excludes order three in
characteristic three. The residue exhaustion and choice of the corresponding
native branch are proved here. The same original parameter and character
index every source-binding request. The retained packet may use a chosen
conjugate representative; no equality with its internal parameter is
claimed by this interface alone.

`OriginalSourceBinding` describes the original torus/Jordan/HC dictionaries
needed by the three retained constructions. It is not asserted to follow
from Bonnafé alone. Its fields contain raw source data, not matched pairs,
extensions, rationality or the desired relation. SV Theorem 5.1/Corollary
5.1 and ordinary isogeny covariance retain their separate existing inputs
inside the Jordan dictionaries.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Feit.G2IsolatedClassificationApplicationR43
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open G2OrderTwoNonsplitOriginalUnionR43 G2IsolatedOriginalCasesR43

/-- The published classification and its characteristic restriction,
before any character-theoretic construction is used. -/
structure ParameterClassification (p : ℕ) (D : Type) [Group D]
    (isolated : D → Prop) : Prop where
  orders : ∀ s, isolated s → s ≠ 1 → orderOf s = 2 ∨ orderOf s = 3
  semisimple_order : ∀ s, isolated s → Nat.Coprime (orderOf s) p

/-- Exact original source binding, requested only in the case that occurs.
The common parameter s and occurrence in its original series index all
three requests. Each result is the raw source packet already used by the
corresponding native branch. Original representative transport remains
part of constructing this binding, not a consequence of this structure. -/
structure OriginalSourceBinding (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (D : Type) [Group D] (isolated : D → Prop)
    (series : D → Set (Irr (fixed (pointEnd L sigma) r))) : Prop where
  order_two : ∀ s, isolated s → s ≠ 1 → orderOf s = 2 →
    ∀ chi ∈ series s, Nonempty (OrderTwoInputs L G sigma f r hr chi)
  order_three_split : ∀ s, isolated s → s ≠ 1 → orderOf s = 3 →
    p ^ f % 3 = 1 → ∀ chi ∈ series s,
      Nonempty (G2SplitRawSourceR43.Inputs (pointEnd L sigma) r hr p (p ^ f) chi)
  order_three_nonsplit : ∀ s, isolated s → s ≠ 1 → orderOf s = 3 →
    p ^ f % 3 = 2 → ∀ chi ∈ series s,
      Nonempty (NonsplitInputs p L G sigma f r hr chi)

/-- The precise source classification exhausts the native cases; no
three-way case disjunction is assumed of the desired relation. -/
theorem source_cases
    (p : ℕ) (L : Type) [Field L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f r : ℕ) (hr : 0 < r) [Fintype (fixed (pointEnd L sigma) r)]
    (D : Type) [Group D] (isolated : D → Prop)
    (series : D → Set (Irr (fixed (pointEnd L sigma) r)))
    (C : ParameterClassification p D isolated)
    (B : OriginalSourceBinding p L G sigma f r hr D isolated series)
    (s : D) (hs : isolated s) (hs1 : s ≠ 1)
    (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : chi ∈ series s) :
    Nonempty (SourceCases p L G sigma f r hr chi) := by
  rcases C.orders s hs hs1 with htwo | hthree
  · obtain ⟨data⟩ := B.order_two s hs hs1 htwo chi hchi
    exact ⟨Sum.inl (Sum.inl data)⟩
  · have hcop : Nat.Coprime 3 p := by
      simpa only [hthree] using C.semisimple_order s hs
    have hnot : ¬3 ∣ p ^ f :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp (hcop.pow_right f)
    have hzero : p ^ f % 3 ≠ 0 := fun h => hnot (Nat.dvd_of_mod_eq_zero h)
    have hlt : p ^ f % 3 < 3 := Nat.mod_lt _ (by decide)
    have hresidue : p ^ f % 3 = 1 ∨ p ^ f % 3 = 2 := by omega
    rcases hresidue with hsplit | hnonsplit
    · obtain ⟨data⟩ := B.order_three_split s hs hs1 hthree hsplit chi hchi
      exact ⟨Sum.inr data⟩
    · obtain ⟨data⟩ := B.order_three_nonsplit s hs hs1 hthree hnonsplit chi hchi
      exact ⟨Sum.inl (Sum.inr data)⟩

/-- The original nonidentity isolated conclusion, conditional on the
separate precise classification and original source bindings above. -/
theorem original_isolated_relation
    (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharP L p]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (f r : ℕ) (hr : 0 < r)
    (hperiod : (p = 3 ∧ r = 2 * f) ∨ (p ≠ 3 ∧ r = f))
    [Fintype (fixed (pointEnd L sigma) r)] (hq : 3 ≤ p ^ f)
    (A : G2OriginalIsolatedOddR29.FieldRecognition
      (automorphism (pointEnd L sigma) r hr) r)
    (hcard : Nat.card (fixed (pointEnd L sigma) r) =
      (p ^ f) ^ 6 * ((p ^ f) ^ 2 - 1) * ((p ^ f) ^ 6 - 1))
    (D : Type) [Group D] (isolated : D → Prop)
    (series : D → Set (Irr (fixed (pointEnd L sigma) r)))
    (C : ParameterClassification p D isolated)
    (B : OriginalSourceBinding p L G sigma f r hr D isolated series)
    (s : D) (hs : isolated s) (hs1 : s ≠ 1)
    (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : chi ∈ series s)
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) r)
      chi.realization (characterStabilizer chi)) := by
  obtain ⟨data⟩ := source_cases p L G sigma f r hr D isolated series C B s hs hs1 chi hchi
  exact original_relation_of_source_cases p L G sigma f r hr hperiod hq A hcard chi hBrauer data

end Feit.G2IsolatedClassificationApplicationR43
