import Feit.MackeyRestriction
import Feit.SubgroupIndex

/-!
# Normalized induced restrictions through a common group

This extends the proved product-factorization count to a homomorphism from
a common group `T`. It derives the literal Mackey restriction and the actual
index equality, then compares normalized induced characters in two ambient
groups. In the normal-base application `T` is the common centralizer; the
embedding maps, product covers, and equal preimages are geometric hypotheses.
Neither Mackey formula nor an equality of induced characters is an input.
-/

noncomputable section

namespace Feit.NormalizedMackeyRestriction

open scoped BigOperators Classical
open NormalInductionCriterion

variable {G T : Type*} [Group G] [Group T] (H : Subgroup G) (j : T →* G)

/-- The actual homomorphism from the preimage subgroup into `H`. -/
def preimageMap : H.comap j →* H where
  toFun c := ⟨j c, c.property⟩
  map_one' := Subtype.ext j.map_one
  map_mul' a b := Subtype.ext (j.map_mul a b)

/-- The homomorphism version of the repeated-factorization count. Its
fibres are the actual preimage subgroup, so injectivity is unnecessary. -/
theorem sum_hom_factorizations [Fintype G] [Fintype T] {F : Type*} [CommRing F]
    (cover : ∀ g : G, ∃ t : T, ∃ h : H, g = j t * (h : G)) (f : G → F) :
    (∑ t : T, ∑ h : H, f (j t * (h : G))) =
      (Nat.card (H.comap j) : F) * ∑ g : G, f g := by
  classical
  choose t h ht using cover
  let c (p : T × H) : H.comap j :=
    ⟨(t (j p.1 * (p.2 : G)))⁻¹ * p.1, by
      change j ((t (j p.1 * (p.2 : G)))⁻¹ * p.1) ∈ H
      rw [j.map_mul, j.map_inv]
      have he : (j (t (j p.1 * (p.2 : G))))⁻¹ * j p.1 =
          (h (j p.1 * (p.2 : G)) : G) * (p.2 : G)⁻¹ := by
        have hh := ht (j p.1 * (p.2 : G))
        calc
          _ = ((j (t (j p.1 * (p.2 : G))))⁻¹ *
              (j p.1 * (p.2 : G))) * (p.2 : G)⁻¹ := by group
          _ = ((j (t (j p.1 * (p.2 : G))))⁻¹ *
              (j (t (j p.1 * (p.2 : G))) *
                (h (j p.1 * (p.2 : G)) : G))) * (p.2 : G)⁻¹ :=
            congrArg (fun a => (j (t (j p.1 * (p.2 : G))))⁻¹ * a *
              (p.2 : G)⁻¹) hh
          _ = _ := by group
      rw [he]
      exact H.mul_mem (h _).property (H.inv_mem p.2.property)⟩
  let E : (T × H) ≃ (G × H.comap j) :=
    { toFun := fun p => ⟨j p.1 * (p.2 : G), c p⟩
      invFun := fun q =>
        ⟨t q.1 * (q.2 : T),
          ⟨(j (q.2 : T))⁻¹ * (h q.1 : G),
            H.mul_mem (H.inv_mem q.2.property) (h q.1).property⟩⟩
      left_inv := by
        intro p
        apply Prod.ext
        · change t (j p.1 * (p.2 : G)) *
            ((t (j p.1 * (p.2 : G)))⁻¹ * p.1) = _
          group
        · apply Subtype.ext
          change (j ((t (j p.1 * (p.2 : G)))⁻¹ * p.1))⁻¹ *
            (h (j p.1 * (p.2 : G)) : G) = _
          rw [j.map_mul, j.map_inv]
          have hh := ht (j p.1 * (p.2 : G))
          calc
            _ = (j p.1)⁻¹ * (j (t (j p.1 * (p.2 : G))) *
                (h (j p.1 * (p.2 : G)) : G)) := by group
            _ = _ := by rw [← hh]; group
      right_inv := by
        rintro ⟨g, d⟩
        have he : j (t g * (d : T)) * ((j (d : T))⁻¹ * (h g : G)) = g := by
          simpa only [j.map_mul, mul_assoc, mul_inv_cancel_left] using (ht g).symm
        apply Prod.ext
        · exact he
        · apply Subtype.ext
          change (t (j (t g * (d : T)) * ((j (d : T))⁻¹ * (h g : G))))⁻¹ *
            (t g * (d : T)) = (d : T)
          rw [he]
          group }
  have he := Fintype.sum_equiv E
    (fun p : T × H => f (j p.1 * (p.2 : G)))
    (fun q : G × H.comap j => f q.1) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← Finset.mul_sum] using he

variable [H.Normal]

/-- Normality reverses the product cover through the given homomorphism. -/
theorem factor_reverse_hom
    (cover : ∀ g : G, ∃ h : H, ∃ t : T, g = (h : G) * j t) :
    ∀ g : G, ∃ t : T, ∃ h : H, g = j t * (h : G) := by
  intro g
  obtain ⟨h, t, rfl⟩ := cover g
  refine ⟨t, normalConjugation H (j t) h, ?_⟩
  simp [mul_assoc]

/-- Equality of actual coset indices, derived from the product cover. -/
theorem preimage_index_eq
    (cover : ∀ g : G, ∃ h : H, ∃ t : T, g = (h : G) * j t) :
    (H.comap j).index = H.index :=
  index_comap_eq_of_factor j H (factor_reverse_hom H j cover)

/-- The preimage map intertwines the literal normal conjugation maps. -/
theorem preimageMap_conjugation (t : T) (c : H.comap j) :
    preimageMap H j (normalConjugation (H.comap j) t c) =
      normalConjugation H (j t) (preimageMap H j c) := by
  apply Subtype.ext
  change j (t⁻¹ * (c : T) * t) = (j t)⁻¹ * j c * j t
  simp

/-- The finite-sum Mackey restriction through a common group. A quotient
map is allowed: the actual preimage handles its kernel automatically. -/
theorem restrict_induced_comp [Finite G] [Finite T]
    (cover : ∀ g : G, ∃ h : H, ∃ t : T, g = (h : G) * j t)
    (χ : OrdinaryIrreducibleCharacter H) (t : T) :
    inducedCharacterFunction H χ.character (j t) =
      inducedCharacterFunction (H.comap j) (fun c => χ.character (preimageMap H j c)) t := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype T := Fintype.ofFinite T
  change inducedCharacterFunctionOver H χ.character (j t) =
    inducedCharacterFunctionOver (H.comap j) (fun c => χ.character (preimageMap H j c)) t
  by_cases ht : j t ∈ H
  · let n : H := ⟨j t, ht⟩
    let c : H.comap j := ⟨t, ht⟩
    change inducedCharacterFunctionOver H χ.character (n : G) =
      inducedCharacterFunctionOver (H.comap j)
        (fun d => χ.character (preimageMap H j d)) (c : T)
    rw [induced_restriction, induced_restriction]
    simp_rw [preimageMap_conjugation]
    have he : (Nat.card (H.comap j) : ℂ) *
        (∑ x : G, χ.character (normalConjugation H x n)) =
        (Nat.card H : ℂ) * ∑ x : T, χ.character (normalConjugation H (j x) n) := by
      rw [← sum_hom_factorizations H j (factor_reverse_hom H j cover)]
      have hv (x : T) (h : H) :
          χ.character (normalConjugation H (j x * (h : G)) n) =
            χ.character (normalConjugation H (j x) n) :=
        congrFun (conjugate_character_mul_right H χ (j x) h) n
      simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, Finset.mul_sum]
    have hc : (Nat.card (H.comap j) : ℂ) ≠ 0 := induction_denominator_ne_zero _
    have hh : (Nat.card H : ℂ) ≠ 0 := induction_denominator_ne_zero _
    change (Nat.card H : ℂ)⁻¹ * (∑ x : G, χ.character (normalConjugation H x n)) =
      (Nat.card (H.comap j) : ℂ)⁻¹ * ∑ x : T, χ.character (normalConjugation H (j x) n)
    field_simp
    simpa only [mul_comm] using he
  · rw [induced_off_normal H _ _ ht, induced_off_normal (H.comap j) _ t ht]

omit [H.Normal] in
/-- The denominator is the actual degree of the literal induced character. -/
theorem induced_degree [Finite G] (χ : OrdinaryIrreducibleCharacter H) :
    inducedCharacterFunction H χ.character 1 = (H.index : ℂ) * (χ.degree : ℂ) := by
  rw [← inducedCharacterFunctionOver_complex_eq,
    inducedCharacterFunctionOver_one_eq_index_mul, χ.character_one]

omit [H.Normal] in
/-- Equal actual subgroups and normalized inducing values give equal
normalized induction sums, with their actual common subgroup index. -/
theorem normalized_induced_equal_subgroups [Finite T]
    (C D : Subgroup T) (hCD : C = D) (f : C → ℂ) (g : D → ℂ) (d e : ℂ)
    (hnormalized : ∀ t : T, ∀ hc : t ∈ C, ∀ hd : t ∈ D,
      f ⟨t, hc⟩ / d = g ⟨t, hd⟩ / e) (t : T) :
    inducedCharacterFunction C f t / ((C.index : ℂ) * d) =
      inducedCharacterFunction D g t / ((D.index : ℂ) * e) := by
  subst D
  exact normalized_induced_eq_of_normalized_values C f g d e (C.index : ℂ)
    (fun c => hnormalized c c.property c.property) t

/-- Normalized restrictions of inductions in two ambient groups agree
through a common group whenever the actual preimages coincide and the
inducing restrictions agree after normalization. Both Mackey formulas and
the index identities are derived above, not supplied as premises. -/
theorem normalized_restrictions_eq [Finite G] [Finite T]
    {G' : Type*} [Group G'] [Finite G'] (K : Subgroup G') [K.Normal] (k : T →* G')
    (cover : ∀ g : G, ∃ h : H, ∃ t : T, g = (h : G) * j t)
    (cover' : ∀ g : G', ∃ h : K, ∃ t : T, g = (h : G') * k t)
    (hpreimage : H.comap j = K.comap k)
    (χ : OrdinaryIrreducibleCharacter H) (ψ : OrdinaryIrreducibleCharacter K)
    (hnormalized : ∀ t : T, ∀ hc : j t ∈ H, ∀ hd : k t ∈ K,
      χ.character ⟨j t, hc⟩ / (χ.degree : ℂ) =
        ψ.character ⟨k t, hd⟩ / (ψ.degree : ℂ)) (t : T) :
    inducedCharacterFunction H χ.character (j t) /
        inducedCharacterFunction H χ.character 1 =
      inducedCharacterFunction K ψ.character (k t) /
        inducedCharacterFunction K ψ.character 1 := by
  rw [induced_degree, induced_degree,
    ← preimage_index_eq H j cover, ← preimage_index_eq K k cover',
    restrict_induced_comp H j cover, restrict_induced_comp K k cover']
  exact normalized_induced_equal_subgroups (H.comap j) (K.comap k) hpreimage
    (fun c => χ.character (preimageMap H j c))
    (fun c => ψ.character (preimageMap K k c)) (χ.degree : ℂ) (ψ.degree : ℂ)
    hnormalized t

/-- The same conclusion for actual irreducibles affording the two
induction sums. The denominators are their literal ordinary degrees. -/
theorem normalized_ordinary_restrictions_eq [Finite G] [Finite T]
    {G' : Type*} [Group G'] [Finite G'] (K : Subgroup G') [K.Normal] (k : T →* G')
    (cover : ∀ g : G, ∃ h : H, ∃ t : T, g = (h : G) * j t)
    (cover' : ∀ g : G', ∃ h : K, ∃ t : T, g = (h : G') * k t)
    (hpreimage : H.comap j = K.comap k)
    (χ : OrdinaryIrreducibleCharacter H) (ψ : OrdinaryIrreducibleCharacter K)
    (hnormalized : ∀ t : T, ∀ hc : j t ∈ H, ∀ hd : k t ∈ K,
      χ.character ⟨j t, hc⟩ / (χ.degree : ℂ) =
        ψ.character ⟨k t, hd⟩ / (ψ.degree : ℂ))
    (Ξ : OrdinaryIrreducibleCharacter G) (Ψ : OrdinaryIrreducibleCharacter G')
    (hΞ : Ξ.character = inducedCharacterFunction H χ.character)
    (hΨ : Ψ.character = inducedCharacterFunction K ψ.character) (t : T) :
    Ξ.character (j t) / (Ξ.degree : ℂ) = Ψ.character (k t) / (Ψ.degree : ℂ) := by
  rw [← Ξ.character_one, ← Ψ.character_one, hΞ, hΨ]
  exact normalized_restrictions_eq H j K k cover cover' hpreimage χ ψ hnormalized t

end Feit.NormalizedMackeyRestriction
