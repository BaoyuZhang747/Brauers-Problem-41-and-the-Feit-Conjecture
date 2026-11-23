import Feit.ClassicalCompactSupportInterfaceR8

/-! Actual equivariant scheme isomorphisms preserve the fixed published
compact-support Euler trace. Different finite support cutoffs are compared
using the registered vanishing clause; no equality of the chosen cutoffs is
assumed. The acting-group homomorphism and scheme intertwining are literal. -/
noncomputable section
open scoped BigOperators
namespace Feit.CompactSupportIsomorphismR8
open ClassicalCompactSupportInterfaceR8
variable {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
  (hp : p.Prime) (C : PublishedCompactSupport k p)
  (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
  (X Y : Geometry k) (ell : CoefficientPrime p) (e : X.obj ≅ Y.obj)
  {G H : Type} [Group G] [Group H]
  (a : G →* CategoryTheory.Aut X.obj) (b : H →* CategoryTheory.Aut Y.obj)
  (f : G →* H)
  (he : ∀ g, (CategoryTheory.Aut.autMulEquivOfIso e) (a g)=b (f g))

include hp hIso he in
theorem degree_character (i : ℕ) (g : G) :
    (representation C X ell a i).character g=
      (representation C Y ell b i).character (f g) := by
  obtain ⟨E,hE⟩ := hIso inferInstance hp inferInstance X Y ell e i
  have hc : E.conj (representation C X ell a i g)=representation C Y ell b i (f g) := by
    apply LinearMap.ext
    intro v
    change E (C.automorphismRepresentation X ell i (a g) (E.symm v))=
      C.automorphismRepresentation Y ell i (b (f g)) v
    rw [hE,he g,E.apply_symm_apply]
  change LinearMap.trace ℂ _ (representation C X ell a i g)=
    LinearMap.trace ℂ _ (representation C Y ell b i (f g))
  rw [←hc,LinearMap.trace_conj']

include hp hSupport in
theorem degree_character_above (i : ℕ) (hi : C.lastDegree X ell < i) (g : G) :
    (representation C X ell a i).character g=0 := by
  have hd := hSupport inferInstance hp inferInstance X ell i hi
  letI : Subsingleton (Fin (C.dimension X ell i) → ℂ) := by rw [hd];infer_instance
  change LinearMap.trace ℂ _ (representation C X ell a i g)=0
  rw [Subsingleton.elim (representation C X ell a i g) 0,map_zero]

include hp hSupport in
theorem eulerTrace_extend (m : ℕ) (hm : C.lastDegree X ell≤m) (g : G) :
    eulerTrace C X ell a g=
      ∑ i ∈ Finset.range (m+1),(-1:ℂ)^i*(representation C X ell a i).character g := by
  unfold eulerTrace
  apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hm 1))
  intro i hi hni
  have hi' : C.lastDegree X ell < i := by
    simp only [Finset.mem_range,not_lt] at hni
    omega
  rw [degree_character_above hp C hSupport X ell a i hi',mul_zero]

include hp hSupport hIso he in
theorem eulerTrace_isomorphism (g : G) :
    eulerTrace C X ell a g=eulerTrace C Y ell b (f g) := by
  rw [eulerTrace_extend hp C hSupport X ell a
    (max (C.lastDegree X ell) (C.lastDegree Y ell)) (Nat.le_max_left _ _)]
  rw [eulerTrace_extend hp C hSupport Y ell b
    (max (C.lastDegree X ell) (C.lastDegree Y ell)) (Nat.le_max_right _ _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [degree_character hp C hIso X Y ell e a b f he i g]
end Feit.CompactSupportIsomorphismR8
