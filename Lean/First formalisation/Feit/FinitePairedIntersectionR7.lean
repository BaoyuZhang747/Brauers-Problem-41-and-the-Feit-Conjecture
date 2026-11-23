import Feit.FinitePairedWordGroupsR7
import Feit.SubgroupMappedJoinPreimageR7

/-! The actual finite-point preimage of the generated algebraic middle group.
A product factorization proves the intersection; rationality is not inferred
for arbitrary elements of the algebraic coefficient subgroup. -/
noncomputable section
namespace Feit.FinitePairedIntersectionR7
open EmbeddedAutomorphismPairsR7 FinitePairedExtensionR7
variable {G H : Type*} [Group G] [Group H] (j : H→*G)

def rawMiddle (M : Subgroup G) (t r : pairs j) (z : H) : Subgroup (FiniteExtension j) :=
  TwoStepWordExtensionR7.middle ((M.comap j).map SemidirectProduct.inl) ⟨z,t⟩ ⟨1,r⟩

def rawUpper (M : Subgroup G) (a t r : pairs j) (y z : H) : Subgroup (FiniteExtension j) :=
  TwoStepWordExtensionR7.upper ((M.comap j).map SemidirectProduct.inl) ⟨z,t⟩ ⟨1,r⟩ ⟨y,a⟩

theorem embedded_preimage (M : Subgroup G) :
    (PairedSourceExtensionR7.embedded j M).comap (inclusion j)=
      (M.comap j).map (SemidirectProduct.inl : H→*FiniteExtension j) := by
  ext x
  constructor
  · rintro ⟨m,hm,he⟩
    have hl : m=j x.left := congrArg (fun z : Extension j => z.left) he
    have hr : (1 : pairs j)=x.right := congrArg (fun z : Extension j => z.right) he
    refine ⟨x.left,?_,?_⟩
    · change j x.left∈M
      exact hl ▸ hm
    · apply SemidirectProduct.ext
      · rfl
      · exact hr
  · rintro ⟨v,hv,rfl⟩
    exact ⟨j v,hv,rfl⟩

theorem element_normalizes (hj : Function.Injective j) (M : Subgroup G) (a : pairs j) (y : G)
    (hpres : ∀x,(MulAut.conj y*algebraic j a) x∈M ↔ x∈M) :
    (⟨y,a⟩ : Extension j)∈Subgroup.normalizer ((PairedSourceExtensionR7.embedded j M) : Set (Extension j)) := by
  have hs : (SemidirectSourceExtensionR7.embedded M).comap (forget j)=PairedSourceExtensionR7.embedded j M := by
    rw [←PairedSourceExtensionR7.forget_embedded j M,Subgroup.comap_map_eq_self_of_injective (forget_injective j hj)]
  have hh : (⟨y,a⟩ : Extension j)∈(Subgroup.normalizer ((SemidirectSourceExtensionR7.embedded M) : Set _)).comap (forget j) :=
    SemidirectSourceExtensionR7.element_normalizes M y (algebraic j a) hpres
  have hh' := (SemidirectSourceExtensionR7.embedded M).le_normalizer_comap (forget j) hh
  simpa only [hs] using hh'

theorem middle_preimage (hj : Function.Injective j) (M : Subgroup G)
    (t r : pairs j) (z : H)
    (ht : ∀x,(MulAut.conj (j z)*algebraic j t) x∈M ↔ x∈M)
    (hr : ∀x,algebraic j r x∈M ↔ x∈M) :
    (PairedSourceExtensionR7.B00 j M t r (j z)).comap (inclusion j)=rawMiddle j M t r z := by
  let K : Subgroup (FiniteExtension j) := Subgroup.closure {(⟨z,t⟩ : FiniteExtension j),(⟨1,r⟩ : FiniteExtension j)}
  have hmap : K.map (inclusion j)=Subgroup.closure {(⟨j z,t⟩ : Extension j),(⟨1,r⟩ : Extension j)} := by
    change (Subgroup.closure {(⟨z,t⟩ : FiniteExtension j),(⟨1,r⟩ : FiniteExtension j)}).map (inclusion j)=_
    rw [MonoidHom.map_closure]
    simp only [Set.image_insert_eq,Set.image_singleton,inclusion_element,map_one]
  have hn : K.map (inclusion j)≤Subgroup.normalizer ((PairedSourceExtensionR7.embedded j M) : Set _) := by
    rw [hmap]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rcases (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hx :
      x=(⟨j z,t⟩ : Extension j) ∨ x=(⟨1,r⟩ : Extension j)) with rfl|rfl
    · exact element_normalizes j hj M t (j z) ht
    · apply element_normalizes j hj M r 1
      intro x
      simpa only [map_one,one_mul] using hr x
  have he := SubgroupMappedJoinPreimageR7.comap_join_map (inclusion j)
    (PairedSourceExtensionR7.embedded j M) K hn
  rw [hmap,embedded_preimage] at he
  exact he

theorem field_normalizes_middle (hj : Function.Injective j) (M : Subgroup G)
    (a t r : pairs j) (y z : H)
    (ht : ∀x,(MulAut.conj (j z)*algebraic j t) x∈M ↔ x∈M)
    (hr : ∀x,algebraic j r x∈M ↔ x∈M)
    (hA : (⟨j y,a⟩ : Extension j)∈Subgroup.normalizer ((PairedSourceExtensionR7.B00 j M t r (j z)) : Set _)) :
    (⟨y,a⟩ : FiniteExtension j)∈Subgroup.normalizer ((rawMiddle j M t r z) : Set _) := by
  have hh0 : (⟨y,a⟩ : FiniteExtension j)∈(Subgroup.normalizer ((PairedSourceExtensionR7.B00 j M t r (j z)) : Set (Extension j))).comap (inclusion j) := hA
  have hh := (PairedSourceExtensionR7.B00 j M t r (j z)).le_normalizer_comap (inclusion j) hh0
  simpa only [middle_preimage j hj M t r z ht hr] using hh

theorem power_mem (hj : Function.Injective j) (M : Subgroup G)
    (a t r : pairs j) (y z : H)
    (ht : ∀x,(MulAut.conj (j z)*algebraic j t) x∈M ↔ x∈M)
    (hr : ∀x,algebraic j r x∈M ↔ x∈M) (k : ℕ)
    (hp : (⟨j y,a⟩ : Extension j)^k∈PairedSourceExtensionR7.B00 j M t r (j z)) :
    (⟨y,a⟩ : FiniteExtension j)^k∈rawMiddle j M t r z := by
  rw [←middle_preimage j hj M t r z ht hr]
  change inclusion j ((⟨y,a⟩ : FiniteExtension j)^k)∈PairedSourceExtensionR7.B00 j M t r (j z)
  rw [map_pow,inclusion_element]
  exact hp

end Feit.FinitePairedIntersectionR7
