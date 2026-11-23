import Feit.E6O8OriginalFullActorR44
import Feit.E6ProperLeviActorGeometryR43

/-! Bind the route-specific pair supplement to the actual original chi
actor and its literal embedded normal group. The selected pair stabilizer
P belongs to the full regular semidirect product. Its words need not fix
chi: the retained correction proof obtains membership in the chi actor
after multiplication by the original normal group. The raw pair-image,
dual-normalizer intersection and proper Levi inputs remain explicit.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E6O8OriginalSupplementR44
open RegularSemilinearExtensionR8 E6O8OriginalFullActorR44

/-- The regular Levi factor K and the proper normal intersection L are
distinct. In particular K is not assumed to lie in the normal group. -/
theorem separate_regular_and_intersection {S T : Type} [Group S] [Group T]
    (N A K L P : Subgroup S) [N.Normal] (q : S →* T)
    (hNA : N ≤ A) (hKP : K ≤ P) (hker : q.ker ≤ N ⊔ K)
    (hlift : ∀ a ∈ A, ∃ delta ∈ P, q delta = q a)
    (hintersection : N ⊓ P = L) (hproper : L < N)
    (hCP : Subgroup.centralizer (N : Set S) ≤ P) :
    (N.subgroupOf A) ⊔ (P.subgroupOf A) = ⊤ ∧
      (N.subgroupOf A) ⊓ (P.subgroupOf A) = L.subgroupOf A ∧
      (N.subgroupOf A) ⊓ (P.subgroupOf A) < N.subgroupOf A ∧
      Subgroup.centralizer (N.subgroupOf A : Set A) ≤ P.subgroupOf A := by
  have hcover : (N.subgroupOf A) ⊔ (P.subgroupOf A) = ⊤ := by
    apply top_unique
    intro a ha
    obtain ⟨n, b, he⟩ := E6ProperLeviRouteSupplementR43.corrected_pair_factor
      N A K P q hNA hKP hker hlift a
    let nA : A := ⟨n.val, hNA n.property⟩
    let bA : A := ⟨b.val, b.property.1⟩
    have heA : a = nA * bA := Subtype.ext he
    rw [heA]
    exact ((N.subgroupOf A) ⊔ (P.subgroupOf A)).mul_mem
      ((show N.subgroupOf A ≤ (N.subgroupOf A) ⊔ (P.subgroupOf A) from le_sup_left)
        n.property)
      ((show P.subgroupOf A ≤ (N.subgroupOf A) ⊔ (P.subgroupOf A) from le_sup_right)
        b.property.2)
  have hinter : (N.subgroupOf A) ⊓ (P.subgroupOf A) = L.subgroupOf A := by
    ext a
    change (a.val ∈ N ∧ a.val ∈ P) ↔ a.val ∈ L
    change a.val ∈ N ⊓ P ↔ a.val ∈ L
    rw [hintersection]
  have hstrict : (N.subgroupOf A) ⊓ (P.subgroupOf A) < N.subgroupOf A := by
    refine lt_iff_le_and_ne.mpr ⟨inf_le_left, ?_⟩
    intro heq
    have hNL : N ≤ L := by
      intro n hn
      have hnA : (⟨n, hNA hn⟩ : A) ∈ (N.subgroupOf A) ⊓ (P.subgroupOf A) := by
        rw [heq]
        exact hn
      rw [hinter] at hnA
      exact hnA
    exact (ne_of_lt hproper) (le_antisymm (le_of_lt hproper) hNL)
  have hC : Subgroup.centralizer (N.subgroupOf A : Set A) ≤ P.subgroupOf A := by
    intro c hc
    apply hCP
    intro n hn
    exact congrArg Subtype.val (hc (⟨n, hNA hn⟩ : A) hn)
  exact ⟨hcover, hinter, hstrict, hC⟩

variable {N0 V E Q : Type} [Group N0] [Group V] [Group E] [Group Q]
  (j : N0 →* V) (c : V →* MulAut N0) (rho : E →* MulAut V)
  (b : E →* MulAut N0) (hj : Function.Injective j)
  (hc : ∀ v n, j (c v n) = v * j n * v⁻¹)
  (hb : ∀ e n, j (b e n) = rho e (j n))

include c b hj hc hb in
theorem ambient_normal : (special j rho).range.Normal where
  conj_mem := by
    rintro x ⟨n, rfl⟩ a
    exact ⟨action j c rho b hj hc hb a n,
      special_conjugation j c rho b hj hc hb a n⟩

theorem ambient_le_actor (chi : Irr N0) :
    (special j rho).range ≤ actor j c rho b hj hc hb chi := by
  rintro x ⟨n, rfl⟩
  exact (normalEmbedding j c rho b hj hc hb chi n).property

theorem normal_as_subgroupOf (chi : Irr N0) :
    normal j c rho b hj hc hb chi =
      (special j rho).range.subgroupOf (actor j c rho b hj hc hb chi) := by
  ext a
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Subtype.ext hn⟩

/-- These are the literal cover, lower and full-centralizer clauses
consumed by OriginalFullConclusion; no supplement is a premise. -/
theorem original_pair_geometry (chi : Irr N0)
    (K L P : Subgroup (V ⋊[rho] E)) (q : (V ⋊[rho] E) →* Q)
    (hKP : K ≤ P) (hker : q.ker ≤ (special j rho).range ⊔ K)
    (hlift : ∀ a ∈ actor j c rho b hj hc hb chi, ∃ delta ∈ P, q delta = q a)
    (hintersection : (special j rho).range ⊓ P = L)
    (hproper : L < (special j rho).range)
    (hCP : Subgroup.centralizer ((special j rho).range : Set (V ⋊[rho] E)) ≤ P) :
    let A := actor j c rho b hj hc hb chi
    let N := normal j c rho b hj hc hb chi
    N ⊔ P.subgroupOf A = ⊤ ∧
      N ⊓ P.subgroupOf A = L.subgroupOf A ∧
      N ⊓ P.subgroupOf A < N ∧
      Subgroup.centralizer (N : Set A) ≤ P.subgroupOf A := by
  letI : (special j rho).range.Normal := ambient_normal j c rho b hj hc hb
  have hgeom := separate_regular_and_intersection
    (special j rho).range (actor j c rho b hj hc hb chi) K L P q
    (ambient_le_actor j c rho b hj hc hb chi) hKP hker hlift hintersection hproper hCP
  rw [← normal_as_subgroupOf j c rho b hj hc hb chi] at hgeom
  exact hgeom

end Feit.E6O8OriginalSupplementR44
