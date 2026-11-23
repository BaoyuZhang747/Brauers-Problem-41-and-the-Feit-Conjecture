import Feit.ConductorWidthThreshold
import Feit.ConductorWidthHyperplanes

/-! The literal range of missed full prime powers in the trace equality case.
The primes are transported by the configuration's actual prime/vector bijection.
No additional existence or orbit assertion is an input to the final theorem. -/

noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth
open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
attribute [local instance] characterFieldFinite characterFieldAbelian

/-- The primes whose entire primary conductor factor is absent from a value. -/
def missedFullPrimePowers (g : G) :
    Set {p : ℕ // p ∈ (characterConductor χ.character).primeFactors} :=
  {p | ¬ p.val ^ (characterConductor χ.character).factorization p.val ∣
    conductor (valueField χ.character g)}

theorem mem_missedFullPrimePowers_iff
    (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ))
    (e : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors} ≃
      {v : U // v ≠ 0})
    (he : ∀ p, localGroup χ.field p.val =
      Subgroup.zpowers (spaceInclusion U (Multiplicative.ofAdd (e p).val)))
    (g : G) (p : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors}) :
    letI := galoisAddAction (spaceInclusion U)
    p ∈ missedFullPrimePowers χ g ↔
      (e p).val ∈ Code.pointStabilizer (V := U) (ConductorWidthGalois.value χ g) := by
  letI := galoisAddAction (spaceInclusion U)
  change (¬ p.val ^ (conductor χ.field).factorization p.val ∣
    conductor (IntermediateField.adjoin ℚ {((ConductorWidthGalois.value χ g) : ℂ)})) ↔ _
  rw [value_full_prime_power_iff_moved χ.hasCyclotomicConductor
    (ConductorWidthGalois.value χ g) (Nat.prime_of_mem_primeFactors p.property)
    (Nat.dvd_of_mem_primeFactors p.property)]
  simp only [not_exists, not_and, not_not]
  change localGroup χ.field p.val ≤
    MulAction.stabilizer (χ.field ≃ₐ[ℚ] χ.field) (ConductorWidthGalois.value χ g) ↔ _
  rw [he p, Subgroup.zpowers_le]
  rfl

/-- Every actual missed set is the whole prime set or a transported hyperplane,
and every such set occurs for an original element of the group. -/
theorem missedFullPrimePowers_range_of_configuration
    (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ))
    (e : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors} ≃
      {v : U // v ≠ 0})
    (he : ∀ p, localGroup χ.field p.val =
      Subgroup.zpowers (spaceInclusion U (Multiplicative.ofAdd (e p).val)))
    (horbit : ∀ g : G, Nat.card (MulAction.orbit (spaceSubgroup U)
      (ConductorWidthGalois.value χ g)) ≤ 2) :
    Set.range (missedFullPrimePowers χ) =
      insert Set.univ (Set.range (fun H :
        {H : Submodule (ZMod 2) U //
          Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) U} =>
        {p | (e p).val ∈ H.val})) := by
  classical
  letI := galoisAddAction (spaceInclusion U)
  have hset (g : G) : missedFullPrimePowers χ g =
      {p | (e p).val ∈ Code.pointStabilizer (V := U) (ConductorWidthGalois.value χ g)} := by
    ext p
    exact mem_missedFullPrimePowers_iff χ U e he g p
  ext S
  constructor
  · rintro ⟨g, rfl⟩
    let K := Code.pointStabilizer (V := U) (ConductorWidthGalois.value χ g)
    by_cases htop : K = ⊤
    · apply Set.mem_insert_iff.mpr
      left
      rw [hset g]
      change {p | (e p).val ∈ K} = Set.univ
      simp only [htop, Submodule.mem_top, Set.ofPred_true]
    · have hsmall : Nat.card (AddAction.orbit U (ConductorWidthGalois.value χ g)) ≤ 2 := by
        have heq := galois_orbit_eq_range_orbit (spaceInclusion U)
          (ConductorWidthGalois.value χ g)
        exact (congrArg (fun s : Set χ.field => Nat.card s) heq).trans_le (horbit g)
      have hdim := (Code.orbit_card_le_two_iff (ConductorWidthGalois.value χ g)).mp hsmall
      have hlt := Submodule.finrank_lt htop
      change Module.finrank (ZMod 2) K < Module.finrank (ZMod 2) U at hlt
      have hH : Module.finrank (ZMod 2) K + 1 = Module.finrank (ZMod 2) U := by
        change Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) K + 1 at hdim
        omega
      exact Set.mem_insert_of_mem _ ⟨⟨K, hH⟩, (hset g).symm⟩
  · intro hS
    rcases Set.mem_insert_iff.mp hS with rfl | ⟨H, rfl⟩
    · refine ⟨1, ?_⟩
      rw [hset 1, identity_value_stabilizer_eq_top]
      simp only [Submodule.mem_top, Set.ofPred_true]
    · obtain ⟨g, hg⟩ := exists_value_stabilizer_eq_hyperplane χ U horbit H.val H.property
      refine ⟨g, ?_⟩
      rw [hset g, hg]

/-- Final paragraph of the threshold equality case, with a literal range equality
for the conductor prime powers and the actual prime/nonzero-vector bijection. -/
theorem threshold_missedFullPrimePowers_range {k : ℕ} (hk : 2 ≤ k)
    (hcount : (characterConductor χ.character).primeFactors.card = 2 ^ k - 1)
    (hwidth : width χ.character = k) :
    ∃ (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ))
      (e : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors} ≃
        {v : U // v ≠ 0}),
      Module.finrank (ZMod 2) U = k ∧
      (∀ p, localGroup χ.field p.val =
        Subgroup.zpowers (spaceInclusion U (Multiplicative.ofAdd (e p).val))) ∧
      Set.range (missedFullPrimePowers χ) =
        insert Set.univ (Set.range (fun H :
          {H : Submodule (ZMod 2) U //
            Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) U} =>
          {p | (e p).val ∈ H.val})) := by
  obtain ⟨U, hconfig, horbit⟩ := (threshold_rigidity χ hk hcount).mp hwidth
  obtain ⟨hdim, _, e, he⟩ := hconfig
  exact ⟨U, e, hdim, he, missedFullPrimePowers_range_of_configuration χ U e he horbit⟩

end Feit.ConductorWidthTrace
