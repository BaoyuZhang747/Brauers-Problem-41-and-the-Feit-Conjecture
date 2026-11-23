import Feit.D4TwoTrivialCentralCoverR54
import Feit.D4TwoMovedCentralCoverR54
import Feit.D4TwoFixedCentralCoverR54

/-! Executable assembly of the three original D4(2) cover constructions.
Every case concerns the same prescribed universal cover and character.
The graph-complement identification may be chosen per case, so normalizing
a nontrivial central kernel to coordinate zero does not silently impose a
single globally fixed labelling. Actual table/quotient/complement population
and exhaustion remain INTERNAL obligations, explicitly quantified below.
No matched pair, source conclusion or ambient extension is a raw-case field.
The local C2 and W(E8) extension statements retain their precise published
input roles. This assembly does not rerun or certify the 143-row census. -/
noncomputable section
set_option Elab.async false
namespace Feit.D4TwoOriginalCasesR54
open D4TwoTrivialCentralCoverR54 (graphStabilizer restrictedAction)
open D4TwoMovedCentralCoverR54 (graph)
open D4TwoFixedCentralCoverR54 (fixedActors actor)

/-- An actual complement dictionary on this cover, independent of any
matched-pair conclusion. It can be relabelled with the chosen central kernel. -/
structure Complement (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple) where
  phi : Equiv.Perm (Fin 3) →* MulAut simple.Carrier
  E : (simple.Carrier ⋊[phi] Equiv.Perm (Fin 3)) ≃* MulAut cover.Carrier
  action : ∀ x u, cover.cover.projection (E x u) =
    x.left * phi x.right (cover.cover.projection u) * x.left⁻¹
  inner : ∀ u, E (SemidirectProduct.inl (cover.cover.projection u)) = MulAut.conj u

/-- Primitive original-case data. The two extension inputs are exactly
the local/table statements used by the manuscript, not the final relation. -/
inductive RawCase (simple : NonabelianFiniteSimpleGroup.{0})
    (cover : FiniteUniversalCover simple)
    (chi : OrdinaryIrreducibleCharacter cover.Carrier) : Type 1 where
  | trivial (C : Complement simple cover)
      (rho : OrdinaryIrreducibleCharacter simple.Carrier)
      (htrace : ∀ u, rho.character (cover.cover.projection u) = chi.character u)
      (hrat : rho.field = ⊥)
      (hloc : ∀ H : Subgroup (graphStabilizer C.phi rho), Nat.card H = 2 →
        ∃ X : Irr (simple.Carrier ⋊[S3SemidirectParityR11.restrictedAction
          (graphStabilizer C.phi rho) (restrictedAction C.phi rho) H] H),
          X.field = ⊥ ∧ ∀ s, X (SemidirectProduct.inl s) = rho.character s) :
      RawCase simple cover chi
  | moved (C : Complement simple cover)
      (z : Fin 3 → Subgroup.center cover.Carrier)
      (hz : ∀ g i, graph C.phi C.E g (z i) = (z (g i) : cover.Carrier))
      (hvalues : ∀ i, (chi.centralCharacter (z i) : ℂ) = if i = 0 then 1 else -1)
      (hmoved : ∃ u, chi.character (graph C.phi C.E (Equiv.swap 1 2) u) ≠ chi.character u)
      (hrat : chi.field = ⊥) : RawCase simple cover chi
  | fixed (C : Complement simple cover)
      (z : Fin 3 → Subgroup.center cover.Carrier)
      (hz : ∀ g i, graph C.phi C.E g (z i) = (z (g i) : cover.Carrier))
      (hvalues : ∀ i, (chi.centralCharacter (z i) : ℂ) = if i = 0 then 1 else -1)
      {K W : Type} [Group K] [Group W]
      (pi : cover.Carrier →* K) (j : K →* W) (r : fixedActors →* W)
      (hcov : ∀ q u, j (pi (actor C.phi C.E q u)) = r q * j (pi u) * (r q)⁻¹)
      (hpi : Function.Surjective pi)
      (hcover : ∀ w : W, ∃ k q, j k * r q = w)
      (rho : OrdinaryIrreducibleCharacter K)
      (hchi : ∀ u, chi.character u = rho.character (pi u))
      (hpublished : ∃ XW : OrdinaryIrreducibleCharacter W,
        XW.field = ⊥ ∧ ∀ k, XW.character (j k) = rho.character k) :
      RawCase simple cover chi

/-- Eliminate primitive cases into the prescribed full outer preimage. -/
theorem prescribed_cover_clause
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (hcenter : Nat.card (Subgroup.center cover.Carrier) = 4)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (chi : OrdinaryIrreducibleCharacter cover.Carrier) (D : RawCase simple cover chi)
    (B : Subgroup (MulAut cover.Carrier ⧸ innerAutomorphisms cover.Carrier))
    (hnil : Group.IsNilpotent B)
    (hB : B ≤ chi.automorphismStabilizer.map (outerAutomorphismMap cover.Carrier)) :
    Nonempty (CyclotomicMatchedPairRealization cover.Carrier chi
      (B.comap (outerAutomorphismMap cover.Carrier))) := by
  cases D with
  | trivial C rho htrace hrat hloc =>
      exact D4TwoTrivialCentralCoverR54.prescribed_cover_clause simple cover chi rho
        C.phi C.E htrace C.action C.inner hrat hloc hBrauer B hnil hB
  | moved C z hz hvalues hmoved hrat =>
      exact D4TwoMovedCentralCoverR54.prescribed_cover_clause simple cover chi
        C.phi C.E z hz hvalues C.inner hmoved hcenter hrat (hBrauer _) B hnil hB
  | fixed C z hz hvalues pi j r hcov hpi hcover rho hchi hpublished =>
      letI : Finite (cover.Carrier ⋊[actor C.phi C.E] fixedActors) :=
        Finite.of_equiv (cover.Carrier × fixedActors) SemidirectProduct.equivProd.symm
      exact D4TwoFixedCentralCoverR54.prescribed_cover_clause simple cover chi
        C.phi C.E z hz hvalues C.inner hcenter pi j r hcov hpi hcover rho hchi
        hpublished (hBrauer _) B hnil hB

/-- Conditional executable source assembly. Populating every raw character
case is an internal family obligation, not a newly cited background theorem. -/
theorem source_condition
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (hcenter : Nat.card (Subgroup.center cover.Carrier) = 4)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (hcases : ∀ chi, Nonempty (RawCase simple cover chi)) :
    CyclotomicSourceConditionOnCover cover.cover := by
  intro chi B hnil hB
  obtain ⟨D⟩ := hcases chi
  exact prescribed_cover_clause simple cover hcenter hBrauer chi D B hnil hB

/-- The source witness retains this exact cover of this exact simple group. -/
theorem has_source
    (simple : NonabelianFiniteSimpleGroup.{0}) (cover : FiniteUniversalCover simple)
    (hcenter : Nat.card (Subgroup.center cover.Carrier) = 4)
    (hBrauer : ∀ (G : Type) [Group G] [Finite G], BrauerRealisationInput G)
    (hcases : ∀ chi, Nonempty (RawCase simple cover chi)) : HasCyclotomicSource simple :=
  ⟨cover, source_condition simple cover hcenter hBrauer hcases⟩

end Feit.D4TwoOriginalCasesR54
