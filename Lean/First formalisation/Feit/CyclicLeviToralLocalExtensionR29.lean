import Feit.CyclicLeviToralSameRootR29
import Feit.SameRootCyclotomicLineR29
import Feit.LocalCyclotomicRestrictionR29

/-! The toral lower extension and its actual local coefficient lines.
One extension precedes every local coefficient automorphism. -/
noncomputable section
namespace Feit.CyclicLeviToralLocalExtensionR29

open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier generator lowerNormal)
open LocalCyclotomicRestrictionR29 (localRestriction)

variable {Kv Ω S : Type*} [Field Kv] [Field Ω]
  [Algebra ℚ Kv] [Algebra ℚ Ω] [Algebra Kv Ω] [IsScalarTower ℚ Kv Ω]
  [Group S] [Fintype S]
  (j : cyclotomicClosure →ₐ[ℚ] Ω)
  (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)

local notation "HL" => carrier phi L 1
local notation "NL" => Subgroup.subgroupOf (lower phi L) (carrier phi L 1)

set_option Elab.async false

include hL in
/-- The prescribed toral root yields one extension and all local quotient lines. -/
theorem exists_extension (f : ℕ) (horder : orderOf phi = f)
    (t : cyclotomicClosureˣ) (ht : (t : cyclotomicClosure) ^ f = 1) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    ∀ (theta : Irr NL), (∀ n : NL, theta n = 1) →
    ∀ hHL : BrauerRealisationInput HL,
    ∃ X : CharacterExtensions NL theta, ∀ sigma : Ω ≃ₐ[Kv] Ω,
      ∃ ell : HL ⧸ NL →* cyclotomicClosureˣ,
        (ell (QuotientGroup.mk' NL (generator phi L 1)) : cyclotomicClosure) =
          localRestriction j sigma (t : cyclotomicClosure) / (t : cyclotomicClosure) ∧
        Irr.galoisConjugate hHL (localRestriction j sigma) X.val =
          X.val.twist ((CuspidalSignedVirtualBridgeR29.complexLine ell).comp
            (QuotientGroup.mk' NL)) := by
  classical
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  intro theta htheta hHL
  obtain ⟨X, _, hX⟩ := CyclicLeviToralSameRootR29.exists_extension
    phi L hL f horder t ht theta htheta hHL
  have hg (x : HL ⧸ NL) : x ∈ Subgroup.zpowers
      (QuotientGroup.mk' NL (generator phi L 1)) := by
    rw [CyclicLiftLeviProjectionR25.quotient_generator phi L hL]
    exact Subgroup.mem_top x
  have ho : orderOf (QuotientGroup.mk' NL (generator phi L 1)) = f :=
    CyclicLiftQuotientR14.generator_order phi L 1 hL (Subgroup.one_mem _)
      f horder (map_one phi) (by simpa only [one_pow] using L.one_mem)
  refine ⟨X, ?_⟩
  intro sigma
  let tau := localRestriction (Kv := Kv) j sigma
  have hfix : tau ((t : cyclotomicClosure) ^ f) = (t : cyclotomicClosure) ^ f := by
    rw [ht, map_one]
  let ell : HL ⧸ NL →* cyclotomicClosureˣ :=
    SameRootCyclotomicLineR29.quotientLine hg f ho t tau hfix
  have hell : (ell (QuotientGroup.mk' NL (generator phi L 1)) : cyclotomicClosure) =
      tau (t : cyclotomicClosure) / (t : cyclotomicClosure) := by
    change (SameRootCyclotomicLineR29.quotientLine hg f ho t tau hfix _ :
      cyclotomicClosure) = _
    rw [SameRootCyclotomicLineR29.quotientLine_generator, CyclotomicKummerCocycle.ratio_val]
  exact ⟨ell, hell, hX tau ell hell⟩

#check exists_extension

end Feit.CyclicLeviToralLocalExtensionR29
