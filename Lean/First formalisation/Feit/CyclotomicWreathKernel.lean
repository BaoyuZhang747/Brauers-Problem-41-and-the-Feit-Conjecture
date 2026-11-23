import Feit.CyclotomicWreathMatchedPair
import Feit.ComponentNormalizationDescent

/-!
# The normalized covering kernel inside the actual matched wreath group

The central covering kernel is identified with the common product scalar
kernel using the prescribed tensor trace and faithful central character.
Normality and both coefficient-representation kernel containments follow.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Feit.CyclotomicWreathKernel
open PermutationWreathProduct CyclotomicWreathMatchedPair

variable {Ω T : Type*} [Group Ω] [Finite Ω] [Group T]
  {N H : Subgroup Ω} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H θ A) (n : ℕ)

/-- The center of the normal subgroup lies in its ambient centralizer. -/
def centerInclusion : Subgroup.center N →* Subgroup.centralizer (N : Set Ω) where
  toFun z := ⟨((z : N) : Ω), by
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨x, hx⟩)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The common coefficient scalar restricts to the prescribed central character. -/
theorem scalar_on_center (z : Subgroup.center N) :
    ((P.scalarCharacter (centerInclusion z) : cyclotomicClosure) : ℂ) =
      (θ.centralCharacter z : ℂ) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr θ.degree_pos.ne' : (θ.degree : ℂ) ≠ 0)
  have ht := congrArg (fun x : cyclotomicClosure => (x : ℂ))
    (P.upper_scalar_trace (centerInclusion z))
  have ha := P.upper_affords (z : N)
  rw [θ.character_center] at ha
  calc
    (θ.degree : ℂ) * ((P.scalarCharacter (centerInclusion z) : cyclotomicClosure) : ℂ) =
        (P.upper.character (((z : N) : Ω)) : ℂ) := by
          simpa [P.upperDimension_eq, centerInclusion] using ht.symm
    _ = (θ.degree : ℂ) * (θ.centralCharacter z : ℂ) := ha

variable (π : (Fin n → N) →* T)

/-- The exact covering kernel embedded through the normal subgroup coordinates. -/
def embeddedKernel : Subgroup (wreathGroup (Ω := Ω) n) :=
  π.ker.map (wreathCoordinateHom (permutationAction n) N.subtype)

variable (hπ : Function.Surjective π) (hcentral : π.ker ≤ Subgroup.center (Fin n → N))
  (ψ : OrdinaryIrreducibleCharacter T) (hfaithful : Function.Injective ψ.centralCharacter)
  (htrace : ∀ x, ψ.character (π x) = ∏ i, θ.character (x i))

include hπ hcentral hfaithful htrace in
/-- The covering kernel is exactly the embedded common central scalar kernel. -/
theorem embeddedKernel_eq_scalarKernel :
    embeddedKernel n π = wreathScalarKernel (permutationAction n)
      (N.subtype.comp (Subgroup.center N).subtype) θ.centralCharacter := by
  have hχ : (ψ.pullback π hπ).character =
      (finExternalTensor n (fun _ => N) (fun _ => θ)).character := by
    funext x
    exact (htrace x).trans (finExternalTensor_character n (fun _ => N) (fun _ => θ) x).symm
  have hk := productCentralCharacter_ker_eq_cover_kernel n (fun _ => N)
    π hπ hcentral ψ hfaithful (fun _ => θ) hχ
  unfold embeddedKernel
  rw [← hk, ← coordinate_central_scalar_kernel_eq, Subgroup.map_map]
  rfl

include P in
theorem normal_character_invariant (g : Ω) (x : N) :
    θ.character (conjugationAction N g x) = θ.character x := by
  have he : conjugationAction N g x = (P.action g : MulAut N) x := by
    apply Subtype.ext
    exact (P.action_conjugation g x).symm
  rw [he]
  exact P.theta_invariant (P.action g) x

include P hπ hcentral hfaithful htrace in
theorem embeddedKernel_normal : (embeddedKernel n π).Normal := by
  rw [embeddedKernel_eq_scalarKernel n π hπ hcentral ψ hfaithful htrace]
  exact wreath_centralCharacter_kernel_normal (permutationAction n) N θ
    (normal_character_invariant P)

theorem embeddedKernel_le_base : embeddedKernel n π ≤ normalSubgroup (N := N) n := by
  rintro x ⟨g, hg, rfl⟩
  apply (baseEmbedding_mem_baseSubgroup N _).mpr
  intro i
  exact (g i).property

include P hπ hcentral hfaithful htrace in
theorem embeddedKernel_le_centralizer :
    embeddedKernel n π ≤ centralizer (N := N) n := by
  rw [embeddedKernel_eq_scalarKernel n π hπ hcentral ψ hfaithful htrace]
  exact wreath_central_scalar_kernel_le_centralizer (permutationAction n) N
    P.geometry.normal_ne_bot θ.centralCharacter

include P hπ hcentral hfaithful htrace in
theorem embeddedKernel_le_lower : embeddedKernel n π ≤ lowerSubgroup (H := H) n := by
  intro x hx i
  exact P.geometry.centralizer_le (centralizer_base_coordinates
    (embeddedKernel_le_centralizer P n π hπ hcentral ψ hfaithful htrace hx) i)

include P hπ hcentral hfaithful htrace in
theorem embeddedKernel_scalar_one (x : wreathGroup (Ω := Ω) n)
    (hx : x ∈ embeddedKernel n π) :
    scalarCharacter P n ⟨x, embeddedKernel_le_centralizer P n π hπ hcentral ψ hfaithful htrace hx⟩ = 1 := by
  rw [embeddedKernel_eq_scalarKernel n π hπ hcentral ψ hfaithful htrace] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  apply Units.ext
  apply cyclotomicClosure.subtype.injective
  change cyclotomicClosure.subtype
    ((∏ i, P.scalarCharacter (centerInclusion (d i)) : cyclotomicClosureˣ) : cyclotomicClosure) = 1
  simp only [Units.coe_prod, map_prod]
  change (∏ i, ((P.scalarCharacter (centerInclusion (d i)) : cyclotomicClosure) : ℂ)) = 1
  simp_rw [scalar_on_center P]
  have hs := congrArg (fun z : ℂˣ => (z : ℂ)) hd
  simpa [coordinateScalarHom] using hs

include P hπ hcentral hfaithful htrace in
theorem embeddedKernel_le_upper_kernel : embeddedKernel n π ≤ (upper P n).ker := by
  intro x hx
  change upper P n x = 1
  apply LinearMap.ext
  intro v
  have hc := embeddedKernel_le_centralizer P n π hπ hcentral ψ hfaithful htrace hx
  have hs := upper_scalar P n ⟨x, hc⟩ v
  rw [embeddedKernel_scalar_one P n π hπ hcentral ψ hfaithful htrace x hx] at hs
  simpa only [Units.val_one, one_smul, Module.End.one_apply] using hs

include P hπ hcentral hfaithful htrace in
theorem embeddedKernel_le_lower_kernel :
    (embeddedKernel n π).subgroupOf (lowerSubgroup (H := H) n) ≤ (lower P n).ker := by
  intro x hx
  change lower P n x = 1
  apply LinearMap.ext
  intro v
  have hc := embeddedKernel_le_centralizer P n π hπ hcentral ψ hfaithful htrace hx
  have hs := lower_scalar P n ⟨x.val, hc⟩ v
  rw [embeddedKernel_scalar_one P n π hπ hcentral ψ hfaithful htrace x.val hx] at hs
  simpa only [Units.val_one, one_smul, Module.End.one_apply] using hs

end Feit.CyclotomicWreathKernel
