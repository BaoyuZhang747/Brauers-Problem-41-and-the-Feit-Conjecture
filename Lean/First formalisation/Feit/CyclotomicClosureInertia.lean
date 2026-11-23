import Feit.CyclotomicRelativeInertia
import Feit.CyclicNormGaloisRestriction

/-!
# The dyadic decomposition image in the cyclotomic closure

The subgroup is the literal full preimage of a finite relative decomposition
group.  Restriction is surjective, and the finite exponent action agrees with
the actual closure action on the chosen primitive root.  This transfers the
proved inertia image to the coefficient group used in local-global extension.
-/

noncomputable section
namespace Feit.CyclotomicClosureInertia

open NumberField IsCyclotomicExtension
open scoped Pointwise

variable (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
  (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure)

/-- Restriction to the actual relative Galois group, including the canonical
identification of the fixing subgroup with relative automorphisms. -/
def relativeRestriction : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup →*
    Gal(E/IntermediateField.restrict hKE) :=
  (IntermediateField.fixingSubgroupEquiv (IntermediateField.restrict hKE)).toMonoidHom.comp
    (CyclicNormGaloisRestriction.restriction K E hKE hE)

theorem relativeRestriction_surjective :
    Function.Surjective (relativeRestriction K E hKE hE) :=
  (IntermediateField.fixingSubgroupEquiv (IntermediateField.restrict hKE)).surjective.comp
    (CyclicNormGaloisRestriction.restriction_surjective K E hKE hE)

def preimage (D : Subgroup Gal(E/IntermediateField.restrict hKE)) :
    Subgroup (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup :=
  D.comap (relativeRestriction K E hKE hE)

variable (n : ℕ) [NeZero n] [NumberField E] [IsCyclotomicExtension {n} ℚ E]

/-- Literal compatibility for any primitive divisor-order root in the finite
ambient.  In particular no independent coefficient action is supplied. -/
theorem action_eq_relativeExponent {d : ℕ} [NeZero d] (hd : d ∣ n)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ d) (hζE : (ζ : ℂ) ∈ E)
    (σ : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup) :
    CyclotomicPrimaryAction.action (IntermediateField.restrict (hKE.trans hE)) hζ σ =
      CyclotomicInertia.relativeExponent n E (IntermediateField.restrict hKE) d hd
        (relativeRestriction K E hKE hE σ) := by
  let z : E := ⟨ζ, hζE⟩
  have hz : z ^ d = 1 := by
    apply Subtype.ext
    change (ζ : ℂ) ^ d = 1
    exact congrArg (fun x : cyclotomicClosure => (x : ℂ)) hζ.pow_eq_one
  have hzn : z ^ n = 1 := by
    obtain ⟨k, rfl⟩ := hd
    rw [pow_mul, hz, one_pow]
  let τ := CyclicNormGaloisRestriction.restriction K E hKE hE σ
  have hp : ζ ^ (CyclotomicPrimaryAction.action
        (IntermediateField.restrict (hKE.trans hE)) hζ σ : ZMod d).val =
      ζ ^ (IsCyclotomicExtension.Rat.galEquivZMod n E τ.val : ZMod n).val := by
    calc
      _ = σ.val ζ := (CyclotomicPrimaryAction.action_spec _ hζ σ).symm
      _ = IntermediateField.inclusion hE (τ.val z) :=
        (CyclicNormGaloisRestriction.restriction_commutes K E hKE hE σ z).symm
      _ = IntermediateField.inclusion hE
          (z ^ (IsCyclotomicExtension.Rat.galEquivZMod n E τ.val : ZMod n).val) :=
        congrArg (IntermediateField.inclusion hE)
          (IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq n E τ.val hzn)
      _ = _ := map_pow _ _ _
  apply Units.ext
  change (CyclotomicPrimaryAction.action _ hζ σ : ZMod d) =
    (ZMod.unitsMap hd (IsCyclotomicExtension.Rat.galEquivZMod n E τ.val) : ZMod d)
  rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
  conv_lhs => rw [← ZMod.natCast_zmod_val (CyclotomicPrimaryAction.action _ hζ σ : ZMod d)]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  have hmod := (hζ.isOfFinOrder (NeZero.ne d)).pow_eq_pow_iff_modEq.mp hp
  simpa only [← hζ.eq_orderOf] using hmod

/-- Surjectivity of a finite subgroup's exponent action transfers to its
actual full preimage in the closure coefficient group. -/
theorem preimage_action_surjective {d : ℕ} [NeZero d] (hd : d ∣ n)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ d) (hζE : (ζ : ℂ) ∈ E)
    (D : Subgroup Gal(E/IntermediateField.restrict hKE))
    (hD : Function.Surjective
      ((CyclotomicInertia.relativeExponent n E (IntermediateField.restrict hKE) d hd).comp
        D.subtype)) :
    Function.Surjective ((CyclotomicPrimaryAction.action
      (IntermediateField.restrict (hKE.trans hE)) hζ).comp
        (preimage K E hKE hE D).subtype) := by
  intro u
  obtain ⟨δ, hδ⟩ := hD u
  obtain ⟨σ, hσ⟩ := relativeRestriction_surjective K E hKE hE δ.val
  have hmem : σ ∈ preimage K E hKE hE D := by
    change relativeRestriction K E hKE hE σ ∈ D
    rw [hσ]
    exact δ.property
  refine ⟨⟨σ, hmem⟩, ?_⟩
  change CyclotomicPrimaryAction.action _ hζ σ = u
  rw [action_eq_relativeExponent K E hKE hE n hd hζ hζE, hσ]
  exact hδ

/-- The actual decomposition preimage has full action on dyadic roots when
the base lies in the specified odd cyclotomic subfield. -/
theorem decomposition_preimage_action_surjective
    (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver (Ideal.span {(2 : ℤ)})]
    {r : ℕ} [NeZero r] (hrn : r ∣ n) (hr : Odd r)
    (hKodd : IntermediateField.restrict hKE ≤
      IntermediateField.adjoin ℚ {x : E | x ^ r = 1})
    {c q b : ℕ} (hn : n = 2 ^ (c + 1) * q) (hq : Odd q) (hb : 2 ^ b ∣ n)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ (2 ^ b)) (hζE : (ζ : ℂ) ∈ E) :
    Function.Surjective ((CyclotomicPrimaryAction.action
      (IntermediateField.restrict (hKE.trans hE)) hζ).comp
        (preimage K E hKE hE (MulAction.stabilizer Gal(E/IntermediateField.restrict hKE) P)).subtype) := by
  have : NeZero (2 ^ b) := ⟨pow_ne_zero _ (by decide)⟩
  apply preimage_action_surjective K E hKE hE n hb hζ hζE
  exact CyclotomicInertia.relative_decomposition_reduction_surjective_of_le_odd
    n E P (IntermediateField.restrict hKE) hrn hr hKodd hn hq hb

/-- Reduction of the full cyclic coefficient action has the same image on
the actual decomposition preimage as on all closure automorphisms fixing K. -/
theorem decomposition_preimage_primary_image
    (P : Ideal (𝓞 E)) [P.IsMaximal] [P.LiesOver (Ideal.span {(2 : ℤ)})]
    {r : ℕ} [NeZero r] (hrn : r ∣ n) (hr : Odd r)
    (hKodd : IntermediateField.restrict hKE ≤
      IntermediateField.adjoin ℚ {x : E | x ^ r = 1})
    {c q b m : ℕ} [NeZero m]
    (hn : n = 2 ^ (c + 1) * q) (hq : Odd q) (hmn : m ∣ n) (hbm : 2 ^ b ∣ m)
    {ζ : cyclotomicClosure} (hζ : IsPrimitiveRoot ζ m) (hζE : (ζ : ℂ) ∈ E) :
    ∀ σ : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup,
      ∃ δ : preimage K E hKE hE
          (MulAction.stabilizer Gal(E/IntermediateField.restrict hKE) P),
        ZMod.unitsMap hbm (CyclotomicPrimaryAction.action
          (IntermediateField.restrict (hKE.trans hE)) hζ δ.val) =
        ZMod.unitsMap hbm (CyclotomicPrimaryAction.action
          (IntermediateField.restrict (hKE.trans hE)) hζ σ) := by
  have : NeZero (2 ^ b) := ⟨pow_ne_zero _ (by decide)⟩
  let η := ζ ^ (m / (2 ^ b))
  have hη : IsPrimitiveRoot η (2 ^ b) :=
    IsPrimitiveRoot.pow (NeZero.pos m) hζ (Nat.div_mul_cancel hbm).symm
  have hηE : (η : ℂ) ∈ E := by
    change (ζ : ℂ) ^ (m / (2 ^ b)) ∈ E
    exact E.pow_mem hζE (m / (2 ^ b))
  have hs := decomposition_preimage_action_surjective K E hKE hE n P
    hrn hr hKodd hn hq (hbm.trans hmn) hη hηE
  have hcompat := CyclotomicPrimaryAction.action_power_compatibility
    (IntermediateField.restrict (hKE.trans hE)) hbm hζ hη (m / (2 ^ b)) rfl
  intro σ
  obtain ⟨δ, hδ⟩ := hs (ZMod.unitsMap hbm (CyclotomicPrimaryAction.action _ hζ σ))
  refine ⟨δ, ?_⟩
  exact (congrArg (fun f => f δ.val) hcompat).trans hδ

set_option backward.isDefEq.respectTransparency false in
/-- The original complex-field containment supplies the restricted base
containment used above; it is not an extra hypothesis about the chosen copy. -/
theorem restrict_base_le_roots {r : ℕ} [NeZero r] (hrn : r ∣ n)
    (hKr : K ≤ cyclotomicField r) :
    IntermediateField.restrict hKE ≤ IntermediateField.adjoin ℚ {x : E | x ^ r = 1} := by
  let z : E := IsCyclotomicExtension.zeta n ℚ E ^ (n / r)
  have hz : IsPrimitiveRoot z r := CyclotomicInertia.divisor_root n E hrn
  let F : IntermediateField ℚ E := IntermediateField.adjoin ℚ {x : E | x ^ r = 1}
  have hfield : cyclotomicField r ≤ F.map E.val := by
    rw [cyclotomicField_eq_adjoin_primitiveRoot (NeZero.pos r)
      (hz.map_of_injective (f := E.val) Subtype.val_injective)]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x (rfl : x = (z : ℂ))
    exact (IntermediateField.mem_map F).mpr
      ⟨z, IntermediateField.subset_adjoin ℚ _ hz.pow_eq_one, rfl⟩
  intro x hx
  have hxK : (x : ℂ) ∈ K := (IntermediateField.mem_restrict hKE x).mp hx
  obtain ⟨y, hy, heq⟩ := (IntermediateField.mem_map F).mp (hfield (hKr hxK))
  have hyx : y = x := Subtype.val_injective heq
  simpa only [F, hyx] using hy

end Feit.CyclotomicClosureInertia
