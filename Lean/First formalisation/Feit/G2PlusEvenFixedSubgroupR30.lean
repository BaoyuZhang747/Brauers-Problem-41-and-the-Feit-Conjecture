import Feit.EndomorphismFixedPeriodR11
import Feit.CyclicAutomorphismRepresentationR14
import Feit.CyclicJoiningFixedFieldR29
import Mathlib.GroupTheory.Sylow

/-! The literal fixed-Ree inclusion and centralizer factorization in the even
case of G2[1]. The equality of order parts is an intermediate deduction supplied
by the separate arithmetic consumer, not a cited shared-Sylow assumption. -/

noncomputable section
namespace Feit.G2PlusEvenFixedSubgroupR30
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient CharacterExtensions

variable {X : Type*} [Group X] (sigma : X →* X)

theorem fixed_le_of_dvd {b r : ℕ} (hbr : b ∣ r) : fixed sigma b ≤ fixed sigma r := by
  obtain ⟨k, rfl⟩ := hbr
  intro x hx
  change sigma^[b * k] x = x
  rw [Function.iterate_mul]
  exact Function.iterate_fixed hx k

theorem even_divisibility {f a b : ℕ} (hf : f = 2 ^ a * b) : b ∣ 2 * f := by
  refine ⟨2 * 2 ^ a, ?_⟩
  rw [hf]
  ring

variable (f b : ℕ) (hr : 0 < 2 * f) (hbr : b ∣ 2 * f)

def fixedInclusion : fixed sigma b →* fixed sigma (2 * f) :=
  Subgroup.inclusion (fixed_le_of_dvd sigma hbr)

theorem fixedInclusion_injective : Function.Injective (fixedInclusion sigma f b hbr) :=
  Subgroup.inclusion_injective (fixed_le_of_dvd sigma hbr)

theorem automorphism_pow_val (k : ℕ) (x : fixed sigma (2 * f)) :
    ((automorphism sigma (2 * f) hr ^ k) x : X) = sigma^[k] (x : X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, automorphism_val, ih,
      Function.iterate_succ_apply']

theorem fixedInclusion_fixed (x : fixed sigma b) :
    (automorphism sigma (2 * f) hr ^ b) (fixedInclusion sigma f b hbr x) =
      fixedInclusion sigma f b hbr x := by
  apply Subtype.ext
  exact (automorphism_pow_val sigma f hr b _).trans x.property

variable [Finite (fixed sigma (2 * f))] (ell : ℕ) [Fact ell.Prime]

/-- The actual image of a Sylow subgroup of the fixed Ree group is Sylow in S. -/
def sharedSylow (P : Sylow ell (fixed sigma b))
    (hpart : (Nat.card (fixed sigma b)).factorization ell =
      (Nat.card (fixed sigma (2 * f))).factorization ell) :
    Sylow ell (fixed sigma (2 * f)) := by
  letI : Finite (fixed sigma b) :=
    Finite.of_injective _ (fixedInclusion_injective sigma f b hbr)
  let e := (P : Subgroup (fixed sigma b)).equivMapOfInjective
    (fixedInclusion sigma f b hbr) (fixedInclusion_injective sigma f b hbr)
  apply Sylow.ofCard ((P : Subgroup (fixed sigma b)).map (fixedInclusion sigma f b hbr))
  rw [← Nat.card_congr e.toEquiv, P.card_eq_multiplicity, hpart]

@[simp] theorem sharedSylow_coe (P : Sylow ell (fixed sigma b))
    (hpart : (Nat.card (fixed sigma b)).factorization ell =
      (Nat.card (fixed sigma (2 * f))).factorization ell) :
    (sharedSylow sigma f b hbr ell P hpart : Subgroup (fixed sigma (2 * f))) =
      (P : Subgroup (fixed sigma b)).map (fixedInclusion sigma f b hbr) := rfl

theorem sharedSylow_fixed (P : Sylow ell (fixed sigma b))
    (hpart : (Nat.card (fixed sigma b)).factorization ell =
      (Nat.card (fixed sigma (2 * f))).factorization ell)
    (x : fixed sigma (2 * f)) (hx : x ∈ sharedSylow sigma f b hbr ell P hpart) :
    (automorphism sigma (2 * f) hr ^ b) x = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact fixedInclusion_fixed sigma f b hr hbr y

section Preimage
variable {S : Type*} [Group S] [Finite S] (phi : MulAut S) (b : ℕ)

abbrev outerSubgroup : Subgroup (Ambient phi ⧸ normal phi) :=
  Subgroup.zpowers (generator phi ^ b)

abbrev preimage : Subgroup (Ambient phi) := quotientPreimage (normal phi) (outerSubgroup phi b)

abbrev normalInPreimage : Subgroup (preimage phi b) := (normal phi).subgroupOf (preimage phi b)

def normalEquivPreimage : S ≃* normalInPreimage phi b :=
  (normalEquiv phi).trans
    (Subgroup.subgroupOfEquivOfLe (le_quotientPreimage (normal phi) (outerSubgroup phi b))).symm

def normalInclusion : S →* preimage phi b :=
  (normalInPreimage phi b).subtype.comp (normalEquivPreimage phi b).toMonoidHom

@[simp] theorem normalInclusion_val (s : S) :
    (normalInclusion phi b s : Ambient phi) = SemidirectProduct.inl s := rfl

def outerLift : preimage phi b :=
  ⟨SemidirectProduct.inr (generatorAut phi ^ b), by
    change QuotientGroup.mk' (normal phi) (SemidirectProduct.inr (generatorAut phi ^ b)) ∈
      Subgroup.zpowers (generator phi ^ b)
    have h : QuotientGroup.mk' (normal phi)
        (SemidirectProduct.inr (generatorAut phi ^ b)) = generator phi ^ b := by
      simp only [map_pow, generator]
    rw [h]
    exact Subgroup.mem_zpowers _⟩

theorem outerLift_centralizes (D : Subgroup S)
    (hfixed : ∀ s ∈ D, (phi ^ b) s = s) :
    outerLift phi b ∈ Subgroup.centralizer (D.map (normalInclusion phi b) : Set (preimage phi b)) := by
  rintro _ ⟨s, hs, rfl⟩
  apply Subtype.ext
  change SemidirectProduct.inl s * SemidirectProduct.inr (generatorAut phi ^ b) =
    SemidirectProduct.inr (generatorAut phi ^ b) * SemidirectProduct.inl s
  apply SemidirectProduct.ext
  · have hh : ((Subgroup.zpowers phi).subtype (generatorAut phi ^ b)) s = s := hfixed s hs
    simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inl, SemidirectProduct.right_inr,
      map_one, MulAut.one_apply, one_mul, mul_one] using hh.symm
  · simp

theorem preimage_factorization (D : Subgroup S)
    (hfixed : ∀ s ∈ D, (phi ^ b) s = s) (x : preimage phi b) :
    ∃ n : S, ∃ c : preimage phi b,
      c ∈ Subgroup.centralizer (D.map (normalInclusion phi b) : Set (preimage phi b)) ∧
      x = normalInclusion phi b n * c := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
  have hright : (generatorAut phi ^ b) ^ k = x.val.right := by
    have h := congrArg (quotientEquiv phi) hk
    simpa only [map_zpow, map_pow, quotientEquiv_generator, quotientEquiv_mk] using h
  refine ⟨x.val.left, outerLift phi b ^ k,
    (Subgroup.centralizer _).zpow_mem (outerLift_centralizes phi b D hfixed) k, ?_⟩
  apply Subtype.ext
  change x.val = SemidirectProduct.inl x.val.left *
    (SemidirectProduct.inr (generatorAut phi ^ b)) ^ k
  rw [← map_zpow, hright]
  exact (SemidirectProduct.inl_left_mul_inr_right x.val).symm

variable (ell : ℕ) [Fact ell.Prime]

def normalSylow (D : Sylow ell S) : Sylow ell (normalInPreimage phi b) :=
  D.mapSurjective (f := (normalEquivPreimage phi b).toMonoidHom) (normalEquivPreimage phi b).surjective

theorem normalSylow_image (D : Sylow ell S) :
    (normalSylow phi b ell D : Subgroup (normalInPreimage phi b)).map
      (normalInPreimage phi b).subtype = (D : Subgroup S).map (normalInclusion phi b) := by
  change ((D : Subgroup S).map (normalEquivPreimage phi b).toMonoidHom).map
    (normalInPreimage phi b).subtype = _
  rw [Subgroup.map_map]
  rfl

theorem normalSylow_factorization (D : Sylow ell S)
    (hfixed : ∀ s ∈ D, (phi ^ b) s = s) (x : preimage phi b) :
    ∃ n : normalInPreimage phi b, ∃ c : preimage phi b,
      c ∈ Subgroup.centralizer
        ((normalSylow phi b ell D : Subgroup (normalInPreimage phi b)).map
          (normalInPreimage phi b).subtype : Set (preimage phi b)) ∧ x = (n : preimage phi b) * c := by
  obtain ⟨n, c, hc, hx⟩ := preimage_factorization phi b D hfixed x
  refine ⟨normalEquivPreimage phi b n, c, ?_, hx⟩
  rwa [normalSylow_image]
end Preimage

include hbr in
theorem exists_shared_normal_sylow_cover
    (hpart : (Nat.card (fixed sigma b)).factorization ell =
      (Nat.card (fixed sigma (2 * f))).factorization ell) :
    ∃ D : Sylow ell (normalInPreimage (automorphism sigma (2 * f) hr) b),
      ∀ x : preimage (automorphism sigma (2 * f) hr) b,
      ∃ n : normalInPreimage (automorphism sigma (2 * f) hr) b,
      ∃ c : preimage (automorphism sigma (2 * f) hr) b,
        c ∈ Subgroup.centralizer
          ((D : Subgroup (normalInPreimage (automorphism sigma (2 * f) hr) b)).map
            (normalInPreimage (automorphism sigma (2 * f) hr) b).subtype :
            Set (preimage (automorphism sigma (2 * f) hr) b)) ∧
        x = (n : preimage (automorphism sigma (2 * f) hr) b) * c := by
  let P : Sylow ell (fixed sigma b) := Sylow.nonempty.some
  let D := sharedSylow sigma f b hbr ell P hpart
  refine ⟨normalSylow (automorphism sigma (2 * f) hr) b ell D, ?_⟩
  exact normalSylow_factorization (automorphism sigma (2 * f) hr) b ell D
    (sharedSylow_fixed sigma f b hr hbr ell P hpart)

end Feit.G2PlusEvenFixedSubgroupR30
