import Feit.ComplementQuotientLines
import Mathlib.RepresentationTheory.Basic

/-! The actual Levi projection and inflation from a radical decomposition.
No projection, inflated action, or covariance equation is supplied as data. -/

noncomputable section

namespace Feit.ParabolicLeviProjectionR13

variable {G : Type*} [Group G]
variable (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
variable (hdis : L ⊓ U = ⊥)
variable (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)

include hLP hUP hdis hfactor in
theorem complement : (L.subgroupOf P).IsComplement' (U.subgroupOf P) := by
  refine ⟨Subgroup.mul_injective_of_disjoint ?_, ?_⟩
  · apply disjoint_iff_inf_le.mpr
    intro p hp
    change p = 1
    apply Subtype.ext
    have h : (p : G) ∈ L ⊓ U := hp
    rw [hdis] at h
    exact h
  · intro p
    obtain ⟨l, u, hlu⟩ := hfactor p
    refine ⟨(⟨⟨l, hLP l.property⟩, l.property⟩,
      ⟨⟨u, hUP u.property⟩, u.property⟩), ?_⟩
    exact Subtype.ext hlu.symm

variable [(U.subgroupOf P).Normal]

def projection : P →* L :=
  (Subgroup.subgroupOfEquivOfLe hLP).toMonoidHom.comp
    ((complement P L U hLP hUP hdis hfactor).QuotientMulEquiv.toMonoidHom.comp
      (QuotientGroup.mk' (U.subgroupOf P)))

theorem projection_levi (l : L) :
    projection P L U hLP hUP hdis hfactor (Subgroup.inclusion hLP l) = l := by
  let e := Subgroup.subgroupOfEquivOfLe hLP
  let c := complement P L U hLP hUP hdis hfactor
  change e (c.QuotientMulEquiv
    (QuotientGroup.mk' (U.subgroupOf P) (Subgroup.inclusion hLP l))) = l
  have hq : c.QuotientMulEquiv.symm (e.symm l) =
      QuotientGroup.mk' (U.subgroupOf P) (Subgroup.inclusion hLP l) := rfl
  rw [← hq, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem projection_radical (u : U) :
    projection P L U hLP hUP hdis hfactor (Subgroup.inclusion hUP u) = 1 := by
  change (Subgroup.subgroupOfEquivOfLe hLP)
    ((complement P L U hLP hUP hdis hfactor).QuotientMulEquiv
      (QuotientGroup.mk' (U.subgroupOf P) (Subgroup.inclusion hUP u))) = 1
  have hu : QuotientGroup.mk' (U.subgroupOf P) (Subgroup.inclusion hUP u) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr u.property
  rw [hu, map_one, map_one]

theorem projection_of_factor (p : P) (l : L) (u : U)
    (h : (p : G) = l * u) :
    projection P L U hLP hUP hdis hfactor p = l := by
  have hp : p = Subgroup.inclusion hLP l * Subgroup.inclusion hUP u := Subtype.ext h
  rw [hp, map_mul, projection_levi, projection_radical, mul_one]

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

def inflate (ρ : Representation k L V) : Representation k P V :=
  ρ.comp (projection P L U hLP hUP hdis hfactor)

theorem inflate_levi (ρ : Representation k L V) (l : L) :
    inflate P L U hLP hUP hdis hfactor ρ (Subgroup.inclusion hLP l) = ρ l := by
  change ρ (projection P L U hLP hUP hdis hfactor (Subgroup.inclusion hLP l)) = _
  rw [projection_levi]

theorem inflate_radical (ρ : Representation k L V) (u : U) :
    inflate P L U hLP hUP hdis hfactor ρ (Subgroup.inclusion hUP u) = 1 := by
  change ρ (projection P L U hLP hUP hdis hfactor (Subgroup.inclusion hUP u)) = _
  rw [projection_radical, map_one]

section Naturality

variable {G' : Type*} [Group G']

def restrictMap (f : G →* G') (H : Subgroup G) (H' : Subgroup G')
    (hf : ∀ x ∈ H, f x ∈ H') : H →* H' :=
  (f.comp H.subtype).codRestrict H' (fun x => hf x x.property)

variable (P' L' U' : Subgroup G') (hL'P' : L' ≤ P') (hU'P' : U' ≤ P')
variable (hdis' : L' ⊓ U' = ⊥)
variable (hfactor' : ∀ p : P', ∃ l : L', ∃ u : U', (p : G') = l * u)
variable [(U'.subgroupOf P').Normal]

theorem projection_natural (f : G →* G')
    (hP : ∀ x ∈ P, f x ∈ P') (hL : ∀ x ∈ L, f x ∈ L')
    (hU : ∀ x ∈ U, f x ∈ U') (p : P) :
    projection P' L' U' hL'P' hU'P' hdis' hfactor' (restrictMap f P P' hP p) =
      restrictMap f L L' hL (projection P L U hLP hUP hdis hfactor p) := by
  obtain ⟨l, u, hlu⟩ := hfactor p
  rw [projection_of_factor P L U hLP hUP hdis hfactor p l u hlu]
  apply projection_of_factor P' L' U' hL'P' hU'P' hdis' hfactor'
    (restrictMap f P P' hP p) (restrictMap f L L' hL l) (restrictMap f U U' hU u)
  change f (p : G) = f (l : G) * f (u : G)
  rw [hlu, map_mul]

theorem inflate_natural (f : G →* G')
    (hP : ∀ x ∈ P, f x ∈ P') (hL : ∀ x ∈ L, f x ∈ L')
    (hU : ∀ x ∈ U, f x ∈ U') (ρ : Representation k L' V) (p : P) :
    inflate P' L' U' hL'P' hU'P' hdis' hfactor' ρ (restrictMap f P P' hP p) =
      inflate P L U hLP hUP hdis hfactor (ρ.comp (restrictMap f L L' hL)) p := by
  change ρ (projection P' L' U' hL'P' hU'P' hdis' hfactor'
    (restrictMap f P P' hP p)) =
      ρ (restrictMap f L L' hL (projection P L U hLP hUP hdis hfactor p))
  rw [projection_natural P L U hLP hUP hdis hfactor P' L' U' hL'P' hU'P' hdis' hfactor' f hP hL hU p]

end Naturality

end Feit.ParabolicLeviProjectionR13
