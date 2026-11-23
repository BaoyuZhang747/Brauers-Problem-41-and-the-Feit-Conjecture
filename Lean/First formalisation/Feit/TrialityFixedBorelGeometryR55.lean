import Feit.ParabolicLeviProjectionR13
import Feit.CommutingFixedRestrictionR12

/-! The literal fixed-point Borel decomposition on the original carrier.
The ambient standard B=T U, its normal radical, and its F/sigma stability
remain the precise structural input. Projection naturality derives the
fixed torus factor; the SAME remaining radical factor is then fixed.
No Lang theorem, finite split BN model, character or matched outcome is an
input. Identification of the ambient groups with the original algebraic
triality model remains explicit in the source application.
-/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityFixedBorelGeometryR55
open SkewFixedPoints ParabolicLeviProjectionR13

variable {A : Type*} [Group A]

/-- The subgroup H^F, as a literal subgroup of A^F. -/
def fixedPart (F : A →* A) (H : Subgroup A) : Subgroup (fixedSubgroup F) :=
  H.comap (fixedSubgroup F).subtype

/-- The actual inclusion H^F -> H, with no independently chosen equivalence. -/
def ambientHom (F : A →* A) (H : Subgroup A) : fixedPart F H →* H where
  toFun x := ⟨x.val.val, x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fixedPart_le (F : A →* A) {H J : Subgroup A} (h : H ≤ J) :
    fixedPart F H ≤ fixedPart F J := by
  intro x hx
  exact h hx

theorem fixedPart_disjoint (F : A →* A) (T U : Subgroup A)
    (hdis : T ⊓ U = ⊥) : fixedPart F T ⊓ fixedPart F U = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have ha : (x : A) ∈ T ⊓ U := hx
  rw [hdis] at ha
  change x = 1
  exact Subtype.ext ha

/-- The radical inside the fixed Borel is the preimage of the ambient
radical inside B under the literal inclusion. -/
theorem subgroupOf_eq_comap (F : A →* A) (B U : Subgroup A) :
    (fixedPart F U).subgroupOf (fixedPart F B) =
      (U.subgroupOf B).comap (ambientHom F B) := rfl

theorem fixedPart_normal (F : A →* A) (B U : Subgroup A)
    [(U.subgroupOf B).Normal] :
    ((fixedPart F U).subgroupOf (fixedPart F B)).Normal := by
  rw [subgroupOf_eq_comap]
  infer_instance

section Factorization
variable (F : A →* A) (B T U : Subgroup A)
  (hTB : T ≤ B) (hUB : U ≤ B) (hdis : T ⊓ U = ⊥)
  (hfactor : ∀ b : B, ∃ t : T, ∃ u : U, (b : A) = t * u)
  [hNormal : (U.subgroupOf B).Normal]
  (hFB : ∀ x ∈ B, F x ∈ B)
  (hFT : ∀ x ∈ T, F x ∈ T)
  (hFU : ∀ x ∈ U, F x ∈ U)

include hFB hFT hFU in
/-- The ambient projection of the SAME fixed Borel element is F-fixed. -/
theorem projection_fixed (b : fixedPart F B) :
    F (projection B T U hTB hUB hdis hfactor (ambientHom F B b) : A) =
      (projection B T U hTB hUB hdis hfactor (ambientHom F B b) : A) := by
  have hb : restrictMap F B B hFB (ambientHom F B b) = ambientHom F B b := by
    apply Subtype.ext
    exact b.val.property
  have hn := projection_natural B T U hTB hUB hdis hfactor
    B T U hTB hUB hdis hfactor F hFB hFT hFU (ambientHom F B b)
  rw [hb] at hn
  exact (congrArg (fun t : T => (t : A)) hn).symm

include hTB hUB hdis hfactor hNormal hFB hFT hFU in
/-- Ambient unique TU decomposition gives TU decomposition in the original
fixed carrier; neither finite factor nor its fixedness is assumed. -/
theorem fixed_factor (b : fixedPart F B) :
    ∃ t : fixedPart F T, ∃ u : fixedPart F U,
      (b : fixedSubgroup F) = t * u := by
  obtain ⟨t, u, hb⟩ := hfactor (ambientHom F B b)
  have ht : projection B T U hTB hUB hdis hfactor (ambientHom F B b) = t :=
    projection_of_factor B T U hTB hUB hdis hfactor (ambientHom F B b) t u hb
  have htf : F (t : A) = t := by
    rw [← ht]
    exact projection_fixed F B T U hTB hUB hdis hfactor hFB hFT hFU b
  have huf : F (u : A) = u := by
    have hp : F (ambientHom F B b : A) = (ambientHom F B b : A) := b.val.property
    rw [hb, map_mul, htf] at hp
    exact mul_left_cancel hp
  refine ⟨⟨⟨t, htf⟩, t.property⟩, ⟨⟨u, huf⟩, u.property⟩, ?_⟩
  apply Subtype.ext
  exact hb
end Factorization

/-- Positive-prime-field stability descends along the literal fixed carrier.
The reverse inclusion uses sigma bijectivity and commutation, never F inverse. -/
theorem fixedPart_stable (F sigma : A →* A)
    (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
    (H : Subgroup A) (hstable : ∀ x, sigma x ∈ H ↔ x ∈ H) :
    (fixedPart F H).map
      (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom =
      fixedPart F H := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    change sigma (y : A) ∈ H
    exact (hstable y).mpr hy
  · intro x hx
    obtain ⟨y, hy⟩ := hbij.2 (x : A)
    have hf : F y = y := by
      apply hbij.1
      rw [← hcomm y, hy]
      exact x.property
    refine ⟨⟨y, hf⟩, ?_, ?_⟩
    · change y ∈ H
      apply (hstable y).mp
      rw [hy]
      exact hx
    · apply Subtype.ext
      exact hy

/-- All finite geometry laws needed by the original triality HC Context,
on B^F,T^F,U^F, from the actual ambient stable B=T U. -/
theorem fixed_borel_geometry (F sigma : A →* A)
    (hcomm : Function.Commute F sigma) (hbij : Function.Bijective sigma)
    (B T U : Subgroup A) (hTB : T ≤ B) (hUB : U ≤ B) (hdis : T ⊓ U = ⊥)
    (hfactor : ∀ b : B, ∃ t : T, ∃ u : U, (b : A) = t * u)
    [(U.subgroupOf B).Normal]
    (hFB : ∀ x ∈ B, F x ∈ B) (hFT : ∀ x ∈ T, F x ∈ T)
    (hFU : ∀ x ∈ U, F x ∈ U)
    (hB : ∀ x, sigma x ∈ B ↔ x ∈ B)
    (hT : ∀ x, sigma x ∈ T ↔ x ∈ T)
    (hU : ∀ x, sigma x ∈ U ↔ x ∈ U) :
    fixedPart F T ≤ fixedPart F B ∧
    fixedPart F U ≤ fixedPart F B ∧
    fixedPart F T ⊓ fixedPart F U = ⊥ ∧
    ((fixedPart F U).subgroupOf (fixedPart F B)).Normal ∧
    (∀ b : fixedPart F B, ∃ t : fixedPart F T, ∃ u : fixedPart F U,
      (b : fixedSubgroup F) = t * u) ∧
    (fixedPart F B).map
      (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom =
      fixedPart F B ∧
    (fixedPart F T).map
      (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom =
      fixedPart F T ∧
    (fixedPart F U).map
      (CommutingFixedRestrictionR12.automorphism F sigma hcomm hbij).toMonoidHom =
      fixedPart F U := by
  exact ⟨fixedPart_le F hTB, fixedPart_le F hUB, fixedPart_disjoint F T U hdis,
    fixedPart_normal F B U, fixed_factor F B T U hTB hUB hdis hfactor hFB hFT hFU,
    fixedPart_stable F sigma hcomm hbij B hB,
    fixedPart_stable F sigma hcomm hbij T hT,
    fixedPart_stable F sigma hcomm hbij U hU⟩

end Feit.TrialityFixedBorelGeometryR55
