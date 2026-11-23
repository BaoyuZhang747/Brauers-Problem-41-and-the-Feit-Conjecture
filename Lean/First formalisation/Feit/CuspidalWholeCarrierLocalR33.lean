import Feit.CuspidalSameRootLocalExtensionR29
import Feit.CuspidalIntegralRecenteringR32

/-! Apply the existing signed-family theorem with the whole original group as
its Levi. The top cyclic carrier is proved to be the original semidirect
ambient. This is an internal transport, not an additional published input.
The raw character values and family precede the same prescribed root. -/
noncomputable section
namespace Feit.CuspidalWholeCarrierLocalR33
set_option Elab.async false
open CyclicAutomorphismAmbient
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open CyclicLiftSourceTransportR14 (lowerHom)
open LocalCyclotomicRestrictionR29 (localRestriction)

variable {S : Type*} [Group S] [Fintype S] (phi : MulAut S)

theorem top_stable : (⊤ : Subgroup S).map phi.toMonoidHom = ⊤ := by
  ext s
  constructor
  · intro _; trivial
  · intro _; exact ⟨phi.symm s, trivial, phi.apply_symm_apply s⟩

theorem whole_carrier : carrier phi (⊤ : Subgroup S) 1 = ⊤ := by
  have hn : normal phi ≤ carrier phi (⊤ : Subgroup S) 1 := by
    intro x hx
    obtain ⟨s, hs⟩ := (normalEquiv phi).surjective ⟨x, hx⟩
    have he : (SemidirectProduct.inl s : Ambient phi) = x := congrArg Subtype.val hs
    rw [← he]
    exact Subgroup.mem_sup_left ⟨s, trivial, rfl⟩
  have h := CyclicLiftQuotientR14.ambient_cover phi (⊤ : Subgroup S) (1 : S)
  rwa [sup_eq_right.mpr hn] at h

def wholeEquiv : carrier phi (⊤ : Subgroup S) 1 ≃* Ambient phi where
  toFun x := x.val
  invFun x := ⟨x, by rw [whole_carrier]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def sourceEquiv : (⊤ : Subgroup S) ≃* S where
  toFun x := x.val
  invFun x := ⟨x, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def sourceNormalEquiv :
    (lower phi (⊤ : Subgroup S)).subgroupOf (carrier phi (⊤ : Subgroup S) 1) ≃* S :=
  (lowerEquiv phi (⊤ : Subgroup S) 1).symm.trans sourceEquiv

def sourceCharacter (chi : Irr S) :
    Irr ((lower phi (⊤ : Subgroup S)).subgroupOf (carrier phi (⊤ : Subgroup S) 1)) :=
  Irr.ofOrdinary (chi.realization.pullbackOfEquiv (sourceNormalEquiv phi))

theorem sourceCharacter_apply (chi : Irr S) (s : (⊤ : Subgroup S)) :
    sourceCharacter phi chi (lowerEquiv phi (⊤ : Subgroup S) 1 s) = chi s := by
  change chi.realization.character
    (sourceEquiv ((lowerEquiv phi (⊤ : Subgroup S) 1).symm
      (lowerEquiv phi (⊤ : Subgroup S) 1 s))) = chi s
  rw [MulEquiv.symm_apply_apply, chi.realization_character]
  rfl

theorem sourceCharacter_field (chi : Irr S) : (sourceCharacter phi chi).field = chi.field :=
  (chi.realization.pullback_field (sourceNormalEquiv phi).toMonoidHom
    (sourceNormalEquiv phi).surjective).trans chi.realization_field

def ambientCharacter (X : Irr (carrier phi (⊤ : Subgroup S) 1)) : Irr (Ambient phi) :=
  Irr.ofOrdinary (X.realization.pullbackOfEquiv (wholeEquiv phi).symm)

theorem ambientCharacter_apply (X : Irr (carrier phi (⊤ : Subgroup S) 1)) (a : Ambient phi) :
    ambientCharacter phi X a = X ((wholeEquiv phi).symm a) := by
  change X.realization.character ((wholeEquiv phi).symm a) = _
  rw [X.realization_character]

theorem ambientCharacter_closure (X : Irr (carrier phi (⊤ : Subgroup S) 1)) (a : Ambient phi) :
    (ambientCharacter phi X).closureValue a = X.closureValue ((wholeEquiv phi).symm a) := by
  apply Subtype.ext
  simp only [Irr.closureValue_coe, ambientCharacter_apply]

section Local
variable {Kv Ω : Type*} [Field Kv] [Field Ω] [CharZero Ω] [Algebra ℚ Kv]
  [Algebra Kv Ω] [IsScalarTower ℚ Kv Ω]
  (K : IntermediateField ℚ ℂ) (iK : K →ₐ[ℚ] Kv)
  (j : cyclotomicClosure →ₐ[ℚ] Ω)
  (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
    j z = algebraMap Kv Ω (iK ⟨z, hz⟩))
  (chi : Irr S) (hchiK : chi.field ≤ K)

def localValues (s : S) : Kv := iK ⟨chi s, hchiK (mem_characterField (chi : S → ℂ) s)⟩

include hcompat in
theorem localValues_map (s : S) :
    algebraMap Kv Ω (localValues K iK chi hchiK s) = j (chi.closureValue s) := by
  have hm : (chi.closureValue s : ℂ) ∈ K := by
    rw [Irr.closureValue_coe]
    exact hchiK (mem_characterField (chi : S → ℂ) s)
  simpa only [localValues, Irr.closureValue_coe] using (hcompat (chi.closureValue s) hm).symm

variable (r : ℕ) (horder : orderOf phi = r) (b xi q : Kvˣ) (a : ℤ)
  (hb : b = xi * q ^ a) (p : Kv) (hp : p ≠ 0) (hq : (q : Kv) = p ^ r)
  (D : CuspidalSignedFrobeniusFamilyR29.Data Kv S phi r b q (localValues K iK chi hchiK))
  (alpha : cyclotomicClosureˣ)
  (halpha : j (alpha : cyclotomicClosure) ^ r = algebraMap Kv Ω (xi : Kv))
  (hpower : (((alpha : cyclotomicClosure) : ℂ) ^ r) ∈ K)

local notation "HL" => carrier phi (⊤ : Subgroup S) 1
local notation "NL" => Subgroup.subgroupOf (lower phi (⊤ : Subgroup S)) (HL)

include hcompat horder hb hp hq D halpha hpower in
/-- One actual ambient extension follows from the raw full scalar family.
The original application sets r=3*f and q=p^(3*f), retaining every signed
cohomology quotient. No extension or normalized family is a source premise. -/
theorem exists_local
    (hA : BrauerRealisationInput (Ambient phi))
    (hHL : BrauerRealisationInput (HL)) (hNL : BrauerRealisationInput (NL))
    (hQL : letI := lowerNormal phi (⊤ : Subgroup S) 1 (top_stable phi) (Subgroup.one_mem _)
      BrauerRealisationInput ((HL) ⧸ (NL)))
    (hcompare : CyclotomicVirtualTraceComparisonInputR29.Input (HL) Ω j) :
    ∃ Z : Irr (Ambient phi), (∀ s, Z (SemidirectProduct.inl s) = chi s) ∧
      ∀ sigma : Ω ≃ₐ[Kv] Ω, ∃ ell : Ambient phi ⧸ normal phi →* ℂˣ,
        Irr.galoisConjugate hA (localRestriction j sigma) Z =
          Z.twist (ell.comp (QuotientGroup.mk' (normal phi))) ∧
        (ell (generator phi) : ℂ) =
          ((localRestriction j sigma (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) := by
  classical
  letI := lowerNormal phi (⊤ : Subgroup S) 1 (top_stable phi) (Subgroup.one_mem _)
  let D0 := CuspidalIntegralRecenteringR32.recentered phi r b xi q
    (localValues K iK chi hchiK) a hb D
  have hpi (s : (⊤ : Subgroup S)) :
      (⊤ : Subgroup S).subtype (CyclicLiftInflatedSourceR14.lowerAction phi ⊤ 1
        (top_stable phi) (Subgroup.one_mem _) s) = phi ((⊤ : Subgroup S).subtype s) := by
    change CyclicLiftSourceTransportR14.action phi (CyclicLiftGeometryR14.lift phi 1) s = phi s
    rw [CyclicLiftSourceTransportR14.action_lift]
    simp
  have hvalues (s : (⊤ : Subgroup S)) :
      algebraMap Kv Ω (localValues K iK chi hchiK s) =
        j ((sourceCharacter phi chi).closureValue (lowerEquiv phi ⊤ 1 s)) := by
    rw [localValues_map K iK j hcompat chi hchiK]
    apply congrArg j
    apply Subtype.ext
    simp only [Irr.closureValue_coe, sourceCharacter_apply]
  obtain ⟨X, hX⟩ := CuspidalSameRootLocalExtensionR29.exists_extension K iK j hcompat
    phi ⊤ (top_stable phi) (⊤ : Subgroup S).subtype phi hpi r horder xi q
    (localValues K iK chi hchiK) D0 p 1 (xi : Kv) alpha hp one_ne_zero halpha
    (by simp) hq hpower (sourceCharacter phi chi)
    (by simpa only [sourceCharacter_field] using hchiK) hHL hNL hQL hvalues hcompare
  refine ⟨ambientCharacter phi X.val, ?_, ?_⟩
  · intro s
    rw [ambientCharacter_apply]
    have he : (wholeEquiv phi).symm (SemidirectProduct.inl s) = lowerHom phi ⊤ 1 ⟨s, trivial⟩ := rfl
    rw [he]
    exact (X.property (lowerEquiv phi ⊤ 1 ⟨s, trivial⟩)).trans
      (sourceCharacter_apply phi chi ⟨s, trivial⟩)
  · intro sigma
    obtain ⟨ell, hell, hreturn⟩ := hX sigma
    let line := CyclicLiftQuotientR14.transportedLine phi ⊤ 1 (top_stable phi)
      (Subgroup.one_mem _) r horder (map_one phi) (by trivial) ell
    refine ⟨CuspidalSignedVirtualBridgeR29.complexLine line, ?_, ?_⟩
    · ext g
      rw [Irr.galoisConjugate_apply, ambientCharacter_closure, Irr.twist_apply,
        ambientCharacter_apply]
      have h := congrArg (fun Y : Irr (HL) => Y ((wholeEquiv phi).symm g)) hreturn
      rw [Irr.galoisConjugate_apply, Irr.twist_apply] at h
      have hl : line (QuotientGroup.mk' (normal phi) g) =
          ell (QuotientGroup.mk' (NL) ((wholeEquiv phi).symm g)) :=
        CyclicLiftQuotientR14.transportedLine_mk phi ⊤ 1 (top_stable phi)
          (Subgroup.one_mem _) r horder (map_one phi) (by trivial) ell
          ((wholeEquiv phi).symm g)
      simpa only [CuspidalSignedVirtualBridgeR29.complexLine, MonoidHom.comp_apply,
        Units.coe_map, hl] using h
    · change ((line (generator phi) : cyclotomicClosure) : ℂ) = _
      have hg : line (generator phi) = ell
          (QuotientGroup.mk' (NL) (CyclicLiftQuotientR14.generator phi ⊤ 1)) :=
        CyclicLiftQuotientR14.transportedLine_generator phi ⊤ 1 (top_stable phi)
          (Subgroup.one_mem _) r horder (map_one phi) (by trivial) ell
      exact (congrArg (fun u : cyclotomicClosureˣ => ((u : cyclotomicClosure) : ℂ)) hg).trans
        (congrArg (fun z : cyclotomicClosure => (z : ℂ)) hell)
end Local
end Feit.CuspidalWholeCarrierLocalR33
