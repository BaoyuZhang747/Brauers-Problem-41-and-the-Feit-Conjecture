import Feit.HeckeCoefficientFieldCorrectionR24

/-! The component identity has the SAME coefficient-field provenance as B.
A positive period of B supplies this fact through the actual nonunital
corner inclusion, so no separate field-of-definition premise for e remains. -/

noncomputable section
namespace Feit.HeckeCoefficientFieldPeriodR24
open Representation HeckeScalarExtensionR18

theorem corner_val_pow_succ {H : Type*} [Semiring H]
    {e : H} (he : IsIdempotentElem e) (a : he.Corner) (m : ℕ) :
    (a ^ (m + 1)).val = a.val ^ (m + 1) := by
  induction m with
  | zero => simp only [Nat.zero_add, pow_one]
  | succ m ih =>
    calc
      (a ^ (m + 1 + 1)).val = (a ^ (m + 1) * a).val :=
        congrArg Subtype.val (pow_succ a (m + 1))
      _ = (a ^ (m + 1)).val * a.val := rfl
      _ = a.val ^ (m + 1) * a.val := congrArg (fun z : H => z * a.val) ih
      _ = a.val ^ (m + 1 + 1) := (pow_succ a.val (m + 1)).symm

theorem identity_mem_range_of_period {A H : Type*} [Semiring A] [Semiring H]
    (f : A →+* H) (e : H) (he : IsIdempotentElem e) (B : he.Cornerˣ)
    (r : ℕ) (hr : r ≠ 0) (hBr : B ^ r = 1)
    (hB : B.val.val ∈ Set.range f) : e ∈ Set.range f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  obtain ⟨b0, hb0⟩ := hB
  refine ⟨b0 ^ (m + 1), ?_⟩
  rw [map_pow, hb0]
  have h := congrArg (fun u : he.Cornerˣ => u.val.val) hBr
  change (B.val ^ (m + 1)).val = e at h
  exact (corner_val_pow_succ he B.val m).symm.trans h

variable {L K G V I : Type*} [Field L] [Field K] [Algebra L K]
  [Group G] [AddCommGroup V] [Module K V]
  (M : CoxeterMatrix I) (q : I → L) (rho : Representation K G V)
  (Phi : CoxeterHeckePresentationR2.Algebra K M
    (fun i => algebraMap L K (q i)) ≃ₐ[K] IntertwiningMap rho rho)
  (e : CoxeterHeckePresentationR2.Algebra K M (fun i => algebraMap L K (q i)))
  (he : IsIdempotentElem e) (Q : (Module.End K V)ˣ)
  (delta : CoxeterHeckePresentationR2.Algebra K M (fun i => algebraMap L K (q i)) ≃ₐ[K]
    CoxeterHeckePresentationR2.Algebra K M (fun i => algebraMap L K (q i)))
  (hQ : ∀ a, Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)
  (r : ℕ) (hr : r ≠ 0) (hBr : B ^ r = 1)
  (hBL : B.val.val ∈ Set.range (coefficientMap L K M q))
  (sigma : K ≃+* K)

local instance : RingHomInvPair sigma.toRingHom sigma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma
local instance : RingHomInvPair sigma.symm.toRingHom sigma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma

theorem correction_return (S : V ≃ₛₗ[sigma.toRingHom] V)
    (hscalar : ∀ c : L, sigma (algebraMap L K c) = algebraMap L K c)
    (hgen : ∀ i x, S (Phi (CoxeterHeckePresentationR2.generator K M
      (fun i => algebraMap L K (q i)) i) x) =
      Phi (CoxeterHeckePresentationR2.generator K M
        (fun i => algebraMap L K (q i)) i) (S x))
    (c : K) (hSQ : ∀ x, S (Q.val x) = c • Q.val (S x)) :
    let heL := identity_mem_range_of_period
      (coefficientMap L K M q).toRingHom e he B r hr hBr hBL
    let hE := HeckeCoefficientFieldCorrectionR24.definedOver_commutes
      M q rho Phi sigma S.toLinearMap hscalar hgen e heL
    let T := HeckeLocalCornerSemilinearR18.response rho Phi e sigma S hE
    let D := HeckeLocalCornerCorrectionR18.correction rho Phi e he Q delta hQ B hinner
    ∀ x, T (D.val x) = c • D.val (T x) := by
  dsimp only
  exact HeckeCoefficientFieldCorrectionR24.correction_return
    M q rho Phi e he Q delta hQ B hinner
    (identity_mem_range_of_period (coefficientMap L K M q).toRingHom e he B r hr hBr hBL)
    hBL sigma S hscalar hgen c hSQ

end Feit.HeckeCoefficientFieldPeriodR24
