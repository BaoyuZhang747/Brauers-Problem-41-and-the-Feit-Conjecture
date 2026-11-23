import Feit.RepresentationLiteralRangeCornerR14
import Feit.HeckeBlockRangeCorrectionR14

/-! Correct the SAME operator on the literal range of a selected Hecke
idempotent. The actual corner equivalence transports its unit B without a
matrix decomposition or a splitting hypothesis. No coefficient-semilinear
fixedness, primitive irreducibility or constituent extension is asserted. -/
noncomputable section
namespace Feit.HeckeLocalCornerCorrectionR18
open RepresentationIdempotentCornerR2 RepresentationLiteralRangeCornerR14
open HeckeBlockCorrectionR14 HeckeBlockRangeCorrectionR14

variable {K G V H : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [Semiring H] [Algebra K H]
  (rho : Representation K G V)
  (Phi : H ≃ₐ[K] Representation.IntertwiningMap rho rho)
  (e : H) (he : IsIdempotentElem e)

/-- The actual corner acts as the full self-intertwiner ring of its own range. -/
def cornerAction : he.Corner ≃+*
    Representation.IntertwiningMap (Phi e).range.toRepresentation
      (Phi e).range.toRepresentation :=
  (cornerCongr Phi.toRingEquiv e he).trans
    (cornerEquiv rho (Phi e) (mapped_idempotent Phi.toRingEquiv e he)).symm

theorem cornerAction_apply (a : he.Corner)
    (x : LinearMap.range (Phi e).toLinearMap) :
    (cornerAction rho Phi e he a x : V) = Phi a.val (x : V) :=
  cornerEquiv_symm_apply rho (Phi e) (mapped_idempotent Phi.toRingEquiv e he)
    (cornerCongr Phi.toRingEquiv e he a) x

/-- B is a unit on the selected range, not on the original ambient space. -/
def localB (B : he.Cornerˣ) :
    (Representation.IntertwiningMap (Phi e).range.toRepresentation
      (Phi e).range.toRepresentation)ˣ :=
  Units.map (cornerAction rho Phi e he).toMonoidHom B

variable (Q : (Module.End K V)ˣ) (delta : H ≃ₐ[K] H)
  (hQ : ∀ a : H,
    Q.val * (Phi a).toLinearMap * Q.inv = (Phi (delta a)).toLinearMap)
  (B : he.Cornerˣ)
  (hinner : ∀ a : he.Corner, delta a.val = (B.val * a * B.inv).val)

include hQ hinner in
/-- The component identity derives stability of the literal range. -/
theorem component_stable : Commute Q.val (Phi e).toLinearMap := by
  have hefixed : delta e = e := by
    have h := hinner (1 : he.Corner)
    change delta e = (B.val * 1 * B.inv).val at h
    change delta e = (1 : he.Corner).val
    simpa only [mul_one, B.val_inv] using h
  have h := hQ e
  rw [hefixed] at h
  have ht := congrArg (fun f : Module.End K V => f * Q.val) h
  change Q.val * (Phi e).toLinearMap = (Phi e).toLinearMap * Q.val
  simpa only [mul_assoc, Q.inv_val, mul_one] using ht

/-- The original Q and its original inverse restrict to the same range. -/
def restrictedQ : (Module.End K (LinearMap.range (Phi e).toLinearMap))ˣ :=
  rangeUnit (Phi e).toLinearMap Q
    (component_stable rho Phi e he Q delta hQ B hinner)

theorem restrictedQ_apply (x : LinearMap.range (Phi e).toLinearMap) :
    ((restrictedQ rho Phi e he Q delta hQ B hinner).val x : V) =
      Q.val (x : V) := rfl

theorem restrictedQ_inv_apply (x : LinearMap.range (Phi e).toLinearMap) :
    ((restrictedQ rho Phi e he Q delta hQ B hinner).inv x : V) =
      Q.inv (x : V) := rfl

theorem restricted_conjugation (a : he.Corner)
    (x : LinearMap.range (Phi e).toLinearMap) :
    (restrictedQ rho Phi e he Q delta hQ B hinner).val
        (cornerAction rho Phi e he a
          ((restrictedQ rho Phi e he Q delta hQ B hinner).inv x)) =
      cornerAction rho Phi e he (B.val * a * B.inv) x := by
  have hc : Q.val * (Phi a.val).toLinearMap * Q.inv =
      (Phi (B.val * a * B.inv).val).toLinearMap :=
    (hQ a.val).trans
      (congrArg (fun z : H => (Phi z).toLinearMap) (hinner a))
  apply Subtype.ext
  calc
    _ = Q.val (Phi a.val (Q.inv (x : V))) := by
      change Q.val (cornerAction rho Phi e he a
        ((restrictedQ rho Phi e he Q delta hQ B hinner).inv x) : V) = _
      exact (congrArg Q.val (cornerAction_apply rho Phi e he a
        ((restrictedQ rho Phi e he Q delta hQ B hinner).inv x))).trans
          (congrArg (fun v : V => Q.val (Phi a.val v))
            (restrictedQ_inv_apply rho Phi e he Q delta hQ B hinner x))
    _ = Phi (B.val * a * B.inv).val (x : V) := LinearMap.congr_fun hc (x : V)
    _ = _ := (cornerAction_apply rho Phi e he (B.val * a * B.inv) x).symm

/-- The same restricted representation with its literal linear-map range carrier. -/
abbrev localRepresentation : Representation K G
    (LinearMap.range (Phi e).toLinearMap) :=
  Subrepresentation.toRepresentation
    (Representation.IntertwiningMap.range rho rho (Phi e))

local notation "R" => localRepresentation rho Phi e
local notation "QE" => restrictedQ rho Phi e he Q delta hQ B hinner
local notation "BE" => localB rho Phi e he B

/-- Component innerness becomes the exact hypothesis of the proved correction. -/
theorem restricted_inner
    (a : Representation.IntertwiningMap (Phi e).range.toRepresentation
      (Phi e).range.toRepresentation) :
    (QE).val * actionMap (R) (AlgHom.id K _) a * (QE).inv =
      (actingUnit (R) (AlgHom.id K _) (BE)).val *
        actionMap (R) (AlgHom.id K _) a *
          (actingUnit (R) (AlgHom.id K _) (BE)).inv := by
  obtain ⟨z, rfl⟩ := (cornerAction rho Phi e he).surjective a
  apply LinearMap.ext
  intro x
  change (QE).val (cornerAction rho Phi e he z ((QE).inv x)) =
    cornerAction rho Phi e he B.val
      (cornerAction rho Phi e he z (cornerAction rho Phi e he B.inv x))
  exact (restricted_conjugation rho Phi e he Q delta hQ B hinner z x).trans
    (by rw [map_mul, map_mul]; rfl)

/-- The prescribed local correction uses the SAME Q and selected B. -/
def correction : (Module.End K (LinearMap.range (Phi e).toLinearMap))ˣ :=
  corrected (R) (AlgHom.id K _) (QE) (BE)

theorem correction_apply (x : LinearMap.range (Phi e).toLinearMap) :
    ((correction rho Phi e he Q delta hQ B hinner).val x : V) =
      Q.val (Phi B.inv.val (x : V)) := by
  change ((QE).val (cornerAction rho Phi e he B.inv x) : V) = _
  exact (restrictedQ_apply rho Phi e he Q delta hQ B hinner
    (cornerAction rho Phi e he B.inv x)).trans
      (congrArg Q.val (cornerAction_apply rho Phi e he B.inv x))

theorem correction_commutes
    (a : Representation.IntertwiningMap (Phi e).range.toRepresentation
      (Phi e).range.toRepresentation) :
    Commute (correction rho Phi e he Q delta hQ B hinner).val a.toLinearMap :=
  corrected_commutes (R) (AlgHom.id K _) (QE) (BE)
    (restricted_inner rho Phi e he Q delta hQ B hinner) a

theorem correction_pow (r : ℕ) (hQr : Q ^ r = 1) (hBr : B ^ r = 1) :
    correction rho Phi e he Q delta hQ B hinner ^ r = 1 := by
  have hq : (QE) ^ r = 1 :=
    rangeUnit_pow (Phi e).toLinearMap Q
      (component_stable rho Phi e he Q delta hQ B hinner) r hQr
  have hb : (BE) ^ r = 1 := by
    change (Units.map (cornerAction rho Phi e he).toMonoidHom B) ^ r = 1
    rw [← map_pow, hBr, map_one]
  exact corrected_pow (R) (AlgHom.id K _) (QE) (BE)
    (restricted_inner rho Phi e he Q delta hQ B hinner) r hq hb

theorem correction_covariance (psi : G →* G)
    (hcov : ∀ g, Q.val * rho g * Q.inv = rho (psi g)) (g : G) :
    (correction rho Phi e he Q delta hQ B hinner).val * (R) g *
      (correction rho Phi e he Q delta hQ B hinner).inv = (R) (psi g) := by
  have hlocal (g : G) : (QE).val * (R) g * (QE).inv = (R) (psi g) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change Q.val (rho g (Q.inv (x : V))) = rho (psi g) (x : V)
    exact LinearMap.congr_fun (hcov g) (x : V)
  exact corrected_covariance (R) (AlgHom.id K _) (QE) (BE) psi hlocal g

end Feit.HeckeLocalCornerCorrectionR18
