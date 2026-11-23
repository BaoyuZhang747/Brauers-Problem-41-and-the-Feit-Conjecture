import Feit.IsotypicSubspaceTransportR2
import Feit.OddDOriginalCaseBMultiplicityOneR54

/-! The actual rational centralizer acts on the SAME literal U/theta
projector of rho restricted to N. It need not lie inside N: its action
comes from rho on G. The old rational-volume/Lang/Taylor construction is
then applied on this exact space, and its B restriction is identified
with the literal stabilizer representation. Geometry, scalar, index and
Taylor data remain internal; no unrelated W/R or total character is input. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalLiteralMultiplicityR55

variable {G H : Type} [Group G] [Finite G] [Group H]

/-- Construct the centralizer action from actual group conjugation and
the original representation, using the retained projector restriction. -/
def originalAction (N : Subgroup G) (rho : Irr G)
    (U : Subgroup N) (theta : Irr U) (phi : H →* G)
    (a : H →* MulAut U)
    (htheta : ∀ h u, theta (a h u) = theta u)
    (hconj : ∀ h (u : U),
      phi h * ((u : N) : G) * (phi h)⁻¹ = (((a h u : U) : N) : G)) :
    Representation ℂ H
      (IsotypicStabilizerTraceR2.space (rho.realization.representation.comp N.subtype) U theta) :=
  IsotypicSubspaceTransportR2.actionRepresentation
    (rho.realization.representation.comp N.subtype) U theta
    (rho.realization.representation.comp phi) a htheta (by
      intro h u
      change rho.realization.representation (phi h) *
          rho.realization.representation ((u : N) : G) =
        rho.realization.representation (((a h u : U) : N) : G) *
          rho.realization.representation (phi h)
      rw [← map_mul, ← map_mul]
      congr 1
      have he := congrArg (fun x : G => x * phi h) (hconj h u)
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using he)

/-- On the actual B subgroup, the constructed action is the identical
literal projector representation, by the original subgroup inclusion. -/
theorem originalAction_restrict (N : Subgroup G) (rho : Irr G)
    (U : Subgroup N) (theta : Irr U) (phi : H →* G)
    (a : H →* MulAut U)
    (htheta : ∀ h u, theta (a h u) = theta u)
    (hconj : ∀ h (u : U),
      phi h * ((u : N) : G) * (phi h)⁻¹ = (((a h u : U) : N) : G))
    (B : Subgroup H) (j : B →* IsotypicStabilizerTraceR2.stabilizer U theta)
    (hB : ∀ b : B, phi (b : H) =
      ((IsotypicStabilizerTraceR2.inclusion U theta (j b) : N) : G)) :
    (originalAction N rho U theta phi a htheta hconj).comp B.subtype =
      (IsotypicStabilizerTraceR2.representation
        (rho.realization.representation.comp N.subtype) U theta).comp j := by
  apply MonoidHom.ext
  intro b
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change rho.realization.representation (phi (b : H)) v =
    rho.realization.representation
      ((IsotypicStabilizerTraceR2.inclusion U theta (j b) : N) : G) v
  rw [hB]

section RationalCentralizer

variable {C Z0 : Type} [Group C] [Group Z0] {s : ℕ}
  (F : C →* C)
  (N : Subgroup G) (rho : Irr G) (U : Subgroup N) (theta : Irr U)
  (phi : F.eqLocus (MonoidHom.id C) →* G)
  (a : F.eqLocus (MonoidHom.id C) →* MulAut U)
  (htheta : ∀ h u, theta (a h u) = theta u)
  (hconj : ∀ h (u : U),
    phi h * ((u : N) : G) * (phi h)⁻¹ = (((a h u : U) : N) : G))
  [Nontrivial (IsotypicStabilizerTraceR2.space
    (rho.realization.representation.comp N.subtype) U theta)]

variable (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (z0 : C) (hz0 : z0 ∈ Z) (hz02 : z0 * z0 = 1)
  (volume : (Fin (2 * s) → ZMod 2) → C)
  (delta : Fin (2 * s) → ZMod 2)
  (hdeltaEven : (∑ i, delta i) = 0)
  (hdelta : ¬ ∀ i j, delta i = delta j)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (OddDOriginalRationalSwapR54.dot delta v).val * volume v)
  (hcommVolume : ∀ v w, (∑ i, v i) = 0 → (∑ i, w i) = 0 →
    ⁅volume v, volume w⁆ = z0 ^ (OddDOriginalRationalSwapR54.dot v w).val)
  (hLang : ∀ c ∈ Z, ∃ t ∈ Z, t⁻¹ * F t = c)
  (B : Subgroup (F.eqLocus (MonoidHom.id C))) [B.Normal] [Finite B]
  (j : B →* IsotypicStabilizerTraceR2.stabilizer U theta)
  (hB : ∀ b : B, phi (b : F.eqLocus (MonoidHom.id C)) =
    ((IsotypicStabilizerTraceR2.inclusion U theta (j b) : N) : G))
  (z : Z0 →* Subgroup.center B) (lambda : Z0 →* ℂˣ)
  (hscalar : ∀ c : Z0,
    ((originalAction N rho U theta phi a htheta hconj).comp B.subtype) (z c : B) =
      (lambda c : ℂ) • (1 : Module.End ℂ
        (IsotypicStabilizerTraceR2.space
          (rho.realization.representation.comp N.subtype) U theta)))
  (hcomm : ∀ u v : B, ⁅u, v⁆ ∈ Subgroup.center B)
  (hpair : ∀ u : B, u ∉ Subgroup.center B →
    ∃ v : B, ∃ c : Z0, (z c : B) = ⁅u, v⁆ ∧ lambda c ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center B).index = d ^ 2)
  (c0 : Z0) (hnegative : (lambda c0 : ℂ) = -1)
  (h : Subgroup.center B)
  (hbase : (((z c0 : B) : F.eqLocus (MonoidHom.id C)) : C) = z0)
  (hvolume : (((h : B) : F.eqLocus (MonoidHom.id C)) : C) = volume delta)
  (htotal : Module.finrank ℂ (IsotypicStabilizerTraceR2.space
    (rho.realization.representation.comp N.subtype) U theta) = 2 * d)

include hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang hB
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal in
/-- Derive the two-character total and both weights on the literal
projector from the original centralizer/Lang/Clifford/Taylor inputs. -/
theorem exists_literal_multiplicity_free_pair :
    ∃ r : F.eqLocus (MonoidHom.id C), ∃ chi psi : OrdinaryIrreducibleCharacter B,
      chi.degree = d ∧ psi.degree = d ∧ chi.character ≠ psi.character ∧
      Representation.character
        ((IsotypicStabilizerTraceR2.representation
          (rho.realization.representation.comp N.subtype) U theta).comp j) =
        (fun b => chi.character b + psi.character b) ∧
      characterInnerProduct chi.character
        (Representation.character ((IsotypicStabilizerTraceR2.representation
          (rho.realization.representation.comp N.subtype) U theta).comp j)) = 1 ∧
      characterInnerProduct psi.character
        (Representation.character ((IsotypicStabilizerTraceR2.representation
          (rho.realization.representation.comp N.subtype) U theta).comp j)) = 1 ∧
      (∀ b : B, psi.character b = chi.character ((MulAut.conjNormal r) b)) := by
  obtain ⟨r, chi, psi, hchi, hpsi, hne, hsum, hone, htwo, hswap⟩ :=
    OddDOriginalCaseBMultiplicityOneR54.exists_original_multiplicity_free_pair
      F Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
      B (originalAction N rho U theta phi a htheta hconj) z lambda hscalar hcomm hpair
      d hindex c0 hnegative h hbase hvolume htotal
  rw [originalAction_restrict N rho U theta phi a htheta hconj B j hB] at hsum hone htwo
  exact ⟨r, chi, psi, hchi, hpsi, hne, hsum, hone, htwo, hswap⟩

end RationalCentralizer
end Feit.OddDOriginalLiteralMultiplicityR55
