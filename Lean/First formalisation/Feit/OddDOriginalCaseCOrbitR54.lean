import Feit.OddDOriginalCentralOrbitR54

/-! Original case C of odd_d_equal_cusps.tex274-311. The SAME all-ones
Clifford volume is an element of the finite central kernel. Its Frobenius
formula and tau=1 exhibit z0 as an actual central difference. The actual
coinvariant quotient kills that difference; obstruction(z0)=1 is derived,
not supplied. The sign-image and central-action APIs then give two N-orbits.

Finite-kernel membership, its actual Frobenius restriction and coinvariant
quotient dictionary, finite-model/stabilizer coordinates, diagonal quotient
order and central action remain INTERNAL geometric population. This does not
identify a different pair action or count enriched character pairs. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalCaseCOrbitR54
open OddDOriginalRationalSwapR54 KernelOrbitStabilizerQuotientR3

variable {C G D X : Type*} [Group C] [Group G] [Group D] [MulAction G X]
  {s : ℕ}
  (F : C →* C) (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (K : Subgroup C) (hK : K ≤ Z) (z0 : C) (hz0 : z0 ∈ K)
  (volume : (Fin (2 * s) → ZMod 2) → C)
  (delta : Fin (2 * s) → ZMod 2)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (dot delta v).val * volume v)
  (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a)
  (i : G →* C)
  (hfixed : ∀ c, F c = c → ∃ g, i g = c)
  (q : G →* D) (x : X)
  (hcoord : ∀ g ∈ MulAction.stabilizer G x,
    ∃ v : Fin (2 * s) → ZMod 2, (∑ j, v j) = 0 ∧
      ∃ z ∈ Z, i g = volume v * z)
  (hstabilize : ∀ g (v : Fin (2 * s) → ZMod 2), (∑ j, v j) = 0 →
    ∀ z ∈ Z, i g = volume v * z → g ∈ MulAction.stabilizer G x)
  (obstruction : K →* D)
  (hboundary : ∀ g (v : Fin (2 * s) → ZMod 2), (∑ j, v j) = 0 →
    ∀ z ∈ Z, i g = volume v * z → ∀ a : K,
      (a : C) = F (volume v) * (volume v)⁻¹ → q g = obstruction a)


variable (FK : K →* K) (hFK : ∀ a : K, (FK a : C) = F (a : C))
  (hquotient : ∀ a : K, obstruction (FK a) = obstruction a)
  (hvolume : volume (fun _ => 1) ∈ K)
  (htau : (∑ j, delta j) = 1)

include hF hFK hquotient hvolume htau in
/-- The literal all-ones central volume supplies the difference killed by
the actual coinvariant quotient. No zero-obstruction premise is used. -/
theorem original_central_obstruction : obstruction ⟨z0, hz0⟩ = 1 := by
  have hone : (∑ _j : Fin (2 * s), (1 : ZMod 2)) = 0 := by
    simp [Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
  have hFone : F (volume (fun _ => 1)) = z0 * volume (fun _ => 1) := by
    simpa [dot, htau, ZMod.val_one_eq_one_mod] using hF (fun _ => 1) hone
  let e : K := ⟨volume (fun _ => 1), hvolume⟩
  have he : FK e = (⟨z0, hz0⟩ : K) * e := by
    apply Subtype.ext
    change (FK e : C) = z0 * volume (fun _ => 1)
    rw [hFK]
    exact hFone
  have h := congrArg obstruction he
  rw [map_mul, hquotient] at h
  exact mul_right_cancel (h.symm.trans (one_mul (obstruction e)).symm)

include hZ hK hz0 hF hLang hfixed hcoord hstabilize hboundary
  hFK hquotient hvolume htau in
/-- The original tau=1 case has trivial actual stabilizer image and two
kernel orbits. The same sign formula and same quotient are used. -/
theorem original_image_and_kernel_count (hq : Function.Surjective q)
    (hD : Nat.card D = 2) :
    stabilizerImage q x = ⊥ ∧
      Nat.card (MulAction.orbitRel.Quotient q.ker (MulAction.orbit G x)) = 2 := by
  have hz := original_central_obstruction F K z0 hz0 volume delta hF
    obstruction FK hFK hquotient hvolume htau
  have himage : stabilizerImage q x = ⊥ := by
    apply bot_unique
    intro a ha
    obtain ⟨v, hv, rfl⟩ :=
      (OddDOriginalSignOrbitR54.original_image_mem_iff F Z hZ K hK z0 hz0
        volume delta hF hLang i hfixed q x hcoord hstabilize obstruction hboundary a).mp ha
    simp [hz]
  refine ⟨himage, ?_⟩
  rw [card_kernelOrbits_eq_index q x hq, himage]
  simpa using hD

include hZ hK hz0 hF hLang hfixed hcoord hstabilize hboundary
  hFK hquotient hvolume htau in
/-- The original central rational scalars fix the same action, so the
literal case-C kernel count is the N-count, without an orbit-equality input. -/
theorem original_case_C (N T : Subgroup G) [N.Normal]
    (hker : q.ker = N ⊔ T) (hT : T ≤ Subgroup.center G)
    (hfix : ∀ t ∈ T, t • x = x)
    (hq : Function.Surjective q) (hD : Nat.card D = 2) :
    Nat.card (MulAction.orbitRel.Quotient N (MulAction.orbit G x)) = 2 := by
  have hc := (original_image_and_kernel_count F Z hZ K hK z0 hz0 volume delta
    hF hLang i hfixed q x hcoord hstabilize obstruction hboundary FK hFK
    hquotient hvolume htau hq hD).2
  let e : MulAction.orbitRel.Quotient N (MulAction.orbit G x) ≃
      MulAction.orbitRel.Quotient q.ker (MulAction.orbit G x) :=
    Quotient.congrRight
      (OddDOriginalCentralOrbitR54.original_orbit_rel q x N T hker hT hfix)
  exact (Nat.card_congr e).trans hc

end Feit.OddDOriginalCaseCOrbitR54
