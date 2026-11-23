import Feit.E6ZeroOrientedOddMatchedR57
import Feit.E6ZeroNeutralCyclicR55

/-! Original odd-period oriented cover pairs from the actual finite cyclic
data. The odd-characteristic SL2 product image or the characteristic-two
commuting order-eight/order-three points supplies the SAME original x.
The retained odd-period caller then selects ONE upper X and ONE standard
line/Y. The unused auxiliary line existence in the finite constructor is
not substituted into that selection. No Lang witness or even-period model
is used; actual S, torus, character and cover applicability remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6ZeroOrientedRawOddMatchedR57
open scoped MatrixGroups
open CyclicAutomorphismAmbient

theorem odd_from_original_odd_period
    {N T C Q : Type} [Group N] [Fintype N] [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (phi beta : MulAut N) (hcomm : Commute beta phi)
    (rho : OrdinaryIrreducibleCharacter N) (hfield : rho.field = cyclotomicField 3)
    (hinv : ∀ n, rho.character (phi n) = rho.character n)
    (hdualN : ∀ n, rho.character (beta n) = star (rho.character n))
    (f : ℕ) (hodd : Odd f) (horder : orderOf phi = f)
    (hA : BrauerRealisationInput (Ambient phi))
    {K L : Type} [Field K] [Field L] [Finite K]
    (p : ℕ) [CharP L p] [NeZero p] (hp : p.Prime) (hoddp : Odd p)
    (hp5 : 5 ≤ p) (hK : Nat.card K = p ^ 2) (hcop : Nat.Coprime 24 p)
    (B : Subgroup N) (jGen : SL(2, K) × SL(2, L) →* N)
    (hker : ∀ z, jGen z = 1 ↔ z = 1 ∨
      (z.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (z.2 : Matrix (Fin 2) (Fin 2) L) = -1)
    (hjB : ∀ z, jGen z ∈ B) (hphiJ : ∀ z, phi (jGen z) = jGen z)
    (Delta : Subgroup N) [IsMulCommutative Delta]
    (hcentralB : ∀ b ∈ B, ∀ d ∈ Delta, Commute b d)
    (hBdisjoint : B ⊓ Delta = ⊥)
    (hstable : ∀ d ∈ Delta, phi d ∈ Delta)
    (S : Subgroup N)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S).Normal]
    (hjS : ∀ z, jGen z ∈ S)
    (boundary : N →* C) (torus : T →* N) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (hSkernel : S = boundary.ker)
    (hDeltaModel : Delta = (P : Subgroup T).map torus)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S))
    (chi : Irr S) (hrestrict : ∀ s : S, rho.character (s : N) = chi s)
    (hchiField : chi.field = cyclotomicField 3)
    (jAut : Ambient phi →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ b s, SemidirectProduct.inl ((jAut b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hdualS : ∀ s, chi (gamma s) = star (chi s))
    (hform : ∀ t : MulAut S, ∃ b : Ambient phi, t = jAut b ∨ t = jAut b * gamma)
    (piQ : Q →* S) (hpiQ : Function.Surjective piQ)
    (hkerQ : piQ.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = chi (piQ q))
    (lift : Ambient phi →* MulAut Q) (hlift : ∀ b q, piQ (lift b q) = jAut b (piQ q))
    (hSub : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ pair : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      pair.pair.alpha.field = cyclotomicField (24 * p) ∧ pair.pair.alpha.degree = 1 := by
  obtain ⟨d,hd,x,hx,hxB,hfixed,_hidentity,hxorder,_line⟩ :=
    E6ZeroNeutralCyclicR55.odd_generator_line p hp hoddp hp5 hK
      (MonoidHom.id N) phi.toMonoidHom (MonoidHom.id N) B
      (by intro n hn; rfl) jGen hker hjB hphiJ
  have hxS : x ∈ S := by rw [hx]; exact hjS _
  have hxp : Subgroup.zpowers x ≤ B := Subgroup.zpowers_le.mpr hxB
  have hdisjoint : Subgroup.zpowers x ⊓ Delta = ⊥ := by
    apply le_antisymm _ bot_le
    calc
      Subgroup.zpowers x ⊓ Delta ≤ B ⊓ Delta := inf_le_inf hxp le_rfl
      _ = ⊥ := hBdisjoint
  exact E6ZeroOrientedOddMatchedR57.from_original_odd_period
    phi beta hcomm rho hfield hinv hdualN f hodd horder hA
    p hoddp hcop x hxorder hfixed
    Delta (fun d hd => hcentralB x hxB d hd) hdisjoint hstable S hxS
    boundary torus connecting hnaturality honto hcard P hSkernel hDeltaModel
    hnoncomm chi hrestrict hchiField jAut hjAut hconj gamma hdualS hform
    piQ hpiQ hkerQ chiQ hinflate lift hlift hSub hBB hBU

theorem two_from_original_odd_period
    {N T C Q : Type} [Group N] [Fintype N] [Group T] [Finite T] [Group C]
    [Group Q] [Finite Q] [Group.IsPerfect Q]
    (phi beta : MulAut N) (hcomm : Commute beta phi)
    (rho : OrdinaryIrreducibleCharacter N) (hfield : rho.field = cyclotomicField 3)
    (hinv : ∀ n, rho.character (phi n) = rho.character n)
    (hdualN : ∀ n, rho.character (beta n) = star (rho.character n))
    (f : ℕ) (hodd : Odd f) (horder : orderOf phi = f)
    (hA : BrauerRealisationInput (Ambient phi))
    (B : Subgroup N) (u t : N) (hu : orderOf u = 8) (ht : orderOf t = 3)
    (hut : Commute u t) (huB : u ∈ B) (htB : t ∈ B)
    (hphiu : phi u = u) (hphit : phi t = t)
    (Delta : Subgroup N) [IsMulCommutative Delta]
    (hcentralB : ∀ b ∈ B, ∀ d ∈ Delta, Commute b d)
    (hBdisjoint : B ⊓ Delta = ⊥)
    (hstable : ∀ d ∈ Delta, phi d ∈ Delta)
    (S : Subgroup N)
    [(E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S).Normal]
    (huS : u ∈ S) (htS : t ∈ S)
    (boundary : N →* C) (torus : T →* N) (connecting : T →* C)
    (hnaturality : boundary.comp torus = connecting)
    (honto : Function.Surjective connecting) (hcard : Nat.card C ∣ 3)
    (P : Sylow 3 T) (hSkernel : S = boundary.ker)
    (hDeltaModel : Delta = (P : Subgroup T).map torus)
    (hnoncomm : ¬ IsMulCommutative
      (E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S))
    (chi : Irr S) (hrestrict : ∀ s : S, rho.character (s : N) = chi s)
    (hchiField : chi.field = cyclotomicField 3)
    (jAut : Ambient phi →* MulAut S) (hjAut : Function.Injective jAut)
    (hconj : ∀ b s, SemidirectProduct.inl ((jAut b s : S) : N) =
      b * SemidirectProduct.inl (s : N) * b⁻¹)
    (gamma : MulAut S) (hdualS : ∀ s, chi (gamma s) = star (chi s))
    (hform : ∀ t : MulAut S, ∃ b : Ambient phi, t = jAut b ∨ t = jAut b * gamma)
    (piQ : Q →* S) (hpiQ : Function.Surjective piQ)
    (hkerQ : piQ.ker = Subgroup.center Q)
    (chiQ : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ q, chiQ.character q = chi (piQ q))
    (lift : Ambient phi →* MulAut Q) (hlift : ∀ b q, piQ (lift b q) = jAut b (piQ q))
    (hSub : ∀ H : Subgroup (Ambient phi), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chiQ.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chiQ.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ pair : CyclotomicMatchedPairRealization Q chiQ chiQ.automorphismStabilizer,
      pair.pair.alpha.field = cyclotomicField 24 ∧ pair.pair.alpha.degree = 1 := by
  obtain ⟨hxB,hfixed,_hidentity,hxorder,_line⟩ :=
    E6ZeroNeutralCyclicR55.two_generator_line
      (MonoidHom.id N) phi.toMonoidHom (MonoidHom.id N) B
      (by intro n hn; rfl) u t hu ht hut huB htB hphiu hphit
  let x := u * t
  have hxS : x ∈ S := S.mul_mem huS htS
  have hxp : Subgroup.zpowers x ≤ B := Subgroup.zpowers_le.mpr hxB
  have hdisjoint : Subgroup.zpowers x ⊓ Delta = ⊥ := by
    apply le_antisymm _ bot_le
    calc
      Subgroup.zpowers x ⊓ Delta ≤ B ⊓ Delta := inf_le_inf hxp le_rfl
      _ = ⊥ := hBdisjoint
  have hxorder' : orderOf x = 24 * 1 := by simpa only [mul_one] using hxorder
  simpa only [mul_one] using E6ZeroOrientedOddMatchedR57.from_original_odd_period
    phi beta hcomm rho hfield hinv hdualN f hodd horder hA
    1 (by decide) (by decide) x hxorder' hfixed
    Delta (fun d hd => hcentralB x hxB d hd) hdisjoint hstable S hxS
    boundary torus connecting hnaturality honto hcard P hSkernel hDeltaModel
    hnoncomm chi hrestrict hchiField jAut hjAut hconj gamma hdualS hform
    piQ hpiQ hkerQ chiQ hinflate lift hlift hSub hBB hBU

end Feit.E6ZeroOrientedRawOddMatchedR57
