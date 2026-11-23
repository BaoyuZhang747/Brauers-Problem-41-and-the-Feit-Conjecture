import Feit.CyclicCharacterStabilizerR12
import Feit.TrialityOriginalNormalizerPowerR51
import Mathlib.GroupTheory.Coset.Card

/-! The actual order-three character-stabilizer incidence in triality T4.
The input is divisibility of the SAME character's stabilizer. Series covariance
and disjointness give conjugacy; actual torus-normalizer transport and the
published subsystem-normalizer decomposition then give the q-power alternative.
No fixedness, conjugacy witness, parameterClass or order-three parameter is an
input. Geometric normalizer/series dictionaries remain internal original data.
-/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityA2StabilizerIncidenceR54
open CyclicCharacterStabilizerR12 SelectorStabilizerGeometryR2

/-- The unique order-three subgroup lies in the actual character stabilizer. -/
theorem fixed_of_three_dvd {S : Type} [Group S] [Finite S]
    (phi : MulAut S) (chi : Irr S) (f : ℕ)
    (horder : orderOf phi = 3 * f)
    (hthree : 3 ∣ Nat.card (stabilizer phi chi)) :
    Irr.automorphism (phi ^ f) chi = chi := by
  letI : Finite (MulAut S) :=
    Finite.of_injective (fun a : MulAut S => (a : S → S)) DFunLike.coe_injective
  let d := orderOf phi / Nat.card (stabilizer phi chi)
  have hdiv : Nat.card (stabilizer phi chi) ∣ orderOf phi := by
    simpa only [Nat.card_zpowers] using
      (Subgroup.card_subgroup_dvd_card (stabilizer phi chi))
  have hprod : d * Nat.card (stabilizer phi chi) = 3 * f :=
    (Nat.div_mul_cancel hdiv).trans horder
  obtain ⟨b, hb⟩ := hthree
  have hfb : f = d * b := by
    have h3eq : 3 * f = 3 * (d * b) := by
      calc
        3 * f = d * Nat.card (stabilizer phi chi) := hprod.symm
        _ = 3 * (d * b) := by rw [hb]; ac_rfl
    omega
  have hfix : phi ^ d ∈ automorphisms chi := (selected_data phi chi).2.2.2
  change phi ^ f ∈ automorphisms chi
  rw [hfb, pow_mul]
  exact (automorphisms chi).pow_mem hfix b

/-- Literal normalizer data on the original central torus. The correction
field is the usual connected-centralizer/maximal-torus conjugator transport,
uniform for all regular parameters. It does not assert a two-element orbit. -/
structure NormalizerData (D Z N : Type) [Group D] [Group Z] [Group N] where
  embedding : Z →* D
  faithful : Function.Injective embedding
  regular : Set Z
  action : N →* MulAut Z
  weylLevi : Subgroup N
  levi_fixed : ∀ w : weylLevi, ∀ z : Z, action w.val z = z
  word : N
  decomposition : ∀ n : N, ∃ w : weylLevi, ∃ k : ℤ, n = w.val * word ^ k
  inversion : ∀ z : Z, action word z = z⁻¹
  correction : ∀ z ∈ regular, ∀ z' ∈ regular, ∀ g : D,
    g * embedding z * g⁻¹ = embedding z' → ∃ n : N, action n z = z'

/-- The parameter class follows from actual stabilizer incidence and source
series/normalizer data, without an assumed normalizer orbit witness. -/
theorem parameter_class_from_actual_stabilizer
    {S D Z N T : Type} [Group S] [Finite S] [Group D] [Group Z] [Group N] [Group T]
    (phi : MulAut S) (chi : Irr S) (f q : ℕ)
    (horder : orderOf phi = 3 * f)
    (hthree : 3 ∣ Nat.card (stabilizer phi chi))
    (B : NormalizerData D Z N) (j : T →* Z) (hj : Function.Injective j) (t : T)
    (ht : j t ∈ B.regular) (htq : j (t ^ q) ∈ B.regular)
    (series : D → Set (Irr S))
    (hcov : ∀ u : T, ∀ psi ∈ series (B.embedding (j u)),
      Irr.automorphism (phi ^ f) psi ∈ series (B.embedding (j (u ^ q))))
    (hdisjoint : ∀ u v : D, ∀ psi : Irr S, psi ∈ series u → psi ∈ series v →
      ∃ g : D, g * u * g⁻¹ = v)
    (hchi : chi ∈ series (B.embedding (j t))) : t ^ q = t ∨ t ^ q = t⁻¹ := by
  have hfixed := fixed_of_three_dvd phi chi f horder hthree
  have hchiq := hcov t chi hchi
  rw [hfixed] at hchiq
  obtain ⟨g, hg⟩ := hdisjoint _ _ chi hchi hchiq
  obtain ⟨n, hn⟩ := B.correction (j t) ht (j (t ^ q)) htq g hg
  obtain ⟨w, k, hk⟩ := B.decomposition n
  have horbit : B.action (B.word ^ k) (j t) = j (t ^ q) := by
    rw [hk, map_mul, MulAut.mul_apply, B.levi_fixed] at hn
    exact hn
  exact TrialityOriginalNormalizerPowerR51.original_q_power_class
    B.action B.word j hj t q k (B.inversion (j t)) horbit

/-- The exact original torus period now yields order three for this same t. -/
theorem parameter_order_from_actual_stabilizer
    {S D Z N T : Type} [Group S] [Finite S] [Group D] [Group Z] [Group N] [Group T]
    (phi : MulAut S) (chi : Irr S) (f q : ℕ)
    (horder : orderOf phi = 3 * f)
    (hthree : 3 ∣ Nat.card (stabilizer phi chi))
    (B : NormalizerData D Z N) (j : T →* Z) (hj : Function.Injective j) (t : T)
    (ht : j t ∈ B.regular) (htq : j (t ^ q) ∈ B.regular)
    (series : D → Set (Irr S))
    (hcov : ∀ u : T, ∀ psi ∈ series (B.embedding (j u)),
      Irr.automorphism (phi ^ f) psi ∈ series (B.embedding (j (u ^ q))))
    (hdisjoint : ∀ u v : D, ∀ psi : Irr S, psi ∈ series u → psi ∈ series v →
      ∃ g : D, g * u * g⁻¹ = v)
    (hchi : chi ∈ series (B.embedding (j t)))
    (sign : ℤ) (hsign : sign = 1 ∨ sign = -1) (hne : t ≠ 1)
    (hperiod : t ^ ((q : ℤ)^2 + sign * q + 1) = 1) :
    orderOf t = 3 ∧ t ^ (q : ℤ) = t ^ sign := by
  have hc := parameter_class_from_actual_stabilizer phi chi f q horder hthree
    B j hj t ht htq series hcov hdisjoint hchi
  exact TrialityA2OriginalParameterR49.original_parameter_order_three
    (q : ℤ) sign hsign t hne hperiod (by simpa only [zpow_natCast] using hc)

end Feit.TrialityA2StabilizerIncidenceR54
