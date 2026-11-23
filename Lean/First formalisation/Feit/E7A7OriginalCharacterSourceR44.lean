import Feit.B3OriginalJordanTwistR44
import Feit.E7IsolatedJordanTransportR36

/-! The two character-action paragraphs of the original A7 family.
The same lifted parameter, rational inverter, scalar defect and canonical
Jordan family determine the quotient Galois twist. The actual type-A
uniform formula (including its unitary shift) determines the field label.
Restriction to the same derived subgroup kills both quotient lines and
gives the rational, field-stable diagonal pair needed by the original E7
pair theorem. No rational-pair or field-stability conclusion is an input.
The actual Clifford restriction, full rational-centralizer uniform source,
rational transporter/Weyl identification and shifted-row compatibility
remain precise source bindings; this alone is not the 44+44 census. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.E7A7OriginalCharacterSourceR44
open B3OriginalJordanTwistR44

variable {C D H U W I V N : Type*}
  [CommGroup C] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W] [Fintype W] [Group N] [Finite N]
  (iota : C →* D) (sigma : MulAut C) (F : MulAut D)
  (hcentral : ∀ c d, Commute (iota c) d)
  (tau eps : C) (heps : eps ^ 2 = 1) (htau : sigma tau = eps * tau)
  (y inverter : D) (hy4 : y ^ 4 = 1)
  (hinverter : inverter * y ^ 3 * inverter⁻¹ = y) (hinverterF : F inverter = inverter)
  (M : Subgroup H) [M.Normal]
  (J : JordanSource (U := U) (W := W) (I := I) iota sigma F (iota tau * y) M)

variable (fieldH : MulAut H) (fieldLabel : Equiv.Perm I)
  (p : ℕ) (hp : Odd p)
  (hfieldCharacter : ∀ i h, J.character (iota tau * y) i (fieldH h) =
    J.character ((iota tau * y) ^ p) (fieldLabel i) h)
  (cover : V → U)
  (hres : Function.Injective (fun i => fun v => J.unipotent i (cover v)))
  (weylCharacter : I → Irr W) (R : W → V → ℂ) (scale : I → ℂ) (shift : W)
  (hformula : ∀ i v, J.unipotent i (cover v) =
    scale i * ∑ w : W, weylCharacter i (w * shift) * R w v)
  (fieldV : V → V) (weyl : W) (hshift : Commute weyl shift)
  (hfieldUnipotent : ∀ i v, J.unipotent (fieldLabel i) (cover v) =
    J.unipotent i (cover (fieldV v)))
  (hfieldR : ∀ w v, R w (fieldV v) = R (weyl * w * weyl⁻¹) v)

include hres hformula hshift hfieldUnipotent hfieldR in
theorem field_label_fixed (i : I) : fieldLabel i = i :=
  E7IsolatedJordanTransportR36.uniform_label_fixed J.unipotent cover hres
    weylCharacter R scale shift hformula fieldLabel fieldV weyl hshift
    hfieldUnipotent hfieldR i

include hcentral heps htau hy4 hinverter hinverterF hp hfieldCharacter
  hres hformula hshift hfieldUnipotent hfieldR in
/-- The original odd prime field action gives a quotient twist of the SAME
regular character, including the shifted unitary row. -/
theorem field_quotient_twist (i : I) :
    ∃ nu : H ⧸ M →* ℂˣ, ∀ h : H,
      J.character (iota tau * y) i (fieldH h) =
        (nu (QuotientGroup.mk' M h) : ℂ) * J.character (iota tau * y) i h := by
  obtain ⟨k, hk⟩ := hp
  have hp' : p = 2 * k + 1 := by omega
  obtain ⟨c, hc, g, hg, hpower⟩ :=
    B3CentralScalarPowersR44.order_four_power iota hcentral sigma F
      tau eps heps htau y inverter hy4 hinverter hinverterF k
  have hlabel := field_label_fixed iota sigma F tau y M J fieldLabel
    cover hres weylCharacter R scale shift hformula fieldV weyl hshift
    hfieldUnipotent hfieldR i
  have hconj := conjugation_label_fixed iota sigma F (iota tau * y) M J
    k g hg ⟨c, hc, hpower⟩ i
  have hcent := central_label_fixed iota sigma F (iota tau * y) M J c hc i
  have hchar := J.conjugation_character ((iota tau * y) ^ (2 * k + 1)) g hg i
  rw [hpower, hconj] at hchar
  refine ⟨J.quotientLine c hc, ?_⟩
  intro h
  rw [hfieldCharacter, hlabel, hp', ← hchar]
  simpa only [hcent] using J.central_character c hc i h

include hcentral heps htau hy4 hinverter hinverterF in
/-- Coefficient conjugacy uses the original order-four lift and its rational
inverter, with the same scalar defect in either rational form. -/
theorem coefficient_quotient_twist (i : I) :
    ∀ gamma : Gamma, ∃ nu : H ⧸ M →* ℂˣ, ∀ h : H,
      (gamma ((J.character (iota tau * y) i).closureValue h) : ℂ) =
        (nu (QuotientGroup.mk' M h) : ℂ) * J.character (iota tau * y) i h :=
  order_four_twist (iota := iota) (sigma := sigma) (F := F) (M := M)
    (hcentral := hcentral) (tau := tau) (delta := eps) (hdelta := heps) (htau := htau)
    y inverter hy4 hinverter hinverterF J i

variable (rho : OrdinaryIrreducibleCharacter N) (phi delta : MulAut N)
  (embedding : N ≃* M) (label : I)
  (hrestriction : ∀ n : N, J.character (iota tau * y) label (embedding n : H) =
    rho.character n + rho.character (delta n))
  (hfieldEmbedding : ∀ n : N, fieldH (embedding n : H) = (embedding (phi n) : H))

include hcentral heps htau hy4 hinverter hinverterF hrestriction in
theorem rational_pair : ∀ n : N, ∃ r : ℚ,
    rho.character n + rho.character (delta n) = (r : ℂ) := by
  let chi : Irr M := Irr.ofOrdinary (rho.pullbackOfEquiv embedding.symm)
  let psi : Irr M := Irr.ofOrdinary (rho.pullbackOfEquiv (embedding.symm.trans delta))
  have hrestrict : ∀ n : M, J.character (iota tau * y) label (n : H) = chi n + psi n := by
    intro n
    change J.character (iota tau * y) label (n : H) =
      rho.character (embedding.symm n) + rho.character (delta (embedding.symm n))
    simpa only [embedding.apply_symm_apply] using hrestriction (embedding.symm n)
  have hr := B3CentralTwistPairR44.rational_pair_sum M
    (J.character (iota tau * y) label) chi psi hrestrict
    (coefficient_quotient_twist iota sigma F hcentral tau eps heps htau
      y inverter hy4 hinverter hinverterF M J label)
  intro n
  obtain ⟨r, hv⟩ := hr (embedding n)
  refine ⟨r, ?_⟩
  change rho.character (embedding.symm (embedding n)) +
    rho.character (delta (embedding.symm (embedding n))) = (r : ℂ) at hv
  simpa only [embedding.symm_apply_apply] using hv

include hcentral heps htau hy4 hinverter hinverterF hp hfieldCharacter
  hres hformula hshift hfieldUnipotent hfieldR hrestriction hfieldEmbedding in
theorem field_pair : ∀ n : N,
    rho.character (phi n) + rho.character (delta (phi n)) =
      rho.character n + rho.character (delta n) := by
  obtain ⟨nu, hnu⟩ := field_quotient_twist iota sigma F hcentral tau eps heps htau
    y inverter hy4 hinverter hinverterF M J fieldH fieldLabel p hp hfieldCharacter
    cover hres weylCharacter R scale shift hformula fieldV weyl hshift
    hfieldUnipotent hfieldR label
  intro n
  have he := hnu (embedding n : H)
  have hquot : QuotientGroup.mk' M (embedding n : H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (embedding n).property
  rw [hfieldEmbedding, hrestriction, hrestriction, hquot, map_one, Units.val_one, one_mul] at he
  exact he

end Feit.E7A7OriginalCharacterSourceR44
