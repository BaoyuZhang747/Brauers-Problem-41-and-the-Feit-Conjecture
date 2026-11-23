import Feit.B3CentralScalarPowersR44

/-! Canonical Jordan covariance for the original GSpin diagonal pair.
All three label operators remain explicit. Rationality fixes the coefficient
label; injectivity of the actual full unipotent uniform PROJECTION fixes
the rational-conjugation and central labels. No full-character type-A
uniform formula is asserted for symplectic or orthogonal unipotents.
The quotient lines are on the literal H/M, so restriction kills them.
The exact GM uniform-projection and canonical SV source applications remain
explicit. Identifying each rational transporter with the displayed Weyl
conjugator on this SAME rational centralizer is an original binding obligation,
not an automatic consequence of generic Jordan covariance.
The original scalar-power geometry supplies the needed conjugacy, rather
than a desired character twist or rational-pair conclusion. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3OriginalJordanTwistR44
open scoped BigOperators

abbrev Gamma := cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure

variable {C D H U W I : Type*} [CommGroup C] [Group D]
  [Group H] [Finite H] [Group U] [Finite U] [Group W]

/-- A source dictionary on one actual rational centralizer family.
Projection covariance uses the actual Weyl conjugator for each admissible
rational transporter; it does not assert globally fixed Jordan labels. -/
structure JordanSource (iota : C →* D) (sigma : MulAut C) (F : MulAut D)
    (s : D) (M : Subgroup H) [M.Normal] where
  character : D → I → Irr H
  coefficientLabel : Gamma → Equiv.Perm I
  conjugationLabel : D → D → Equiv.Perm I
  centralLabel : C → Equiv.Perm I
  oddExponent : Gamma → ℕ
  power_character : ∀ gamma i x,
    (gamma ((character s i).closureValue x) : ℂ) =
      character (s ^ (2 * oddExponent gamma + 1)) (coefficientLabel gamma i) x
  conjugation_character : ∀ t g, F g = g → ∀ i,
    character (g * t * g⁻¹) (conjugationLabel t g i) = character t i
  quotientLine : ∀ c : C, sigma c = c → H ⧸ M →* ℂˣ
  central_character : ∀ c (hc : sigma c = c) i x,
    character (iota c * s) (centralLabel c i) x =
      (quotientLine c hc (QuotientGroup.mk' M x) : ℂ) * character s i x
  unipotent : I → Irr U
  unipotent_injective : Function.Injective unipotent
  unipotent_rational : ∀ i u, ∃ r : ℚ, unipotent i u = (r : ℂ)
  coefficient_unipotent : ∀ gamma i u,
    unipotent (coefficientLabel gamma i) u =
      (gamma ((unipotent i).closureValue u) : ℂ)
  deligneLusztig : W → U → ℂ
  projection : I → W → ℂ
  projection_eq : ∀ i w, projection i w =
    letI : Fintype U := Fintype.ofFinite U
    (Nat.card U : ℂ)⁻¹ * ∑ u : U, unipotent i u * star (deligneLusztig w u)
  projection_injective : Function.Injective projection
  projection_class : ∀ i w v, projection i (v * w * v⁻¹) = projection i w
  weylConjugator : ℕ → D → W
  conjugation_projection : ∀ m g, F g = g →
    (∃ c : C, sigma c = c ∧ g * s ^ (2 * m + 1) * g⁻¹ = iota c * s) →
    ∀ i w, projection (conjugationLabel (s ^ (2 * m + 1)) g i) w =
      projection i (weylConjugator m g * w * (weylConjugator m g)⁻¹)
  central_projection : ∀ c : C, sigma c = c → ∀ i w,
    projection (centralLabel c i) w = projection i w

variable (iota : C →* D) (sigma : MulAut C) (F : MulAut D) (s : D)
  (M : Subgroup H) [M.Normal] (J : JordanSource (U := U) (W := W) (I := I)
    iota sigma F s M)

theorem coefficient_label_fixed (gamma : Gamma) (i : I) :
    J.coefficientLabel gamma i = i := by
  apply J.unipotent_injective
  apply Irr.ext
  intro u
  obtain ⟨r, hr⟩ := J.unipotent_rational i u
  have hv : (J.unipotent i).closureValue u = algebraMap ℚ cyclotomicClosure r := by
    apply Subtype.ext
    simpa using hr
  rw [J.coefficient_unipotent, hv]
  simpa using hr.symm

theorem conjugation_label_fixed (m : ℕ) (g : D) (hg : F g = g)
    (hcompatible : ∃ c : C, sigma c = c ∧
      g * s ^ (2 * m + 1) * g⁻¹ = iota c * s) (i : I) :
    J.conjugationLabel (s ^ (2 * m + 1)) g i = i := by
  apply J.projection_injective
  funext w
  exact (J.conjugation_projection m g hg hcompatible i w).trans
    (J.projection_class i w (J.weylConjugator m g))

theorem central_label_fixed (c : C) (hc : sigma c = c) (i : I) :
    J.centralLabel c i = i := by
  apply J.projection_injective
  funext w
  exact J.central_projection c hc i w

/-- Canonical covariance and the original rational power conjugacy give
the actual quotient twist of the SAME chosen Jordan character. -/
theorem quotient_twist_of_power_conjugacy
    (hpower : ∀ m : ℕ, ∃ c : C, sigma c = c ∧
      ∃ g : D, F g = g ∧ g * s ^ (2 * m + 1) * g⁻¹ = iota c * s)
    (i : I) :
    ∀ gamma : Gamma, ∃ nu : H ⧸ M →* ℂˣ, ∀ x : H,
      (gamma ((J.character s i).closureValue x) : ℂ) =
        (nu (QuotientGroup.mk' M x) : ℂ) * J.character s i x := by
  intro gamma
  obtain ⟨c, hc, g, hg, hp⟩ := hpower (J.oddExponent gamma)
  have hcoeff := coefficient_label_fixed iota sigma F s M J gamma i
  have hconj := conjugation_label_fixed iota sigma F s M J
    (J.oddExponent gamma) g hg ⟨c, hc, hp⟩ i
  have hcent := central_label_fixed iota sigma F s M J c hc i
  refine ⟨J.quotientLine c hc, ?_⟩
  intro x
  have hchar := congrArg (fun chi : Irr H => chi x)
    (J.conjugation_character (s ^ (2 * J.oddExponent gamma + 1)) g hg i)
  rw [hp, hconj] at hchar
  calc
    (gamma ((J.character s i).closureValue x) : ℂ) =
        J.character (s ^ (2 * J.oddExponent gamma + 1)) i x := by
      rw [J.power_character, hcoeff]
    _ = J.character (iota c * s) i x := hchar.symm
    _ = (J.quotientLine c hc (QuotientGroup.mk' M x) : ℂ) * J.character s i x := by
      simpa only [hcent] using J.central_character c hc i x

variable (hcentral : ∀ c d, Commute (iota c) d)
  (tau delta : C) (hdelta : delta ^ 2 = 1) (htau : sigma tau = delta * tau)

include hcentral hdelta htau in
/-- Involution and central-square representatives use the identity rational
conjugator; the scalar is derived by the retained original calculation. -/
theorem central_square_twist (y : D) (eps : C) (heps : sigma eps = eps)
    (hy : y ^ 2 = iota eps)
    (J : JordanSource (U := U) (W := W) (I := I) iota sigma F (iota tau * y) M)
    (i : I) :
    ∀ gamma : Gamma, ∃ nu : H ⧸ M →* ℂˣ, ∀ x : H,
      (gamma ((J.character (iota tau * y) i).closureValue x) : ℂ) =
        (nu (QuotientGroup.mk' M x) : ℂ) * J.character (iota tau * y) i x := by
  apply quotient_twist_of_power_conjugacy iota sigma F (iota tau * y) M J ?_ i
  intro m
  obtain ⟨c, hc, hp⟩ := B3CentralScalarPowersR44.central_square_power
    iota hcentral sigma tau delta hdelta htau y eps heps hy m
  exact ⟨c, hc, 1, map_one F, by simpa only [one_mul, inv_one, mul_one] using hp⟩

include hcentral hdelta htau in
/-- The noncentral order-four representative uses its actual rational
cubic inverter. No power-conjugacy or character-twist premise is supplied. -/
theorem order_four_twist (y r : D) (hy4 : y ^ 4 = 1)
    (hr : r * y ^ 3 * r⁻¹ = y) (hrF : F r = r)
    (J : JordanSource (U := U) (W := W) (I := I) iota sigma F (iota tau * y) M)
    (i : I) :
    ∀ gamma : Gamma, ∃ nu : H ⧸ M →* ℂˣ, ∀ x : H,
      (gamma ((J.character (iota tau * y) i).closureValue x) : ℂ) =
        (nu (QuotientGroup.mk' M x) : ℂ) * J.character (iota tau * y) i x := by
  apply quotient_twist_of_power_conjugacy iota sigma F (iota tau * y) M J ?_ i
  intro m
  exact B3CentralScalarPowersR44.order_four_power
    iota hcentral sigma F tau delta hdelta htau y r hy4 hr hrF m

end Feit.B3OriginalJordanTwistR44
