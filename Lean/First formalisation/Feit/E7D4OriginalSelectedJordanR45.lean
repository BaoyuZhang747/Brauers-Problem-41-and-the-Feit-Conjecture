import Feit.E7D4OriginalSeriesCensusR45
import Feit.B3CentralScalarPowersR44

/-! One original Jordan family for D4 component counting and Galois powers.
Projection covariance is requested only for the displayed selected power
transporters. The nonidentity component has its own actual label action.
No global inner-Weyl transporter premise is imposed, and no separate GM/SV
label choices are identified by assumption. Precise source applicability
for this single character family remains explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7D4OriginalSelectedJordanR45
open scoped BigOperators
open E7D4OriginalSeriesCensusR45 EndomorphismFixedPeriodR11
abbrev Gamma := cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure
variable {C D H U W I : Type*} [CommGroup C] [Group D]
  [Group H] [Finite H] [Group U] [Finite U] [Group W]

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

theorem central_label_fixed (c : C) (hc : sigma c = c) (i : I) :
    J.centralLabel c i = i := by
  apply J.projection_injective
  funext w
  exact J.central_projection c hc i w


/-- Only this literal power transporter is used here; no statement about
every transporter or the nontrivial component is smuggled into the source. -/
theorem selected_label_fixed (m : ℕ) (g : D) (w0 : W)
    (hprojection : ∀ i w,
      J.projection (J.conjugationLabel (s ^ (2 * m + 1)) g i) w =
        J.projection i (w0 * w * w0⁻¹)) (i : I) :
    J.conjugationLabel (s ^ (2 * m + 1)) g i = i := by
  apply J.projection_injective
  funext w
  exact (hprojection i w).trans (J.projection_class i w w0)

theorem coefficient_twist_at_selected_power (gamma : Gamma)
    (c : C) (hc : sigma c = c) (g : D) (hg : F g = g)
    (hpower : g * s ^ (2 * J.oddExponent gamma + 1) * g⁻¹ = iota c * s)
    (w0 : W)
    (hprojection : ∀ i w,
      J.projection (J.conjugationLabel (s ^ (2 * J.oddExponent gamma + 1)) g i) w =
        J.projection i (w0 * w * w0⁻¹)) (i : I) (x : H) :
    (gamma ((J.character s i).closureValue x) : ℂ) =
      (J.quotientLine c hc (QuotientGroup.mk' M x) : ℂ) * J.character s i x := by
  have hcoeff := coefficient_label_fixed iota sigma F s M J gamma i
  have hconj := selected_label_fixed iota sigma F s M J (J.oddExponent gamma) g w0 hprojection i
  have hcent := central_label_fixed iota sigma F s M J c hc i
  have hchar := congrArg (fun chi : Irr H => chi x)
    (J.conjugation_character (s ^ (2 * J.oddExponent gamma + 1)) g hg i)
  rw [hpower, hconj] at hchar
  calc
    (gamma ((J.character s i).closureValue x) : ℂ) =
        J.character (s ^ (2 * J.oddExponent gamma + 1)) i x := by
      rw [J.power_character, hcoeff]
    _ = J.character (iota c * s) i x := hchar.symm
    _ = (J.quotientLine c hc (QuotientGroup.mk' M x) : ℂ) * J.character s i x := by
      simpa only [hcent] using J.central_character c hc i x

/-- The actual component may act nontrivially on the labels. -/
theorem component_label (nw : D) (tau : I → I)
    (hprojection : ∀ i w,
      J.projection (J.conjugationLabel s nw i) w = J.projection (tau i) w) (i : I) :
    J.conjugationLabel s nw i = tau i := by
  apply J.projection_injective
  funext w
  exact hprojection i w

def selectedInverter (r : D) (m : ℕ) : D := if Even m then 1 else r

variable (hcentral : ∀ c d, Commute (iota c) d)
  (t eps : C) (heps : eps ^ 2 = 1) (ht : sigma t = eps * t)

include hcentral in
theorem selected_power (y r : D) (hy4 : y ^ 4 = 1)
    (hr : r * y ^ 3 * r⁻¹ = y) (m : ℕ) :
    selectedInverter r m * (iota t * y) ^ (2 * m + 1) * (selectedInverter r m)⁻¹ =
      iota (t ^ (2 * m)) * (iota t * y) := by
  apply B3CentralScalarPowersR44.conjugate_lift_odd_power iota hcentral t y
  rcases Nat.even_or_odd m with hm | hm
  · obtain ⟨n, hn⟩ := hm
    have he : Even m := ⟨n, hn⟩
    rw [selectedInverter, if_pos he]
    simp only [one_mul, inv_one, mul_one]
    rw [show 2 * m + 1 = 4 * n + 1 by omega, pow_add, pow_mul, hy4,
      one_pow, pow_one, one_mul]
  · have he : ¬ Even m := Nat.not_even_iff_odd.mpr hm
    obtain ⟨n, hn⟩ := hm
    rw [selectedInverter, if_neg he]
    have hpow : y ^ (2 * m + 1) = y ^ 3 := by
      rw [show 2 * m + 1 = 4 * n + 3 by omega, pow_add, pow_mul, hy4,
        one_pow, one_mul]
    simpa only [hpow] using hr

include hcentral heps ht in
theorem original_order_four_twist (y r : D) (hy4 : y ^ 4 = 1)
    (hr : r * y ^ 3 * r⁻¹ = y) (hrF : F r = r)
    (J : JordanSource (U := U) (W := W) (I := I) iota sigma F (iota t * y) M)
    (weyl : ℕ → W)
    (hprojection : ∀ m i w,
      J.projection (J.conjugationLabel ((iota t * y) ^ (2 * m + 1)) (selectedInverter r m) i) w =
        J.projection i (weyl m * w * (weyl m)⁻¹)) (i : I) :
    ∀ gamma : Gamma, ∃ nu : H ⧸ M →* ℂˣ, ∀ x : H,
      (gamma ((J.character (iota t * y) i).closureValue x) : ℂ) =
        (nu (QuotientGroup.mk' M x) : ℂ) * J.character (iota t * y) i x := by
  intro gamma
  let m := J.oddExponent gamma
  have hc := B3CentralScalarPowersR44.even_scalar_fixed sigma t eps heps ht m
  have hg : F (selectedInverter r m) = selectedInverter r m := by
    by_cases hm : Even m
    · simp only [selectedInverter, if_pos hm, map_one]
    · simpa only [selectedInverter, if_neg hm] using hrF
  refine ⟨J.quotientLine (t ^ (2 * m)) hc, ?_⟩
  intro x
  exact coefficient_twist_at_selected_power iota sigma F (iota t * y) M J gamma
    (t ^ (2 * m)) hc (selectedInverter r m) hg
    (selected_power iota hcentral t y r hy4 hr m) (weyl m) (hprojection m) i x

section Component
variable {K D0 U0 W0 I0 : Type} {H0 : Type}
  [Field K] [Group D0] [Group H0] [Finite H0]
  [Group U0] [Finite U0] [Group W0]

/-- The SAME Jordan family supplies the precise component-counting source.
The count and the Galois route therefore cannot silently use different maps. -/
def originalComponentSource
    (iota : Kˣ →* D0) (sigma : MulAut Kˣ) (F : MulAut D0) (s : D0)
    (M : Subgroup H0) [M.Normal] [IsCyclic (H0 ⧸ M)]
    (J : JordanSource (U := U0) (W := W0) (I := I0) iota sigma F s M)
    (tau : I0 → I0) (hJ : Function.Injective (J.character s))
    (hminus : sigma (-1) = -1)
    (lineEquiv : fixed sigma.toMonoidHom 1 ≃* (H0 ⧸ M →* ℂˣ))
    (hline : ∀ c : fixed sigma.toMonoidHom 1, J.quotientLine c.val c.property = lineEquiv c)
    (norm : D0 →* Kˣ) (hnorm : ∀ c, norm (iota c) = c ^ 2)
    (hclass : ∀ c : fixed sigma.toMonoidHom 1, ∀ i j : I0,
      (J.character s i).twist ((lineEquiv c).comp (QuotientGroup.mk' M)) =
        J.character s j → ∃ g : D0, g * (iota c.val * s) * g⁻¹ = s)
    (nw : D0) (hnw : F nw = nw) (hswap : nw * s * nw⁻¹ = iota (-1) * s)
    (hcomponent : ∀ i w,
      J.projection (J.conjugationLabel s nw i) w = J.projection (tau i) w)
    (hodd : (-1 : K) ≠ 1) (EN : Set (Irr M))
    (hocc : ∀ i rho, Irr.LiesAbove M.subtype rho (J.character s i) → rho ∈ EN)
    (hcover : ∀ rho ∈ EN, ∃ i, Irr.LiesAbove M.subtype rho (J.character s i)) :
    ComponentSource I0 tau where
  K := K
  D := D0
  H := H0
  iota := iota
  sigma := sigma
  F := F
  s := s
  M := M
  character := J.character
  hJ := hJ
  hminus := hminus
  lineEquiv := lineEquiv
  norm := norm
  hnorm := hnorm
  hclass := hclass
  nw := nw
  hnw := hnw
  hswap := hswap
  hconjugation := by
    intro hfixed i
    have h := J.conjugation_character s nw hfixed i
    rw [component_label iota sigma F s M J nw tau hcomponent i] at h
    exact h
  hcentral := by
    intro i h
    have hv := J.central_character (-1) hminus i h
    rw [central_label_fixed iota sigma F s M J (-1) hminus i] at hv
    have hl := hline (E7A7OriginalSelfTwistsR44.minus sigma hminus)
    change J.quotientLine (-1) hminus = lineEquiv (E7A7OriginalSelfTwistsR44.minus sigma hminus) at hl
    simpa only [hl] using hv
  hodd := hodd
  EN := EN
  hocc := hocc
  hcover := hcover

end Component
end Feit.E7D4OriginalSelectedJordanR45
