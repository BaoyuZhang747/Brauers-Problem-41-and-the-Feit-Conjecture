import Feit.E7ToralOriginalProductTraceR54
import Feit.E7ToralRawCarrierFromLangR54

/-! Construct the original product-line carrier family from the same matrix
factors inside the actual commutative Lang group. No proper carrier subgroup,
line, centralizer containment, scalar trace or family of lifts is an input.
The concrete E7 geometric and field coordinates remain internal application
data; this module does not assert the exhaustive family source condition. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OriginalProductCarrierFamilyR54
open E7OriginalProductLineR38 E7ToralRawCarrierR54
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3

private theorem commute_product
    {A F L : Type} [Group A] [Field F] [Field L] [Algebra F L]
    (N : Subgroup A)
    (iota : Matrix.SpecialLinearGroup MatrixSignQuotient.I F →* N)
    (basis : Module.Basis (Fin 2) F L) (c : Lˣ) (g : A)
    (hZ : ∀ z : Subgroup.center N, Commute g ((z : N) : A))
    (hD : Commute g ((iota (FiniteFieldMatrixCarrier.torus basis c) : N) : A))
    (hU : Commute g ((iota (FiniteFieldMatrixCarrier.unipotent basis) : N) : A))
    (x : Subgroup.center N × Factors (F := F) c) :
    Commute g ((centralProduct iota basis c x : N) : A) := by
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp x.2.1.property
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp x.2.2.property
  have hx : x = (x.1, torusGenerator c ^ r, unipotentGenerator (F := F) ^ s) :=
    Prod.ext rfl (Prod.ext (Subtype.ext hr.symm) (Subtype.ext hs.symm))
  rw [hx, centralProduct_powers]
  change Commute g (N.subtype ((x.1 : N) *
    (iota (FiniteFieldMatrixCarrier.torus basis c) ^ r *
      iota (FiniteFieldMatrixCarrier.unipotent basis) ^ s)))
  simpa only [Commute, SemiconjBy, map_mul, map_zpow, Subgroup.subtype_apply] using
    ((hZ x.1).mul_right ((hD.zpow_right r).mul_right (hU.zpow_right s))).eq

theorem exists_original_family_with_trace
    {A F L T : Type} [Group A] [Finite A]
    [Field F] [Field L] [Algebra F L] [CommGroup T]
    (N : Subgroup A) [N.Normal] (theta : OrdinaryIrreducibleCharacter N)
    (iota : Matrix.SpecialLinearGroup MatrixSignQuotient.I F →* N)
    (basis : Module.Basis (Fin 2) F L)
    (hker : iota.ker = MatrixSignQuotient.signs F) (h2 : (2 : F) ≠ 0)
    (hnoncomm : ¬ IsMulCommutative N)
    (hcenter2 : ∀ z : Subgroup.center N, z ^ 2 = 1)
    (hCN : Subgroup.centralizer (N : Set A) ≤ N)
    (c : Lˣ) (B p : ℕ) [CharP F p] (hc : orderOf c = B)
    (hB : 0 < B) (hp : 0 < p) (hcoprime : B.Coprime p)
    (zetaB zetap : ℂˣ) (hzetaB : IsPrimitiveRoot (zetaB : ℂ) B)
    (hzetap : IsPrimitiveRoot (zetap : ℂ) p)
    (phi : A) (n m : ℕ) (z : cyclotomicClosureˣ)
    (hphase : (zetaB : ℂ) * (zetap : ℂ) = (z : ℂ) ^ n)
    (psi : MulAut T)
    (hLang : ∀ t : T, ∃ b : T, b⁻¹ * (psi ^ (n * m)) b = t)
    (torusMap : fixedTorus psi (n * m) →* A)
    (hF : ∀ t, phi * torusMap t =
      torusMap (torusAutomorphism psi (n * m) t) * phi)
    (hTN : ∀ t, torusMap t ∈ N)
    (hphiZ : ∀ z : Subgroup.center N, Commute phi ((z : N) : A))
    (hperiod : phi ^ (n * m) = 1)
    (dT uT : fixedTorus psi (n * m))
    (hdT : torusAutomorphism psi (n * m) dT = dT)
    (huT : torusAutomorphism psi (n * m) uT = uT)
    (hdMap : torusMap dT = ((iota (FiniteFieldMatrixCarrier.torus basis c) : N) : A))
    (huMap : torusMap uT = ((iota (FiniteFieldMatrixCarrier.unipotent basis) : N) : A)) :
    ∃ family : ∀ j : Fin n, RawCarrier N phi n m (cyclotomicField (B * p)) z j,
      ∀ (j : Fin n) (d : Subgroup.centralizer (N : Set A)),
        theta.character ⟨d, (family j).proper.le ((family j).centralizer_le d.property)⟩ =
          theta.character 1 *
            ((family j).beta ⟨d, (family j).centralizer_le d.property⟩ : ℂ) := by
  obtain ⟨M, hMN, hcentral, e, beta, he, heZ, heD, heU, hfield, htrace⟩ :=
    E7ToralOriginalProductTraceR54.exists_original_product_with_trace
      N theta iota basis hker h2 hnoncomm hcenter2 hCN c B p hc hB hp hcoprime
      zetaB zetap hzetaB hzetap
  let xd : Subgroup.center N × Factors (F := F) c := (1, torusGenerator c, 1)
  let xu : Subgroup.center N × Factors (F := F) c :=
    (1, 1, unipotentGenerator (F := F))
  let central : M := e (xd * xu)
  have hbeta : (beta central : ℂ) = (z : ℂ) ^ n := by
    change (beta (e (xd * xu)) : ℂ) = _
    rw [map_mul, map_mul]
    change (beta (e (1, torusGenerator c, 1)) : ℂ) *
      (beta (e (1, 1, unipotentGenerator (F := F))) : ℂ) = _
    rw [heD, heU]
    exact hphase
  have hcentralVal : (central : A) =
      ((iota (FiniteFieldMatrixCarrier.torus basis c) : N) : A) *
      ((iota (FiniteFieldMatrixCarrier.unipotent basis) : N) : A) := by
    change (e (xd * xu) : A) = _
    rw [he]
    have hh := congrArg N.subtype (centralProduct_powers iota basis c 1 1 1)
    simpa only [xd, xu, Prod.mk_mul_mk, one_mul, mul_one, zpow_one,
      Subgroup.coe_one, map_mul, Subgroup.subtype_apply] using hh
  have hTM (t : fixedTorus psi (n * m)) :
      torusMap t ∈ Subgroup.centralizer (M : Set A) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    obtain ⟨x, hx⟩ := e.surjective ⟨a, ha⟩
    have hax : a = ((centralProduct iota basis c x : N) : A) :=
      (congrArg (fun y : M => (y : A)) hx).symm.trans (he x)
    rw [hax]
    have hz (z0 : Subgroup.center N) : Commute (torusMap t) ((z0 : N) : A) := by
      exact congrArg N.subtype (Subgroup.mem_center_iff.mp z0.property ⟨torusMap t, hTN t⟩)
    have hd : Commute (torusMap t) ((iota (FiniteFieldMatrixCarrier.torus basis c) : N) : A) := by
      rw [← hdMap]
      exact (Commute.all t dT).map torusMap
    have hu : Commute (torusMap t) ((iota (FiniteFieldMatrixCarrier.unipotent basis) : N) : A) := by
      rw [← huMap]
      exact (Commute.all t uT).map torusMap
    exact (commute_product N iota basis c (torusMap t) hz hd hu x).eq.symm
  have hphiM : phi ∈ Subgroup.centralizer (M : Set A) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro a ha
    obtain ⟨x, hx⟩ := e.surjective ⟨a, ha⟩
    have hax : a = ((centralProduct iota basis c x : N) : A) :=
      (congrArg (fun y : M => (y : A)) hx).symm.trans (he x)
    rw [hax]
    have hd : Commute phi ((iota (FiniteFieldMatrixCarrier.torus basis c) : N) : A) := by
      simpa only [Commute, SemiconjBy, hdT, hdMap] using hF dT
    have hu : Commute phi ((iota (FiniteFieldMatrixCarrier.unipotent basis) : N) : A) := by
      simpa only [Commute, SemiconjBy, huT, huMap] using hF uT
    exact (commute_product N iota basis c phi hphiZ hd hu x).eq.symm
  have hdu : torusAutomorphism psi (n * m) (dT * uT) = dT * uT := by
    rw [map_mul, hdT, huT]
  have hduMap : torusMap (dT * uT) = (central : A) := by
    rw [map_mul, hdMap, huMap, hcentralVal]
  let family (j : Fin n) := E7ToralRawCarrierFromLangR54.rawFamily
    N phi n m (cyclotomicField (B * p)) z M hMN beta hfield central hbeta hcentral
    psi hLang torusMap hF hTN hTM hphiM hperiod (dT * uT) hdu hduMap j
  refine ⟨family, ?_⟩
  intro j d
  exact htrace d

end Feit.E7OriginalProductCarrierFamilyR54
