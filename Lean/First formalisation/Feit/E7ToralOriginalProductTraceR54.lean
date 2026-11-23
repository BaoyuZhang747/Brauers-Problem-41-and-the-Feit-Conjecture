import Feit.E7OriginalProductLineR38
import Feit.FiniteCyclicCentralCharacter

/-! Populate the actual carrier subgroup and line from the retained E7
matrix product construction, using the prescribed normal character's own
central character. The ambient centralizer inclusion comes from actual
field outerness. No lower subgroup, line, scalar agreement or matched pair
is an input. All matrix/root/finite-field geometry remains explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7ToralOriginalProductTraceR54
open E7OriginalProductLineR38

theorem exists_original_product_with_trace
    {A F L : Type} [Group A] [Finite A] [Field F] [Field L] [Algebra F L]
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
    (hzetap : IsPrimitiveRoot (zetap : ℂ) p) :
    ∃ (M : Subgroup A) (hMN : M < N)
      (hcentral : Subgroup.centralizer (N : Set A) ≤ M)
      (e : (Subgroup.center N × Factors (F := F) c) ≃* M) (beta : M →* ℂˣ),
      (∀ x, (e x : A) = ((centralProduct iota basis c x : N) : A)) ∧
      (∀ z, beta (e (z, 1)) = theta.centralCharacter z) ∧
      beta (e (1, torusGenerator c, 1)) = zetaB ∧
      beta (e (1, 1, unipotentGenerator (F := F))) = zetap ∧
      characterField (fun x => (beta x : ℂ)) = cyclotomicField (B * p) ∧
      (∀ d : Subgroup.centralizer (N : Set A),
        theta.character ⟨d, hMN.le (hcentral d.property)⟩ =
          theta.character 1 * (beta ⟨d, hcentral d.property⟩ : ℂ)) := by
  obtain ⟨e0, he0, hproper0, beta0, hz0, hd0, hu0, hfield0⟩ :=
    original_product_line iota basis hker h2 hnoncomm theta.centralCharacter
      (CyclicCarrierValueField.sign_of_exponent_two theta.centralCharacter hcenter2)
      c B p hc hB hp hcoprime zetaB zetap hzetaB hzetap
  let L0 := (centralProduct iota basis c).range
  let M := L0.map N.subtype
  let eM : L0 ≃* M := L0.equivMapOfInjective N.subtype Subtype.val_injective
  let e := e0.trans eM
  let beta : M →* ℂˣ := beta0.comp eM.symm.toMonoidHom
  have hMN : M ≤ N := by
    rintro x ⟨n, hn, rfl⟩
    exact n.property
  have hproper : M < N := by
    apply lt_of_le_of_ne hMN
    intro he
    apply ne_of_lt hproper0
    apply top_unique
    intro n hn
    have hmem : (n : A) ∈ M := by rw [he]; exact n.property
    obtain ⟨y, hy, hyn⟩ := hmem
    have hyn' : y = n := Subtype.ext hyn
    change n ∈ L0
    have hn : n ∈ (L0 : Set N) := hyn' ▸ hy
    exact SetLike.mem_coe.mp hn
  have he (x) : (e x : A) = ((centralProduct iota basis c x : N) : A) :=
    congrArg (fun n : N => (n : A)) (he0 x)
  have heZ (z : Subgroup.center N) : (e (z, 1) : A) = ((z : N) : A) := by
    rw [he]
    change (((z : N) * _ : N) : A) = _
    simp only [map_one, mul_one]
  have hcentral : Subgroup.centralizer (N : Set A) ≤ M := by
    intro d hd
    let z := FiniteCyclicCentralCharacter.centerMap N hCN ⟨d, hd⟩
    have hz : (e (z, 1) : A) = d := heZ z
    rw [← hz]
    exact (e (z, 1)).property
  have hb (x) : beta (e x) = beta0 (e0 x) := by
    change beta0 (eM.symm (eM (e0 x))) = beta0 (e0 x)
    rw [eM.symm_apply_apply]
  have hbetaZ (z : Subgroup.center N) : beta (e (z, 1)) = theta.centralCharacter z :=
    (hb (z, 1)).trans (hz0 z)
  refine ⟨M, hproper, hcentral, e, beta, he, hbetaZ,
    (hb _).trans hd0, (hb _).trans hu0, ?_, ?_⟩
  · exact (characterField_comp_eq_of_surjective
      (fun x : L0 => (beta0 x : ℂ)) eM.symm eM.symm.surjective).trans hfield0
  · intro d
    let z := FiniteCyclicCentralCharacter.centerMap N hCN d
    have hd : (⟨d, hcentral d.property⟩ : M) = e (z, 1) :=
      Subtype.ext (heZ z).symm
    rw [hd, hbetaZ]
    change theta.character (z : N) = theta.character 1 * (theta.centralCharacter z : ℂ)
    rw [theta.character_one]
    exact theta.character_center z

end Feit.E7ToralOriginalProductTraceR54
