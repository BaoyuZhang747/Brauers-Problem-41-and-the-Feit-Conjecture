import Feit.OddDOriginalRepeatedNaturalAttachmentR67
import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The SAME repeated-part natural centralizer: geometric identity component.

The general component laws below are explicit, uniform cited inputs, not a
construction of algebraic-group theory. Their intended interpretation is in
reduced linear algebraic groups over the algebraically closed field K.
MatrixModel means the literal reduced closed matrix subgroup, ProductModel
the algebraic product, SubgroupModel the induced closed subgroup, and Regular
an algebraic-group morphism. These predicates must receive the actual original
interpretations; a bare Group instance does not supply them.

MT2011 Proposition1.10(b,c), Proposition1.13 and GM2020 Section1.1.3 give the
product/closed-finite-index/connected-kernel laws (the latter is reviewed UC2).
MT2011 Example1.14(2), Definition1.15 apply to orthogonal dimension >=2 only.
The actual nonsingular line is handled below using its literal matrix entries.
No sign-kernel/component equality is an original input field.

LS applicability to the SAME X/u, Cayley normalization, Jordan partition and
tensor basis remains explicit; no source registration or original inhabitant
is constructed here. Spin/PSO, regular-group, Frobenius and every rational-class
comparison remain separate. All determinant and scalar calculations are reused.
-/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.OddDOriginalRepeatedIdentityComponentR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67
universe u v

local macro "cachedScalarSignInjective" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalRepeatedComponentModelR67
    `Feit.OddDOriginalRepeatedComponentModelR67.scalarSign_injective)).raw⟩

/-- Interpretation language for reduced algebraic groups over K. Supplying
this language alone asserts no component law or original matrix identification. -/
structure AlgebraicComponentLanguage (K : Type u) [Field K] [IsAlgClosed K] where
  Geometry : (G : Type u) → [Group G] → Type v
  component : {G : Type u} → [Group G] → Geometry G → Subgroup G
  Closed : {G : Type u} → [Group G] → Geometry G → Subgroup G → Prop
  Connected : {G : Type u} → [Group G] → Geometry G → Subgroup G → Prop
  Regular : {G H : Type u} → [Group G] → [Group H] →
    Geometry G → Geometry H → (G →* H) → Prop
  MatrixModel : {N : Type} → [Fintype N] → [DecidableEq N] →
    (H : Subgroup (Matrix N N K)ˣ) → Geometry ↥H → Prop
  ProductModel : {I : Type} → [Finite I] → {G : I → Type u} →
    [∀ i, Group (G i)] → (∀ i, Geometry (G i)) → Geometry (∀ i, G i) → Prop
  SubgroupModel : {G : Type u} → [Group G] → (g : Geometry G) →
    (H : Subgroup G) → Geometry ↥H → Prop

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Uniform primary-source laws. They concern arbitrary interpreted groups
and maps, not the manuscript's determinant-sign map or its desired kernel. -/
structure PublishedComponentLaws (A : AlgebraicComponentLanguage.{u,v} K) : Prop where
  finite_component : ∀ {G : Type u} [Group G] [Finite G] (g : A.Geometry G),
    A.component g = ⊥
  product_component : ∀ {I : Type} [Finite I] {G : I → Type u}
    [∀ i, Group (G i)] (g : ∀ i, A.Geometry (G i)) (p : A.Geometry (∀ i, G i)),
    A.ProductModel g p → A.component p = Subgroup.pi Set.univ (fun i => A.component (g i))
  connected_kernel_preimage : ∀ {G H : Type u} [Group G] [Group H]
    (g : A.Geometry G) (h : A.Geometry H) (f : G →* H),
    A.Regular g h f → Function.Surjective f → A.Connected g f.ker →
    A.component g = (A.component h).comap f
  closed_finite_index_component : ∀ {G : Type u} [Group G]
    (g : A.Geometry G) (H : Subgroup G) (h : A.Geometry ↥H),
    A.SubgroupModel g H h → A.Closed g H → H.FiniteIndex →
    A.component h = (A.component g).comap H.subtype
  matrix_determinant_kernel_closed : ∀ {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix N N K)ˣ) (g : A.Geometry ↥H),
    A.MatrixModel H g →
    A.Closed g (Matrix.detMonoidHom.comp ((Units.coeHom (Matrix N N K)).comp H.subtype)).ker
  orthogonal_component : ∀ (n : ℕ), 2 ≤ n → (2 : K) ≠ 0 →
    ∀ (B : Matrix (Fin n) (Fin n) K), B.transpose = B → IsUnit B.det →
    ∀ (g : A.Geometry ↥(orthogonalCentralizer B 0)),
    A.MatrixModel (orthogonalCentralizer B 0) g → A.component g = naturalSO B 0

section Line
variable (B : Matrix (Fin 1) (Fin 1) K)

theorem line_determinant_injective : Function.Injective (naturalDeterminant B 0) := by
  intro g h he
  change g.val.val.det = h.val.val.det at he
  rw [Matrix.det_fin_one, Matrix.det_fin_one] at he
  apply Subtype.ext
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  exact he

theorem line_SO_eq_bot : naturalSO B 0 = ⊥ := by
  ext g
  change naturalDeterminant B 0 g = 1 ↔ g = 1
  constructor
  · intro h
    apply line_determinant_injective B
    simpa using h
  · rintro rfl
    exact map_one _

/-- The actual form-preserving one-dimensional matrix is plus or minus1.
This uses nonsingularity, not the n>=2 orthogonal component citation. -/
theorem line_isometry_scalar (hB : IsUnit B.det) (g : orthogonalCentralizer B 0) :
    g.val.val 0 0 = 1 ∨ g.val.val 0 0 = -1 := by
  have hb : B 0 0 ≠ 0 := by
    simpa only [Matrix.det_fin_one, isUnit_iff_ne_zero] using hB
  have hg := congrArg (fun M : Matrix (Fin 1) (Fin 1) K => M 0 0) g.property.1
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply] at hg
  apply mul_self_eq_one_iff.mp
  apply mul_right_cancel₀ hb
  calc
    (g.val.val 0 0 * g.val.val 0 0) * B 0 0 =
        g.val.val 0 0 * B 0 0 * g.val.val 0 0 := by ring
    _ = B 0 0 := hg
    _ = 1 * B 0 0 := (one_mul _).symm

theorem line_isometry_finite (hB : IsUnit B.det) : Finite (orthogonalCentralizer B 0) := by
  let S : Set K := {1, -1}
  have hS : S.Finite := Set.Finite.insert _ (Set.finite_singleton _)
  letI : Finite S := hS.to_subtype
  let f : orthogonalCentralizer B 0 → S := fun g =>
    ⟨g.val.val 0 0, by simpa [S] using line_isometry_scalar B hB g⟩
  apply Finite.of_injective f
  intro g h he
  apply line_determinant_injective B
  change g.val.val.det = h.val.val.det
  rw [Matrix.det_fin_one, Matrix.det_fin_one]
  exact congrArg Subtype.val he

theorem line_identity_component (A : AlgebraicComponentLanguage.{u,v} K)
    (laws : PublishedComponentLaws A) (hB : IsUnit B.det)
    (g : A.Geometry ↥(orthogonalCentralizer B 0)) :
    A.component g = naturalSO B 0 := by
  letI := line_isometry_finite B hB
  rw [laws.finite_component g, line_SO_eq_bot B]
end Line

section Original
variable {s t : ℕ} (lengths : SignIndex s t → ℕ)
variable (J X : Matrix (TensorIndex lengths) (TensorIndex lengths) K)
variable (B : ∀ i : SignIndex s t, Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)
variable (reduce : orthogonalCentralizer J X →* (∀ i, Factor B i))
variable (embed : (∀ i, Factor B i) →* orthogonalCentralizer J X)
variable (L : PublishedNaturalTensorInput lengths J X B reduce embed)
variable (bits : ∀ i, Factor B i →* Multiplicative (ZMod 2))
variable (D : OrthogonalDeterminantDictionary (fun i => ↥(Factor B i)) (factorMatrix B) bits)
variable (h2 : (2 : K) ≠ 0) (hodd : ∀ i, Odd (lengths i))

include L D h2 hodd in
theorem natural_SO_finite_index : (naturalSO J X).FiniteIndex := by
  rw [natural_SO_eq_sign_special lengths J X B reduce embed L bits D h2 hodd]
  exact Subgroup.finiteIndex_ker (totalSign (fun i => ↥(Factor B i)) bits reduce)

include L D h2 hodd in
/-- Attach the literal -I to the actual SO subgroup using its already-derived
vector w, rather than asking for even total dimension as a new premise. -/
theorem negativeIdentity_mem_naturalSO : negativeIdentity J X ∈ naturalSO J X := by
  rw [natural_SO_eq_sign_special lengths J X B reduce embed L bits D h2 hodd]
  change signSum s t (fun i => Multiplicative.toAdd (bits i (reduce (negativeIdentity J X) i))) = 0
  rw [negativeIdentity_sign_vector lengths J X B reduce embed L bits D h2]
  exact (centralSign s t).property

/-- Matrix-preserving inclusion into the retained determinant-sign special group. -/
def naturalToSpecial : naturalSO J X →* special (fun i => ↥(Factor B i)) bits reduce where
  toFun c := ⟨c.val, by
    rw [← natural_SO_eq_sign_special lengths J X B reduce embed L bits D h2 hodd]
    exact c.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def naturalSigns : naturalSO J X →* Multiplicative (evenSigns s t) :=
  (specialSigns (fun i => ↥(Factor B i)) bits reduce).comp
    (naturalToSpecial lengths J X B reduce embed L bits D h2 hodd)

include D h2 in
theorem reduced_factor_det_one_iff (c : orthogonalCentralizer J X) (i : SignIndex s t) :
    reduce c i ∈ naturalSO (B i) 0 ↔ Multiplicative.toAdd (bits i (reduce c i)) = 0 := by
  change (reduce c i).val.val.det = 1 ↔ _
  rw [show (reduce c i).val.val.det =
      scalarSign (Multiplicative.toAdd (bits i (reduce c i))) from D.determinant i (reduce c i)]
  constructor
  · intro h
    apply cachedScalarSignInjective h2
    simpa [scalarSign] using h
  · intro h
    simp [h, scalarSign]

theorem naturalSigns_kernel_iff (c : naturalSO J X) :
    c ∈ (naturalSigns lengths J X B reduce embed L bits D h2 hodd).ker ↔
      ∀ i, Multiplicative.toAdd (bits i (reduce c.val i)) = 0 := by
  change Multiplicative.ofAdd
    (⟨fun i => Multiplicative.toAdd (bits i (reduce c.val i)), _⟩ : evenSigns s t) = 1 ↔ _
  constructor
  · intro h i
    have hv := congrArg (fun v : Multiplicative (evenSigns s t) =>
      (Multiplicative.toAdd v).val i) h
    exact hv
  · intro h
    apply congrArg Multiplicative.ofAdd
    apply Subtype.ext
    funext i
    exact h i

variable (A : AlgebraicComponentLanguage.{u,v} K)
variable (ambientGeometry : A.Geometry ↥(orthogonalCentralizer J X))
variable (factorGeometry : ∀ i, A.Geometry ↥(Factor B i))
variable (productGeometry : A.Geometry (∀ i, Factor B i))
variable (soGeometry : A.Geometry ↥(naturalSO J X))

/-- Exact original geometric applicability. No component identity, sign kernel,
scalar class, quotient order, rational-point surjectivity or Taylor total field.
The actual LS/Jordan/Cayley/basis identification needed to inhabit this record
and the retained tensor input remains an original source-binding obligation. -/
structure OriginalGeometricInput : Prop where
  gram_symmetric : J.transpose = J
  gram_nondegenerate : IsUnit J.det
  nilpotent_X : IsNilpotent X
  factor_symmetric : ∀ i, (B i).transpose = B i
  factor_nondegenerate : ∀ i, IsUnit (B i).det
  ambient_matrix : A.MatrixModel (orthogonalCentralizer J X) ambientGeometry
  factor_matrix : ∀ i, A.MatrixModel (Factor B i) (factorGeometry i)
  product_model : A.ProductModel factorGeometry productGeometry
  so_model : A.SubgroupModel ambientGeometry (naturalSO J X) soGeometry
  reduction_regular : A.Regular ambientGeometry productGeometry reduce
  reduction_kernel_connected : A.Connected ambientGeometry reduce.ker

variable (laws : PublishedComponentLaws A)
variable (G : OriginalGeometricInput lengths J X B reduce A
  ambientGeometry factorGeometry productGeometry soGeometry)

include laws G h2 in
theorem factor_identity_component (i : SignIndex s t) :
    A.component (factorGeometry i) = naturalSO (B i) 0 := by
  cases i with
  | inl j =>
    exact line_identity_component (B (.inl j)) A laws
      (G.factor_nondegenerate (.inl j)) (factorGeometry (.inl j))
  | inr j =>
    exact laws.orthogonal_component 2 (by omega) h2 (B (.inr j))
      (G.factor_symmetric (.inr j)) (G.factor_nondegenerate (.inr j))
      (factorGeometry (.inr j)) (G.factor_matrix (.inr j))

include laws G h2 in
theorem product_identity_component :
    A.component productGeometry = Subgroup.pi Set.univ (fun i => naturalSO (B i) 0) := by
  rw [laws.product_component factorGeometry productGeometry G.product_model]
  congr 1
  funext i
  exact factor_identity_component lengths J X B reduce h2 A ambientGeometry
    factorGeometry productGeometry soGeometry laws G i

include L laws G h2 in
theorem ambient_identity_component :
    A.component ambientGeometry =
      (Subgroup.pi Set.univ (fun i => naturalSO (B i) 0)).comap reduce := by
  rw [laws.connected_kernel_preimage ambientGeometry productGeometry reduce
    G.reduction_regular (reduction_surjective lengths J X B reduce embed L)
    G.reduction_kernel_connected]
  rw [product_identity_component lengths J X B reduce h2 A ambientGeometry
    factorGeometry productGeometry soGeometry laws G]

include L D laws G h2 hodd in
theorem original_SO_identity_component :
    A.component soGeometry =
      ((Subgroup.pi Set.univ (fun i => naturalSO (B i) 0)).comap reduce).comap
        (naturalSO J X).subtype := by
  have hclosed : A.Closed ambientGeometry (naturalSO J X) :=
    laws.matrix_determinant_kernel_closed (orthogonalCentralizer J X)
      ambientGeometry G.ambient_matrix
  rw [laws.closed_finite_index_component ambientGeometry (naturalSO J X) soGeometry
    G.so_model hclosed (natural_SO_finite_index lengths J X B reduce embed L bits D h2 hodd)]
  rw [ambient_identity_component lengths J X B reduce embed L h2 A ambientGeometry
    factorGeometry productGeometry soGeometry laws G]

include L D laws G in
theorem original_natural_sign_kernel :
    (naturalSigns lengths J X B reduce embed L bits D h2 hodd).ker =
      A.component soGeometry := by
  rw [original_SO_identity_component lengths J X B reduce embed L bits D h2 hodd A
    ambientGeometry factorGeometry productGeometry soGeometry laws G]
  ext c
  rw [naturalSigns_kernel_iff]
  change (∀ i, Multiplicative.toAdd (bits i (reduce c.val i)) = 0) ↔
    ∀ i, i ∈ (Set.univ : Set (SignIndex s t)) → reduce c.val i ∈ naturalSO (B i) 0
  constructor
  · intro h i _
    exact (reduced_factor_det_one_iff lengths J X B reduce bits D h2 c.val i).mpr (h i)
  · intro h i
    exact (reduced_factor_det_one_iff lengths J X B reduce bits D h2 c.val i).mp (h i (Set.mem_univ i))

include L D laws G in
/-- Original G1 application and literal scalar membership; subsequent PSO,
regular and rational-class identifications are deliberately separate. -/
theorem original_identity_component_and_scalar :
    (naturalSigns lengths J X B reduce embed L bits D h2 hodd).ker =
      A.component soGeometry ∧ negativeIdentity J X ∈ naturalSO J X := by
  exact ⟨original_natural_sign_kernel lengths J X B reduce embed L bits D h2 hodd A
    ambientGeometry factorGeometry productGeometry soGeometry laws G,
    negativeIdentity_mem_naturalSO lengths J X B reduce embed L bits D h2 hodd⟩
end Original
end Feit.OddDOriginalRepeatedIdentityComponentR67
