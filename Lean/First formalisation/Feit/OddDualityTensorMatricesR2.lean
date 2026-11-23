import Feit.OddDualityFiberGeometryR2
import Feit.CoefficientMatrixSchurR2
import Feit.ProjectiveTensor
import Feit.WreathQuotientReturns
import Feit.CentralCocycleExtension

/-! Actual tensor-with-contragredient matrices on the literal source fibre
product. Both systems keep the same common quotient and finite coefficient
group; the resulting factor is their ratio, derived from multiplication. -/

noncomputable section
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
namespace Feit.OddDualityTensorMatricesR2
open ProjectiveMatrixDuality OddDualityFiberGeometryR2

section Cocycles
variable {J Z : Type*} [Group J] [CommGroup Z]

def ratioFactor (α β : NormalizedCentralCocycle J Z) : NormalizedCentralCocycle J Z where
  toFun q r := α q r / β q r
  one_left q := by rw [α.one_left, β.one_left, div_self']
  one_right q := by rw [α.one_right, β.one_right, div_self']
  cocycle q r s := by
    rw [div_mul_div_comm, div_mul_div_comm, α.cocycle, β.cocycle]

def pullbackFactor {L : Type*} [Group L] (f : L →* J)
    (α : NormalizedCentralCocycle J Z) : NormalizedCentralCocycle L Z where
  toFun q r := α (f q) (f r)
  one_left q := by rw [map_one, α.one_left]
  one_right q := by rw [map_one, α.one_right]
  cocycle q r s := by simpa only [map_mul] using α.cocycle (f q) (f r) (f s)

end Cocycles

variable {A Z K : Type} [Group A] [CommGroup Z] [Field K]
  (N H : Subgroup A) [N.Normal] {r s : ℕ}
  (α β : NormalizedCentralCocycle (A ⧸ N) Z) (ι : Z →* Kˣ)
  (X : A → (Matrix (Fin r) (Fin r) K)ˣ)
  (Y : H → (Matrix (Fin s) (Fin s) K)ˣ)

/-- The unreindexed tensor is literally the Kronecker product with inverse transpose. -/
def raw (g : Ambient N H) : (Matrix (Fin r × Fin s) (Fin r × Fin s) K)ˣ :=
  ProjectiveTensor.kroneckerUnit (X g.val.1) (dual (Y g.val.2))

/-- Finite coordinates for the same actual tensor, in the format of the
coefficient duality and virtual determinant constructions. -/
def tensor (g : Ambient N H) : (Matrix (Fin (r * s)) (Fin (r * s)) K)ˣ :=
  CoordinateReturns.reindexUnit finProdFinEquiv (raw N H X Y g)

private theorem reindex_scalar (z : Kˣ) :
    CoordinateReturns.reindexUnit (finProdFinEquiv : Fin r × Fin s ≃ Fin (r * s))
      (scalar z) = scalar z := by
  apply Units.ext
  simp only [CoordinateReturns.reindexUnit_val, scalar_coe, map_smul, map_one]

variable (hX1 : X 1 = 1) (hY1 : Y 1 = 1)
  (hX : ∀ a b, X a * X b = scalar
    (ι (α (QuotientGroup.mk' N a) (QuotientGroup.mk' N b))) * X (a * b))
  (hY : ∀ a b, Y a * Y b = scalar
    (ι (β (QuotientGroup.mk' N (a : A)) (QuotientGroup.mk' N (b : A)))) * Y (a * b))

include hX1 hY1 in
theorem tensor_one : tensor N H X Y 1 = 1 := by
  apply Units.ext
  simp only [tensor, CoordinateReturns.reindexUnit_val, raw, Subgroup.coe_one,
    Prod.fst_one, Prod.snd_one, hX1, hY1, map_one, ProjectiveTensor.kroneckerUnit,
    Units.val_one, Matrix.one_kronecker_one]

include hX hY in
theorem raw_mul (g h : Ambient N H) :
    raw N H X Y g * raw N H X Y h =
      scalar (ι (ratioFactor α β (projection N H g) (projection N H h))) *
        raw N H X Y (g * h) := by
  have hxd := congrArg Units.val (hX g.val.1 h.val.1)
  have hyd := congrArg Units.val (congrArg dual (hY g.val.2 h.val.2))
  simp only [map_mul, dual_scalar, Units.val_mul, scalar_coe,
    Matrix.smul_mul, one_mul] at hyd
  simp only [Units.val_mul, scalar_coe, Matrix.smul_mul, one_mul] at hxd
  apply Units.ext
  change ((X g.val.1 : Matrix (Fin r) (Fin r) K) ⊗ₖ
      (dual (Y g.val.2) : Matrix (Fin s) (Fin s) K)) *
      ((X h.val.1 : Matrix (Fin r) (Fin r) K) ⊗ₖ
      (dual (Y h.val.2) : Matrix (Fin s) (Fin s) K)) = _
  rw [← Matrix.mul_kronecker_mul, hxd, hyd, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul]
  have hg : QuotientGroup.mk' N g.val.1 = QuotientGroup.mk' N (g.val.2 : A) := g.property
  have hh : QuotientGroup.mk' N h.val.1 = QuotientGroup.mk' N (h.val.2 : A) := h.property
  simp only [Units.val_mul, scalar_coe, Matrix.smul_mul, one_mul]
  change _ = (ι (α (QuotientGroup.mk' N g.val.1) (QuotientGroup.mk' N h.val.1) /
    β (QuotientGroup.mk' N g.val.1) (QuotientGroup.mk' N h.val.1)) : K) •
      ((X (g.val.1 * h.val.1) : Matrix (Fin r) (Fin r) K) ⊗ₖ
        (dual (Y (g.val.2 * h.val.2)) : Matrix (Fin s) (Fin s) K))
  rw [map_div, Units.val_div_eq_div_val, hg, hh, div_eq_mul_inv]
  simp only [Units.val_inv_eq_inv_val]

include hX hY in
/-- The ratio factor is a conclusion of the actual tensor multiplication. -/
theorem tensor_mul (g h : Ambient N H) :
    tensor N H X Y g * tensor N H X Y h =
      scalar (ι (ratioFactor α β (projection N H g) (projection N H h))) *
        tensor N H X Y (g * h) := by
  have he := congrArg
    (Units.map (Matrix.reindexAlgEquiv K K
      (finProdFinEquiv : Fin r × Fin s ≃ Fin (r * s))).toMonoidHom)
    (raw_mul N H α β ι X Y hX hY g h)
  simp only [map_mul] at he
  change tensor N H X Y g * tensor N H X Y h =
    CoordinateReturns.reindexUnit finProdFinEquiv
      (scalar (ι (ratioFactor α β (projection N H g) (projection N H h)))) *
        tensor N H X Y (g * h) at he
  rwa [reindex_scalar] at he

/-- Restriction to the actual kernel has no projective defect. -/
def normalUnits : normal N H →* (Matrix (Fin (r * s)) (Fin (r * s)) K)ˣ where
  toFun n := tensor N H X Y n.val
  map_one' := tensor_one N H X Y hX1 hY1
  map_mul' n m := by
    have hn : projection N H n.val = 1 := n.property
    have hm : projection N H m.val = 1 := m.property
    simpa only [Subgroup.coe_mul, hn, hm, ratioFactor, α.one_left, β.one_left, div_self',
      map_one, one_mul] using (tensor_mul N H α β ι X Y hX hY n.val m.val).symm

def normalRepresentation : Representation K (normal N H) (Fin (r * s) → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Units.coeHom _).comp (normalUnits N H α β ι X Y hX1 hY1 hX hY))

@[simp] theorem normalRepresentation_matrix (n : normal N H) :
    representationMatrixOver (normalRepresentation N H α β ι X Y hX1 hY1 hX hY) n =
      tensor N H X Y n.val := by
  apply Units.ext
  exact LinearMap.toMatrix'_toLin' _

theorem tensor_normal_mul (n : normal N H) (g : Ambient N H) :
    tensor N H X Y (n.val * g) =
      representationMatrixOver (normalRepresentation N H α β ι X Y hX1 hY1 hX hY) n *
        tensor N H X Y g := by
  rw [normalRepresentation_matrix]
  have hn : projection N H n.val = 1 := n.property
  simpa only [hn, ratioFactor, α.one_left, β.one_left, div_self', map_one, one_mul]
    using (tensor_mul N H α β ι X Y hX hY n.val g).symm

theorem tensor_mul_normal (g : Ambient N H) (n : normal N H) :
    tensor N H X Y (g * n.val) =
      tensor N H X Y g *
        representationMatrixOver (normalRepresentation N H α β ι X Y hX1 hY1 hX hY) n := by
  rw [normalRepresentation_matrix]
  have hn : projection N H n.val = 1 := n.property
  simpa only [hn, ratioFactor, α.one_right, β.one_right, div_self', map_one, one_mul]
    using (tensor_mul N H α β ι X Y hX hY g n.val).symm

theorem tensor_covariance (g : Ambient N H) (n : normal N H) :
    MulAut.conj (tensor N H X Y g)
      (representationMatrixOver (normalRepresentation N H α β ι X Y hX1 hY1 hX hY) n) =
      representationMatrixOver (normalRepresentation N H α β ι X Y hX1 hY1 hX hY)
        (conjugationAction (normal N H) g n) := by
  rw [MulAut.conj_apply, ← tensor_mul_normal]
  have he : g * n.val = (conjugationAction (normal N H) g n).val * g := by
    simp [conjugationAction_apply_coe, mul_assoc]
  rw [he, tensor_normal_mul N H α β ι X Y hX1 hY1 hX hY,
    mul_assoc, mul_inv_cancel, mul_one]

/-- The literal common quotient supplies the factor on Delta/N0. -/
def quotientFactor (hcover : N ⊔ H = ⊤) :
    NormalizedCentralCocycle (Ambient N H ⧸ normal N H) Z :=
  pullbackFactor (quotientEquiv N H hcover).toMonoidHom (ratioFactor α β)

include hX hY in
theorem tensor_quotient_factor (hcover : N ⊔ H = ⊤) (g h : Ambient N H) :
    tensor N H X Y g * tensor N H X Y h =
      scalar (ι (quotientFactor N H α β hcover
        (QuotientGroup.mk' (normal N H) g) (QuotientGroup.mk' (normal N H) h))) *
          tensor N H X Y (g * h) :=
  tensor_mul N H α β ι X Y hX hY g h

theorem tensor_trace (g : Ambient N H) :
    Matrix.trace (tensor N H X Y g : Matrix (Fin (r * s)) (Fin (r * s)) K) =
      Matrix.trace (X g.val.1 : Matrix (Fin r) (Fin r) K) *
        Matrix.trace (↑((Y g.val.2)⁻¹) : Matrix (Fin s) (Fin s) K) := by
  have hr (T : Matrix (Fin r × Fin s) (Fin r × Fin s) K) :
      Matrix.trace (Matrix.reindexAlgEquiv K K finProdFinEquiv T) = Matrix.trace T := by
    change (∑ i : Fin (r * s), T (finProdFinEquiv.symm i) (finProdFinEquiv.symm i)) =
      ∑ i : Fin r × Fin s, T i i
    exact Equiv.sum_comp finProdFinEquiv.symm (fun i => T i i)
  rw [tensor, CoordinateReturns.reindexUnit_val, hr]
  change Matrix.trace ((X g.val.1 : Matrix (Fin r) (Fin r) K) ⊗ₖ
    (dual (Y g.val.2) : Matrix (Fin s) (Fin s) K)) = _
  rw [Matrix.trace_kronecker, dual_coe, Matrix.trace_transpose]

theorem normalRepresentation_character (n : normal N H) :
    (normalRepresentation N H α β ι X Y hX1 hY1 hX hY).character n =
      Matrix.trace (X n.val.val.1 : Matrix (Fin r) (Fin r) K) *
        Matrix.trace (↑((Y n.val.val.2)⁻¹) : Matrix (Fin s) (Fin s) K) := by
  change LinearMap.trace K _ (Matrix.toLin'
    (tensor N H X Y n.val : Matrix (Fin (r * s)) (Fin (r * s)) K)) = _
  rw [Matrix.trace_toLin'_eq, tensor_trace]

end Feit.OddDualityTensorMatricesR2
