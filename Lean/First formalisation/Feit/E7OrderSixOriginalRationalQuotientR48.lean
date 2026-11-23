import Feit.E7OrderSixOriginalAllPairedR48
import Feit.E7OrderSixOriginalNineRestrictionsR48
import Feit.E7OrderSixAdjointParentR48
import Feit.E7A7OriginalCentralFaithfulnessR44

/-! The rational-lift nine on the SAME original cover descend to the actual
simple/adjoint quotients. The retained scalar-duality source at t=1 derives
trivial central action; kernel and literal restriction outcomes are not
inputs. The actual singleton census selects the parent. Its adjoint descent
then has rational normal restriction, real values, twelfth-cyclotomic field
and degree at most two. Exact Q(sqrt3) and final matched conclusions remain
separate; original quotient maps and central-torus surjectivity are explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalRationalQuotientR48
open E7OrderSixOriginalAllPairedR48 E7OrderSixOriginalLabelsR48
open E7OrderSixOriginalCensusR48 E7A7OriginalFamilyR44
open E7OrderSixMovedScalarR48 E7D4OriginalSelectedJordanR45

variable {N : Type} [Group N] [Fintype N]
  (zN : Subgroup.center N) (hzN : zN≠1)
  (P : SignedSource N zN FactorFixedLabel component)
  (htOne : P.family.jdT=1)

include htOne in
theorem original_parent_central_trivial
    (hscalar : Function.Surjective P.scalar) (i : FactorFixedLabel) :
    (P.family.jdJ.character (P.family.jdIota P.family.jdT * P.family.jdY) i).realization.centralCharacter=1 := by
  have hu : P.u=1 := by
    apply P.hinc
    rw [P.hcoordinate,htOne,one_pow,map_one]
  have hc := P.signSource.central_formula i
  change (P.family.jdJ.character (P.family.jdIota P.family.jdT * P.family.jdY) i).realization.centralCharacter.comp P.scalar=P.duality P.u at hc
  rw [hu,map_one] at hc
  apply MonoidHom.ext
  intro c
  obtain ⟨t,rfl⟩ := hscalar c
  exact DFunLike.congr_fun hc t

include hzN htOne in
theorem original_cover_central_trivial (rho : P.series) :
    rho.val.realization.centralCharacter=1 := by
  have hratio := P.signSource.original_positive htOne rho
  apply E7A7OriginalCentralFaithfulnessR44.trivial_center_of_positive
    rho.val.realization P.family.hZ zN hzN
  apply Units.ext
  rw [rho.val.realization.centralCharacter_coe_eq_character_div_degree,
    rho.val.realization_character]
  simpa only [Irr.apply_one,Irr.degree,Units.val_one] using hratio

variable (hscalar : Function.Surjective P.scalar)
  (hy6 : P.family.jdY^6=P.family.jdIota (-1))
  (oppositionWeyl : SingleIndex → ℕ → P.family.jdW)
  (hOpposition : ∀ i : SingleIndex, ∀ m, (2*m+1).Coprime 12 → ∀ v,
    P.family.jdJ.projection
      (P.family.jdJ.conjugationLabel ((P.family.jdIota P.family.jdT * P.family.jdY)^(2*m+1))
        (selectedOpposition P.family.jdU0 (2*m+1)) (singleLabel i)) v=
      P.family.jdJ.projection (singleLabel i)
        (oppositionWeyl i m*v*(oppositionWeyl i m)⁻¹))
  (xi : cyclotomicClosure) (hxi : IsPrimitiveRoot xi 12)
  (hExponent : ∀ gamma : Gamma, gamma xi=xi^(2*P.family.jdJ.oddExponent gamma+1))
  (hconjugation : (2*P.family.jdJ.oddExponent closureConjugation+1)%12=11)
  {Abar : Type} [Group Abar] [Finite Abar]
  (pi : P.family.jdH →* Abar) (hpi : Function.Surjective pi)
  (hpiCenter : pi.ker≤Subgroup.center P.family.jdH)
  (S : Subgroup Abar) [S.Normal] [IsCyclic (Abar ⧸ S)]
  (cover : N →* S) (hcover : Function.Surjective cover)
  (hcoverCenter : cover.ker≤Subgroup.center N)
  (hsquare : ∀ n : N, (cover n : Abar)=pi (P.family.jdEmbedding n : P.family.jdH))
  (hindex : Nat.card (Abar ⧸ S)=2) (hBrauer : BrauerRealisationInput Abar)

include hzN htOne hscalar hy6 hOpposition hxi hExponent hconjugation
  hpi hpiCenter hcover hcoverCenter hsquare hindex hBrauer in
theorem original_rational_nine_quotients :
    Nat.card P.single=9 ∧
    ∀ rho ∈ P.single, ∃ i : SingleIndex,
      ∃ rhoS : OrdinaryIrreducibleCharacter S,
      ∃ chiD : OrdinaryIrreducibleCharacter Abar,
        (∀ n : N, rhoS.character (cover n)=rho n) ∧ rhoS.field=⊥ ∧
        (∀ h : P.family.jdH, chiD.character (pi h)=
          P.family.jdJ.character (P.family.jdIota P.family.jdT * P.family.jdY) (singleLabel i) h) ∧
        (∀ n : S, chiD.character (n : Abar)=rhoS.character n) ∧
        (∀ a : Abar, star (chiD.character a)=chiD.character a) ∧
        chiD.field≤cyclotomicField 12 ∧ Module.finrank ℚ chiD.field≤2 := by
  obtain ⟨hcount,hrestr⟩ := E7OrderSixOriginalNineRestrictionsR48.original_nine_on_group
    P.family.componentSource P.family.jdEmbedding
  refine ⟨hcount,?_⟩
  intro rho hrho
  obtain ⟨i,hi⟩ := hrestr rho hrho
  change ∀ n : N, P.family.jdJ.character (P.family.jdIota P.family.jdT * P.family.jdY) (singleLabel i) (P.family.jdEmbedding n : P.family.jdH)=rho n at hi
  have hseries : rho∈P.series := by
    obtain ⟨j,hj⟩ := hrho
    exact P.family.hInto (singleLabel j) _ hj
  have hcentral := original_cover_central_trivial zN hzN P htOne ⟨rho,hseries⟩
  have hkernelN : cover.ker≤rho.realization.representation.ker := by
    intro n hn
    apply (rho.realization.centralCharacter_eq_one_iff ⟨n,hcoverCenter hn⟩).mp
    rw [hcentral]
    rfl
  let rhoS := rho.realization.descend cover hcover hkernelN
  have hS (n : N) : rhoS.character (cover n)=rho n := by
    rw [OrdinaryIrreducibleCharacter.descend_character_apply,Irr.realization_character]
  have hcentralD := original_parent_central_trivial zN P htOne hscalar (singleLabel i)
  have hkernelD : pi.ker≤
      (P.family.jdJ.character (P.family.jdIota P.family.jdT * P.family.jdY)
        (singleLabel i)).realization.representation.ker := by
    intro h hh
    apply (OrdinaryIrreducibleCharacter.centralCharacter_eq_one_iff _ ⟨h,hpiCenter hh⟩).mp
    rw [hcentralD]
    rfl
  let normalMap : P.family.jdM →* S := cover.comp P.family.jdEmbedding.symm.toMonoidHom
  have hNormalSurjective : Function.Surjective normalMap :=
    hcover.comp P.family.jdEmbedding.symm.surjective
  have hNormal (m : P.family.jdM) : (normalMap m : Abar)=pi (m : P.family.jdH) := by
    change (cover (P.family.jdEmbedding.symm m) : Abar)=pi (m : P.family.jdH)
    rw [hsquare,P.family.jdEmbedding.apply_symm_apply]
  have hRestriction (m : P.family.jdM) :
      P.family.jdJ.character (P.family.jdIota P.family.jdT * P.family.jdY) (singleLabel i)
        (m : P.family.jdH)=(Irr.ofOrdinary rhoS) (normalMap m) := by
    change _=rhoS.character (cover (P.family.jdEmbedding.symm m))
    rw [hS,← hi (P.family.jdEmbedding.symm m),P.family.jdEmbedding.apply_symm_apply]
  have hp12 : (P.family.jdIota P.family.jdT * P.family.jdY)^12=1 := by
    simpa only [htOne,map_one,one_mul] using P.family.jdHy12
  have hp6 : (P.family.jdIota P.family.jdT * P.family.jdY)^6=P.family.jdIota (-1) := by
    simpa only [htOne,map_one,one_mul] using hy6
  have hop : P.family.jdU0 * (P.family.jdIota P.family.jdT * P.family.jdY) * P.family.jdU0⁻¹=
      (P.family.jdIota P.family.jdT * P.family.jdY)^11 := by
    simpa only [htOne,map_one,one_mul] using P.family.jdHu
  obtain ⟨hQ,chiD,hD,hDS,hreal,hfield,hdegree⟩ :=
    E7OrderSixAdjointParentR48.original_descended_parent_data
      P.family.jdIota P.family.jdSigma P.family.jdF (-1) P.family.jdHminus
      (P.family.jdIota P.family.jdT * P.family.jdY) P.family.jdU0 hp12 hp6 hop P.family.jdHuF
      P.family.jdM P.family.jdJ P.family.jdHcoprime (oppositionWeyl i) (singleLabel i)
      (hOpposition i) xi hxi hExponent hconjugation pi hpi hkernelD S normalMap
      hNormalSurjective hNormal (Irr.ofOrdinary rhoS) hRestriction hindex hBrauer
  exact ⟨i,rhoS,chiD,hS,hQ,hD,hDS,hreal,hfield,hdegree⟩

#check original_rational_nine_quotients
end Feit.E7OrderSixOriginalRationalQuotientR48
