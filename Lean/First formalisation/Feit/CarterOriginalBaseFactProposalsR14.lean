import Feit.CarterRootCardinalityR14

/-! WORK-only closed proposition proposals. No axiom, theorem or input inhabitant.
The parent carrier and root-cardinality module have not passed elaboration.
This file narrows old all-base proposals to the original base. It does not
replace any pinned source, approve a source fact, or assume a gallery law. -/
noncomputable section
open scoped Classical

namespace Feit.CarterOriginalBaseFactProposalsR14
open CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

/-- Carter2.5.15 consequence for the actual original root family.
The inversion-generated-subgroup equality is deliberately absent. -/
def RootTransporterCorrespondence : Prop :=
  ∀ w : D.W, ∀ i : b.support,
    C.rootGroup (C.act w i) =
      C.conjugate (C.representative w) (C.simpleRootGroup i)

/-- For w=s_i1...s_ik the order is alpha_ik, s_ik(alpha_i(k-1)), ... .
This is Carter's reversed-suffix order for positive roots inverted by w. -/
def reversedSuffixRoots (l : List b.support) : List I :=
  List.ofFn fun j : Fin l.length =>
    C.act (C.coxeter.wordProd (l.reverse.take j.val))
      (l.reverse.get ⟨j.val, by simpa only [List.length_reverse] using j.isLt⟩)

/-- Literal2.5.16 multiplication map, before inversion-list counting. -/
def ReducedWordProduct : Prop :=
  ∀ l : List b.support, C.coxeter.IsReduced l →
    ∃ hmem : ∀ x : (j : Fin (reversedSuffixRoots C l).length) →
        C.rootGroup ((reversedSuffixRoots C l).get j),
      rootFactorProduct C (reversedSuffixRoots C l) x ∈
        C.inversionU (C.coxeter.wordProd l),
      Function.Bijective (inversionFactorMap C (C.coxeter.wordProd l)
        (reversedSuffixRoots C l) hmem)

/-- Pure Weyl/root dictionary from2.2.7, preferably proved internally.
It is separate from the group multiplication theorem. -/
def ReducedWordInversionDictionary : Prop :=
  ∀ l : List b.support, C.coxeter.IsReduced l →
    (reversedSuffixRoots C l).Nodup ∧
    (∀ a : I, a ∈ reversedSuffixRoots C l ↔
      b.IsPos a ∧ ¬ b.IsPos (C.act (C.coxeter.wordProd l) a)) ∧
    (reversedSuffixRoots C l).length = C.coxeter.length (C.coxeter.wordProd l)

/-- Fixed ORIGINAL base, with Carter's U*L product order.
Identification of these generated-root subgroups with the source parabolics
is a separate authentic source dictionary, not a caller-chosen label. -/
structure StandardLeviFacts : Prop where
  full_normal (J : Finset I) (hJ : J ⊆ b.support) :
    ((C.radical b J).subgroupOf (C.parabolic b J)).Normal
  full_disjoint (J : Finset I) (hJ : J ⊆ b.support) :
    C.radical b J ⊓ C.levi J = ⊥
  full_product (J : Finset I) (hJ : J ⊆ b.support) :
    ∀ x : C.parabolic b J, ∃ u : C.radical b J, ∃ l : C.levi J,
      (x : G) = (u : G) * (l : G)
  local_normal (J K : Finset I) (hJK : J ⊆ K) (hK : K ⊆ b.support) :
    ((localRadical C b J K).subgroupOf (localParabolic C b J K)).Normal
  local_disjoint (J K : Finset I) (hJK : J ⊆ K) (hK : K ⊆ b.support) :
    localRadical C b J K ⊓ C.levi J = ⊥
  local_product (J K : Finset I) (hJK : J ⊆ K) (hK : K ⊆ b.support) :
    ∀ x : localParabolic C b J K,
      ∃ u : localRadical C b J K, ∃ l : C.levi J, (x : G) = (u : G) * (l : G)
  local_intersection (J K : Finset I) (hJK : J ⊆ K) (hK : K ⊆ b.support) :
    localParabolic C b J K = C.parabolic b J ⊓ C.levi K

/-- INTERNAL consequence interface: convert U*L to L*U by inversion/normality
and use the local intersection equality. Not a second proposed source input. -/
structure StandardLeviSplits : Prop where
  full (J : Finset I) (hJ : J ⊆ b.support) :
    LeviSplit (C.levi J) (C.radical b J)
  local_split (J K : Finset I) (hJK : J ⊆ K) (hK : K ⊆ b.support) :
    LeviSplit (C.levi J) (localRadical C b J K)
  local_le (J K : Finset I) (hJK : J ⊆ K) (hK : K ⊆ b.support) :
    localParabolic C b J K ≤ C.levi K

/-- Only the original-base subsystem longest choices are needed in these
fixed-base statements. Existence and uniqueness are still old Weyl facts. -/
structure StandardLongestChoices where
  value : Finset I → D.W
  in_subgroup (J : Finset I) (hJ : J ⊆ b.support) :
    value J ∈ Subgroup.closure {w | ∃ a ∈ J,
      w = C.rootWeyl.symm (RootPairing.weylGroup.ofIdx P a)}
  reverses (J : Finset I) (hJ : J ⊆ b.support) :
    ∀ a ∈ C.rootsIn J, b.IsPos a → ¬ b.IsPos (C.act (value J) a)

def standardWall (longest : StandardLongestChoices C) (J : Finset I) (a : I) : D.W :=
  longest.value (insert a J) * longest.value J

variable {d : ℕ}

def standardInflated (hgeo : StandardLeviSplits C) (J : Finset I)
    (hJ : J ⊆ b.support) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :
    Representation ℂ (C.parabolic b J) (Fin d → ℂ) :=
  ρ.comp (hgeo.full J hJ).projection

abbrev standardInducedSpace (hgeo : StandardLeviSplits C) (J : Finset I)
    (hJ : J ⊆ b.support) (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) :=
  Representation.coindV (C.parabolic b J).subtype (standardInflated C hgeo J hJ ρ)

def standardRankOneCharacter (hgeo : StandardLeviSplits C)
    (J : Finset I) (a : I) (hK : insert a J ⊆ b.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) : C.levi (insert a J) → ℂ :=
  inducedCharacterFunction ((localParabolic C b J (insert a J)).subgroupOf
    (C.levi (insert a J)))
    (fun x => ρ.character ((hgeo.local_split J (insert a J)
      (Finset.subset_insert a J) hK).projection
      (localInclusion C b J (insert a J) x)))

/-- Exact two constituents with multiplicity one, on the original larger Levi. -/
def ExactlyTwo (hgeo : StandardLeviSplits C) (J : Finset I) (a : I)
    (hK : insert a J ⊆ b.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) : Prop :=
  ∃ χ ψ : Irr (C.levi (insert a J)), χ ≠ ψ ∧
    standardRankOneCharacter C hgeo J a hK ρ = fun x => χ x + ψ x

def ExactlyTwoEqualDegrees (hgeo : StandardLeviSplits C) (J : Finset I) (a : I)
    (hK : insert a J ⊆ b.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) : Prop :=
  ∃ χ ψ : Irr (C.levi (insert a J)), χ ≠ ψ ∧ χ.degree = ψ.degree ∧
    standardRankOneCharacter C hgeo J a hK ρ = fun x => χ x + ψ x

/-- Fixed-original-base version of the printed rank-one constituent theorem.
No arbitrary-base or current Gamma identification appears here. -/
def FixedBaseTwoConstituents (hgeo : StandardLeviSplits C)
    (longest : StandardLongestChoices C) : Prop :=
  ∀ J : Finset I, ∀ a : I, a ∈ b.support → a ∉ J →
  ∀ hK : insert a J ⊆ b.support,
  ∀ d : ℕ, ∀ ρ : Representation ℂ (C.levi J) (Fin d → ℂ),
    Representation.IsIrreducible ρ → Cuspidal C J ρ →
    pairStabilizes C J ρ (standardWall C longest J a) →
    ExactlyTwo C hgeo J a hK ρ

/-- Raw operator value, retaining the inverse of the SAME representative.
This is a result predicate only, not a supplied operator or input witness. -/
def RawReverseAt (hgeo : StandardLeviSplits C)
    (J K : Finset I) (hJ : J ⊆ b.support)
    (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) (w : D.W) : Prop :=
  ∀ f : standardInducedSpace C hgeo J hJ ρ,
    RadicalAverageTranslationR14.theta (K := ℂ) (C.radical b J) (C.representative w)⁻¹
      (RadicalAverageTranslationR14.theta (K := ℂ) (C.radical b K) (C.representative w) f.val) =
      (Nat.card (C.inversionU w) : ℂ)⁻¹ • f.val

/-- DERIVED OLD corollary of10.5.1/3, not a verbatim source theorem.
The original base and actual nonstabilization condition are explicit. -/
def FixedBaseUnramifiedRawReverse (hgeo : StandardLeviSplits C)
    (longest : StandardLongestChoices C) : Prop :=
  ∀ J K : Finset I, ∀ hJ : J ⊆ b.support, K ⊆ b.support →
  ∀ a : I, a ∈ b.support → a ∉ J →
  ∀ d : ℕ, ∀ ρ : Representation ℂ (C.levi J) (Fin d → ℂ),
    Representation.IsIrreducible ρ → Cuspidal C J ρ →
    let w := standardWall C longest J a
    C.imageSimple w J = K → ¬ pairStabilizes C J ρ w →
    RawReverseAt C hgeo J K hJ ρ w

/-- DERIVED OLD corollary of10.5.1/2/3/5 with the literal two-constituent
degree condition. No off-Gamma, normalized inverse, or gallery hypothesis. -/
def FixedBaseEqualDegreeRawReverse (hgeo : StandardLeviSplits C)
    (longest : StandardLongestChoices C) : Prop :=
  ∀ J : Finset I, ∀ hJ : J ⊆ b.support,
  ∀ a : I, a ∈ b.support → a ∉ J →
  ∀ hK : insert a J ⊆ b.support,
  ∀ d : ℕ, ∀ ρ : Representation ℂ (C.levi J) (Fin d → ℂ),
    Representation.IsIrreducible ρ → Cuspidal C J ρ →
    let w := standardWall C longest J a
    w ^ 2 = 1 → pairStabilizes C J ρ w →
    ExactlyTwoEqualDegrees C hgeo J a hK ρ →
    RawReverseAt C hgeo J J hJ ρ w

/-- Candidate closed old-fact types. No declaration below inhabits one. -/
def RootTransporterSignature (p : ℕ) : Prop :=
  StructuralDomain C p → RootTransporterCorrespondence C

def ReducedWordProductSignature (p : ℕ) : Prop :=
  StructuralDomain C p → ReducedWordProduct C

def StandardLeviSignature (p : ℕ) : Prop :=
  StructuralDomain C p → StandardLeviFacts C

def FixedBaseTwoSignature (p : ℕ) : Prop :=
  StructuralDomain C p → ∀ hgeo : StandardLeviSplits C,
    ∀ longest : StandardLongestChoices C, FixedBaseTwoConstituents C hgeo longest

def FixedBaseUnramifiedSignature (p : ℕ) : Prop :=
  StructuralDomain C p → ∀ hgeo : StandardLeviSplits C,
    ∀ longest : StandardLongestChoices C, FixedBaseUnramifiedRawReverse C hgeo longest

def FixedBaseEqualDegreeSignature (p : ℕ) : Prop :=
  StructuralDomain C p → ∀ hgeo : StandardLeviSplits C,
    ∀ longest : StandardLongestChoices C, FixedBaseEqualDegreeRawReverse C hgeo longest

/-! Deliberately absent:
* any inhabitant of the above propositions;
* an all-base Levi or rank-one character input;
* an input identifying current Gamma with Carter's parameter Gamma;
* a normalized composition, period, desired D or arbitrary endomorphism B.
The already correctly scoped original-base G1/G2 definitions remain in the
parent unchanged. All derived package and manuscript lemmas remain to prove. -/

end Feit.CarterOriginalBaseFactProposalsR14
