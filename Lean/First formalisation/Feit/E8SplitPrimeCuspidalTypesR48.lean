import Feit.CharacterTypes

/-! E8 split-prime Step 1, using the already cited published classification.
The finite labels below encode positive simply-laced irreducible components
of rank at most eight. They do not construct root data. Bonnafe 4.6/4.9,
Table 1 supplies only a necessary list for the SAME nonidentity full-rank
centralizer; permissible characteristics may shorten that list. GM 3.2.22
supplies equality of split connected-centre ranks, and GM 4.4.28/4.5 supplies
the componentwise cuspidal list via the actual adjoint central-isotypy.
No assertion that finite centralizer points are literally a product is used.
This replaces the manuscript's D4+D4 lattice exclusion by a published-type
contradiction. Original source applicability remains separately recorded.
-/
set_option Elab.async false
namespace Feit.E8SplitPrimeCuspidalTypesR48

inductive Component where
  | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8
  | d4 | d5 | d6 | d7 | d8 | e6 | e7 | e8
  deriving DecidableEq

open Component

def componentRank : Component → ℕ
  | a1 => 1 | a2 => 2 | a3 => 3 | a4 => 4 | a5 => 5
  | a6 => 6 | a7 => 7 | a8 => 8
  | d4 => 4 | d5 => 5 | d6 => 6 | d7 => 7 | d8 => 8
  | e6 => 6 | e7 => 7 | e8 => 8

def rootCount : Component → ℕ
  | a1 => 2 | a2 => 6 | a3 => 12 | a4 => 20 | a5 => 30
  | a6 => 42 | a7 => 56 | a8 => 72
  | d4 => 24 | d5 => 40 | d6 => 60 | d7 => 84 | d8 => 112
  | e6 => 72 | e7 => 126 | e8 => 240

def semisimpleRank : List Component → ℕ
  | [] => 0
  | c :: cs => componentRank c + semisimpleRank cs

/-- Necessary GM cuspidal types; not an existence assertion in every characteristic. -/
def CuspidalComponent : Component → Prop
  | d4 | e6 | e7 | e8 => True
  | _ => False

inductive NonidentityNode where
  | one | two | three | four | five | six | seven | eight
  deriving DecidableEq

/-- E8 affine-node deletions 1 through 8 in the pinned Bonnafe diagram. -/
def nonidentityComponents : NonidentityNode → List Component
  | .one => [d8]
  | .two => [a8]
  | .three => [a7, a1]
  | .four => [a5, a2, a1]
  | .five => [a4, a4]
  | .six => [d5, a3]
  | .seven => [e6, a2]
  | .eight => [e7, a1]

theorem nonidentity_list_not_cuspidal (n : NonidentityNode) :
    ¬ (∀ c ∈ nonidentityComponents n, CuspidalComponent c) := by
  cases n <;> simp [nonidentityComponents, CuspidalComponent]

/-- The actual character cannot be cuspidal. The source clauses refer to its
same centralizer components, and no noncuspidality or proper-support input occurs. -/
theorem original_non_cuspidal
    {G : Type*} [Group G] (chi : Irr G) (cuspidal : Set (Irr G))
    (components : List Component) (centreRank : ℕ)
    (hrank : centreRank + semisimpleRank components = 8)
    (hBonnafe : semisimpleRank components = 8 →
      ∃ n, components = nonidentityComponents n)
    (hGM : chi ∈ cuspidal → centreRank = 0 ∧
      ∀ c ∈ components, CuspidalComponent c) :
    chi ∉ cuspidal := by
  intro hchi
  obtain ⟨hc, hcomponents⟩ := hGM hchi
  have hfull : semisimpleRank components = 8 := by omega
  obtain ⟨n, hn⟩ := hBonnafe hfull
  exact nonidentity_list_not_cuspidal n (by simpa only [← hn] using hcomponents)

theorem cuspidal_component_rank_ge_four (c : Component)
    (hc : CuspidalComponent c) : 4 ≤ componentRank c := by
  cases c <;> simp_all [CuspidalComponent, componentRank]

/-- The short proper-support rank deduction: there is at most one positive
cuspidal component. This does not yet identify it with its ambient Levi factor. -/
theorem proper_cuspidal_components (cs : List Component)
    (hcs : ∀ c ∈ cs, CuspidalComponent c)
    (hrank : semisimpleRank cs < 8) :
    cs = [] ∨ cs = [d4] ∨ cs = [e6] ∨ cs = [e7] := by
  cases cs with
  | nil => exact Or.inl rfl
  | cons c cs =>
    have hc : CuspidalComponent c := hcs c (by simp)
    cases cs with
    | nil =>
      cases c <;> simp_all [CuspidalComponent, componentRank, semisimpleRank]
    | cons d ds =>
      have hd : CuspidalComponent d := hcs d (by simp)
      have hc4 := cuspidal_component_rank_ge_four c hc
      have hd4 := cuspidal_component_rank_ge_four d hd
      simp only [semisimpleRank] at hrank
      omega

/-- A cuspidal component of rank below eight cannot be a proper full-rank
root subsystem of a different simply-laced component: compare root counts. -/
theorem equal_rank_ambient_component (c a : Component)
    (hc : CuspidalComponent c) (hproper : componentRank c < 8)
    (hrank : componentRank c = componentRank a)
    (hroots : rootCount c ≤ rootCount a) : a = c := by
  cases c <;> cases a <;>
    simp_all [CuspidalComponent, componentRank, rootCount]

#check nonidentity_list_not_cuspidal
#check original_non_cuspidal
#check proper_cuspidal_components
#check equal_rank_ambient_component
end Feit.E8SplitPrimeCuspidalTypesR48
