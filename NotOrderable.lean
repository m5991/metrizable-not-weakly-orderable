import Mathlib

/-!
# A complete metric space with a continuous weak selection that is not weakly orderable

For a Hausdorff space `X` consider the family `[X]ⁿ` of its subsets with exactly `n` points and the
family `F_n(X)` of its nonempty subsets with at most `n` points, with the Vietoris topology. A
continuous selection for such a family `D` is a continuous map `g : D → X` with `g S ∈ S` for every
`S`. A continuous weak selection is a continuous selection for `F_2(X)`.

Main result, `exists_complete_space`: there is a complete metric space `X` such that

* `F_2(X)` has a continuous selection;
* `[X]³` has no continuous selection;
* `X` is not weakly orderable: no linear order on `X` has an order topology that is contained in the
  topology of `X`.

Consequences: `question_48_metrizable` answers Question 48 in V. Gutev, *Extension of hyperspace
selections*, arXiv:2310.19085v2, for metrizable spaces. `weak_orderability_metrizable` says that a
metrizable space with a continuous weak selection need not be weakly orderable.

The sections follow the written proof (`PROOF.md`). Everything is proved from Mathlib. The last
lines print the axioms used.
-/

/-! ## Definitions

The next three definitions are copied unchanged from google-deepmind/formal-conjectures (Apache
License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

open TopologicalSpace Set

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def finiteFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.Nonempty ∧ s.encard ≤ n}

/-- `[X]ⁿ`: the subsets of `X` with exactly `n` points. -/
def exactFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.encard = n}

/-- `X` is weakly orderable: there is a linear order whose order topology is contained in the
topology of `X`. -/
def WeaklyOrderable (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ _ : LinearOrder X, t ≤ Preorder.topology X

open Topology Filter

/-! ## The proof -/

namespace ArcSpace

/-! ### Neighbourhoods in the hyperspace -/

section Topology

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

/-- `A` is contained in the union of the sets `V x`, `x ∈ S`, and meets each of them. -/
def Close (V : X → Set X) (S : Finset X) (A : Set X) : Prop :=
  (A ⊆ ⋃ x ∈ S, V x) ∧ ∀ x ∈ S, (A ∩ V x).Nonempty

theorem eventually_close {V : X → Set X} {S : Finset X} (hV : ∀ x, IsOpen (V x))
    (hx : ∀ x ∈ S, x ∈ V x) : ∀ᶠ A in 𝓝 (S : Set X), Close V S A := by
  have h1 : IsOpen (⋃ x ∈ S, V x) := isOpen_biUnion fun x _ => hV x
  have h2 : (S : Set X) ⊆ ⋃ x ∈ S, V x := fun x hxS => mem_iUnion₂.2 ⟨x, hxS, hx x hxS⟩
  have h3 : ∀ᶠ A in 𝓝 (S : Set X), ∀ x ∈ S, (A ∩ V x).Nonempty := by
    rw [Finset.eventually_all]
    intro x hxS
    exact (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hV x)).mem_nhds
      ⟨x, hxS, hx x hxS⟩
  filter_upwards [h1.powerset_vietoris.mem_nhds h2, h3] with A hA hA'
  exact ⟨hA, hA'⟩

theorem exists_close {R : Finset X} {O : Set (Set X)} (hO : O ∈ 𝓝 (R : Set X)) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x ∈ R, x ∈ W x) ∧ ∀ A, Close W R A → A ∈ O := by
  obtain ⟨O', hO'O, hO', hR⟩ := mem_nhds_iff.1 hO
  obtain ⟨B, hB, hvB, hBO⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hR hO'
  obtain ⟨u, ⟨hu, huo⟩, rfl⟩ := hB
  obtain ⟨h1, h2⟩ := hvB
  refine ⟨fun x => ⋂ U ∈ {U ∈ u | x ∈ U}, U, fun x => ?_, fun x _ => ?_,
    fun A hA => hO'O (hBO ⟨?_, ?_⟩)⟩
  · exact (hu.subset (Set.sep_subset _ _)).isOpen_biInter fun U hU => huo U hU.1
  · exact mem_iInter₂.2 fun U hU => hU.2
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hA.1 hy)
    obtain ⟨U, hU, hxU⟩ := h1 (Finset.mem_coe.2 hx)
    exact ⟨U, hU, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩
  · intro U hU
    obtain ⟨x, hx, hxU⟩ := h2 U hU
    obtain ⟨y, hy, hyx⟩ := hA.2 x (Finset.mem_coe.1 hx)
    exact ⟨y, hy, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩

/-- A relation that decides every pair of different points and is stable near every such pair gives
a continuous weak selection. -/
theorem hasSelection_two [T2Space X] [Nonempty X] (R : X → X → Prop)
    (htot : ∀ p q, p ≠ q → (R p q ↔ ¬ R q p))
    (hopen : ∀ p q, p ≠ q → R p q → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V, R p' q') : HasSelection (finiteFamily X 2) := by
  classical
  -- every set in the family is `{a, b}` with `a = b` or `R a b`
  have h1 : ∀ A ∈ finiteFamily X 2, ∃ a b, A = {a, b} ∧ (a = b ∨ R a b) := by
    rintro A ⟨hne, hA⟩
    rcases hA.lt_or_eq with h | h
    · have h3 : A.encard ≤ 1 := by
        have h4 : A.Finite := Set.finite_of_encard_le_coe hA
        rw [h4.encard_eq_coe_toFinset_card] at h ⊢
        norm_cast at h ⊢
        omega
      obtain ⟨a, rfl⟩ := Set.encard_eq_one.1 (h3.antisymm (Set.one_le_encard_iff_nonempty.2 hne))
      exact ⟨a, a, by simp, Or.inl rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.1 (by simpa using h)
      by_cases hR : R a b
      · exact ⟨a, b, rfl, Or.inr hR⟩
      · exact ⟨b, a, Set.pair_comm a b, Or.inr ((htot b a hab.symm).2 hR)⟩
  have h2 : ∀ A : Set X, ∃ a, A ∈ finiteFamily X 2 → ∃ b, A = {a, b} ∧ (a = b ∨ R a b) := by
    intro A
    by_cases hA : A ∈ finiteFamily X 2
    · obtain ⟨a, b, h⟩ := h1 A hA
      exact ⟨a, fun _ => ⟨b, h⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hA⟩
  choose f hf using h2
  have hmem : ∀ A ∈ finiteFamily X 2, f A ∈ A := by
    intro A hA
    obtain ⟨b, hAb, -⟩ := hf A hA
    have h3 : f A ∈ ({f A, b} : Set X) := Set.mem_insert _ _
    rwa [← hAb] at h3
  refine ⟨f, ?_, hmem⟩
  · intro A hA
    obtain ⟨b, hAb, hab⟩ := hf A hA
    set a := f A with ha
    rw [ContinuousWithinAt, tendsto_nhds]
    intro O hO haO
    rw [← ha] at haO
    have key : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ U ⊆ O ∧
        ∀ p ∈ U, ∀ q ∈ V, p = q ∨ (¬ R q p) ∨ a = b := by
      by_cases h : a = b
      · exact ⟨O, O, hO, hO, haO, h ▸ haO, subset_rfl, fun _ _ _ _ => Or.inr (Or.inr h)⟩
      · obtain ⟨U, V, hU, hV, hpU, hqV, h3⟩ := hopen a b h (hab.resolve_left h)
        refine ⟨U ∩ O, V, hU.inter hO, hV, ⟨hpU, haO⟩, hqV, inter_subset_right, ?_⟩
        intro p hp q hq
        by_cases hpq : p = q
        · exact Or.inl hpq
        · exact Or.inr (Or.inl ((htot p q hpq).1 (h3 p hp.1 q hq)))
    obtain ⟨U, V, hU, hV, haU, hbV, hUO, h3⟩ := key
    by_cases h : a = b
    · -- a one-point set
      have hAO : (({a} : Finset X) : Set X) = A := by rw [hAb, ← h]; simp
      have h4 := eventually_close (V := fun _ => O) (S := {a}) (fun _ => hO) (by simpa using haO)
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      simpa using hA'.1 (hmem A' hA'D)
    · obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbV₀, hd⟩ := t2_separation h
      have hAO : (({a, b} : Finset X) : Set X) = A := by rw [hAb]; simp
      have h4 := eventually_close (V := fun x => if x = a then U ∩ U₀ else if x = b then V ∩ V₀
        else univ) (S := {a, b}) (fun x => by
          split_ifs
          · exact hU.inter hU₀
          · exact hV.inter hV₀
          · exact isOpen_univ) (by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp [haU, haU₀]
          · rw [Finset.mem_singleton] at hx
            subst hx
            simp [Ne.symm h, hbV, hbV₀])
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      obtain ⟨b', hb', hR'⟩ := hf A' hA'D
      set a' := f A' with ha'
      have hUV : ∀ z ∈ A', z ∈ U ∩ U₀ ∨ z ∈ V ∩ V₀ := by
        intro z hz
        have := hA'.1 hz
        simpa [Ne.symm h] using this
      have hU' : ∃ z ∈ A', z ∈ U ∩ U₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 a (by simp)
        exact ⟨z, hz, by simpa using hz'⟩
      have hV' : ∃ z ∈ A', z ∈ V ∩ V₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 b (by simp)
        exact ⟨z, hz, by simpa [Ne.symm h] using hz'⟩
      have hdis : ∀ z, z ∈ U ∩ U₀ → z ∈ V ∩ V₀ → False := fun z h1 h2 =>
        Set.disjoint_left.1 hd h1.2 h2.2
      rcases hUV a' (hmem A' hA'D) with h5 | h5
      · exact hUO h5.1
      · exfalso
        obtain ⟨z, hz, hzU⟩ := hU'
        rw [hb'] at hz
        rcases hz with rfl | hz
        · exact hdis _ hzU h5
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have hne : a' ≠ z := by rintro h6; exact hdis z hzU (h6 ▸ h5)
          rcases h3 z hzU.1 a' h5.1 with h6 | h6 | h6
          · exact hne h6.symm
          · exact h6 (hR'.resolve_left hne)
          · exact h h6

/-! ### Spaces with a rotation of order three -/

theorem isOpen_lt_of_order {Y : Type*} [LinearOrder Y] {u v : X → Y}
    (hu : @Continuous X Y _ (Preorder.topology Y) u)
    (hv : @Continuous X Y _ (Preorder.topology Y) v) :
    IsOpen {p | u p < v p} := by
  let := Preorder.topology Y
  have : OrderTopology Y := ⟨rfl⟩
  exact isOpen_lt hu hv

section Rotation

variable {g : X → X} (hg : Continuous g) (h3 : ∀ p, g (g (g p)) = p) (hne : ∀ p, g p ≠ p)
include hg h3 hne

/-- A continuous selection for the sets with three points chooses one point from every orbit. -/
theorem exists_section_of_selection [T2Space X] (h : HasSelection (exactFamily X 3)) :
    ∃ A : Set X, IsOpen A ∧ (∀ p, p ∈ A ∨ g p ∈ A ∨ g (g p) ∈ A) ∧ ∀ p, p ∈ A → g p ∉ A := by
  classical
  obtain ⟨f, hf, hfm⟩ := h
  have hne' : ∀ p, g (g p) ≠ p := fun p hp => hne p (by
    have h4 := congrArg g hp
    rw [h3] at h4
    exact h4.symm)
  let S : X → Finset X := fun p => {p, g p, g (g p)}
  have hS : ∀ p, (S p : Set X) ∈ exactFamily X 3 := by
    intro p
    change (S p : Set X).encard = 3
    rw [Set.encard_eq_three]
    exact ⟨p, g p, g (g p), (hne p).symm, (hne' p).symm, (hne (g p)).symm, by simp [S]⟩
  have hSg : ∀ p, S (g p) = S p := by
    intro p
    ext x
    simp only [S, h3 p, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hmem : ∀ p, f (S p) = p ∨ f (S p) = g p ∨ f (S p) = g (g p) := by
    intro p
    have := hfm _ (hS p)
    simpa [S] using this
  refine ⟨{p | f (S p) = p}, ?_, fun p => ?_, fun p hp hp' => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨O₁, V₁, hO₁, hV₁, hpO₁, hpV₁, hd₁⟩ := t2_separation (hne p).symm
    obtain ⟨O₂, V₂, hO₂, hV₂, hpO₂, hpV₂, hd₂⟩ := t2_separation (hne' p).symm
    have h4 : ∀ᶠ B in 𝓝 (S p : Set X), B ∈ exactFamily X 3 → f B ∈ O₁ ∩ O₂ := by
      have h5 := hf _ (hS p)
      have h6 := h5 ((hO₁.inter hO₂).mem_nhds
        (by rw [show f (S p) = p from hp]; exact ⟨hpO₁, hpO₂⟩))
      rw [Filter.mem_map, mem_nhdsWithin_iff_eventually] at h6
      exact h6
    obtain ⟨W, hW, hpW, h5⟩ := exists_close h4
    have h6 : p ∈ W p := hpW p (by simp [S])
    have h7 : g p ∈ W (g p) := hpW _ (by simp [S])
    have h8 : g (g p) ∈ W (g (g p)) := hpW _ (by simp [S])
    have h9 := hg.continuousAt (x := p)
    have h10 := (hg.comp hg).continuousAt (x := p)
    filter_upwards [(hW p).mem_nhds h6, h9.preimage_mem_nhds ((hW _).mem_nhds h7),
      h10.preimage_mem_nhds ((hW _).mem_nhds h8), h9.preimage_mem_nhds (hV₁.mem_nhds hpV₁),
      h10.preimage_mem_nhds (hV₂.mem_nhds hpV₂)] with q q1 q2 q3 q4 q5
    have h11 : f (S q) ∈ O₁ ∩ O₂ := by
      refine h5 _ ⟨?_, ?_⟩ (hS q)
      · intro x hx
        simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_iUnion₂.2 ⟨p, by simp [S], q1⟩
        · exact mem_iUnion₂.2 ⟨g p, by simp [S], q2⟩
        · exact mem_iUnion₂.2 ⟨g (g p), by simp [S], q3⟩
      · intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨q, by simp [S], q1⟩
        · exact ⟨g q, by simp [S], q2⟩
        · exact ⟨g (g q), by simp [S], q3⟩
    rcases hmem q with h12 | h12 | h12
    · exact h12
    · rw [h12] at h11
      exact absurd q4 (Set.disjoint_left.1 hd₁ h11.1)
    · rw [h12] at h11
      exact absurd q5 (Set.disjoint_left.1 hd₂ h11.2)
  · rcases hmem p with h4 | h4 | h4
    · exact Or.inl h4
    · exact Or.inr (Or.inl (by change f (S (g p)) = g p; rw [hSg, h4]))
    · exact Or.inr (Or.inr (by change f (S (g (g p))) = g (g p); rw [hSg, hSg, h4]))
  · change f (S (g p)) = g p at hp'
    rw [hSg, show f (S p) = p from hp] at hp'
    exact hne p hp'.symm

/-- So does a linear order whose order topology is coarser than the topology. -/
theorem exists_section_of_order (h : WeaklyOrderable X) :
    ∃ A : Set X, IsOpen A ∧ (∀ p, p ∈ A ∨ g p ∈ A ∨ g (g p) ∈ A) ∧ ∀ p, p ∈ A → g p ∉ A := by
  obtain ⟨o, ho⟩ := h
  have hlt : ∀ {u v : X → X}, Continuous u → Continuous v → IsOpen {p | u p < v p} := by
    intro u v hu hv
    have h4 : ∀ {u : X → X}, Continuous u → @Continuous X X _ (Preorder.topology X) u :=
      fun hu => continuous_le_rng ho hu
    exact isOpen_lt_of_order (h4 hu) (h4 hv)
  have hgg := hg.comp hg
  refine ⟨{p | p < g p} ∩ {p | p < g (g p)}, (hlt continuous_id hg).inter (hlt continuous_id hgg),
    fun p => ?_, fun p hp hp' => ?_⟩
  · have h5 := hne p
    have h6 := hne (g p)
    have h7 := hne (g (g p))
    rw [h3] at h7
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h3]
    rcases lt_or_gt_of_ne h5 with h8 | h8 <;> rcases lt_or_gt_of_ne h6 with h9 | h9 <;>
      rcases lt_or_gt_of_ne h7 with h10 | h10 <;>
      first
        | tauto
        | exact absurd (h10.trans (h9.trans h8)) (lt_irrefl _)
        | exact absurd (h8.trans (h9.trans h10)) (lt_irrefl _)
  · have h5 : g p < g (g (g p)) := hp'.2
    rw [h3] at h5
    exact lt_asymm hp.1 h5

end Rotation

end Topology


/-! ### The space (Section 2 of the written proof) -/

/-- The points of the space. A vertex `(x, j)` is the point with `l = r = x`, `c = j`, `t = 0`. The
points with `l < r` form the arcs: `c` is the colour of the arc at `l`, and `t ∈ [0, 1]` is the
position on the arc. At the end `r` the arc has the colour `c + 1`. -/
@[ext]
structure Pt where
  l : ℝ
  r : ℝ
  c : ZMod 3
  t : ℝ
  le : l ≤ r
  t0 : 0 ≤ t
  t1 : t ≤ 1
  vert : l = r → t = 0

namespace Pt

/-- The two vertices at the ends of an arc. -/
def E : Bool → Pt → ℝ × ZMod 3
  | false, p => (p.l, p.c)
  | true, p => (p.r, p.c + 1)

/-- The distances to the two ends: there is a gap of length `r - l` at both ends. -/
def δ : Bool → Pt → ℝ
  | false, p => p.t + (p.r - p.l)
  | true, p => 1 - p.t + (p.r - p.l)

/-- Two points on the same arc, or the same vertex twice. -/
def Same (p q : Pt) : Prop := p.l = q.l ∧ p.r = q.r ∧ p.c = q.c

open Classical in
/-- The distance through the end `a` of `p` and the end `b` of `q`. -/
noncomputable def via (p q : Pt) (a b : Bool) : ℝ :=
  if E a p = E b q then min 1 (δ a p + δ b q) else 1

open Classical in
/-- The metric. -/
noncomputable def d (p q : Pt) : ℝ :=
  if Same p q then |p.t - q.t| else
    min (min (via p q false false) (via p q false true))
      (min (via p q true false) (via p q true true))

theorem δ_nonneg (a : Bool) (p : Pt) : 0 ≤ δ a p := by
  have h1 := p.le; have h2 := p.t0; have h3 := p.t1
  cases a <;> simp only [δ] <;> linarith

theorem one_le_add (p : Pt) {a b : Bool} (h : a ≠ b) : 1 ≤ δ a p + δ b p := by
  have h1 := p.le
  cases a <;> cases b <;> simp only [δ] <;> first | exact absurd rfl h | linarith

theorem zmod_ne (a : ZMod 3) : a + 1 ≠ a := by revert a; decide

theorem d_le_one (p q : Pt) : d p q ≤ 1 := by
  have h1 := p.t0; have h2 := p.t1; have h3 := q.t0; have h4 := q.t1
  unfold d
  split_ifs with h
  · rw [abs_le]; constructor <;> linarith
  · refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
    unfold via
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

theorem d_same {p q : Pt} (h : Same p q) : d p q = |p.t - q.t| := ite_eq_left h

theorem d_le {p q : Pt} {a b : Bool} (h : E a p = E b q) : d p q ≤ δ a p + δ b q := by
  have h1 := p.t0; have h2 := p.t1; have h3 := q.t0; have h4 := q.t1
  have h5 := p.le; have h6 := q.le
  by_cases hs : Same p q
  · rw [d_same hs]
    obtain ⟨-, -, hc⟩ := hs
    rw [abs_le]
    cases a <;> cases b <;> simp only [E, Prod.mk.injEq] at h <;> simp only [δ]
    · constructor <;> linarith
    · exact absurd (h.2.symm.trans hc) (zmod_ne _)
    · exact absurd (h.2.trans hc.symm) (zmod_ne _)
    · constructor <;> linarith
  · have h7 : via p q a b ≤ δ a p + δ b q := by
      unfold via
      rw [ite_eq_left h]
      exact min_le_right _ _
    refine le_trans ?_ h7
    unfold d
    rw [ite_eq_right hs]
    cases a <;> cases b
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

theorem d_cases (p q : Pt) : d p q = 1 ∨ (Same p q ∧ d p q = |p.t - q.t|) ∨
    ∃ a b, E a p = E b q ∧ d p q = δ a p + δ b q := by
  by_cases hs : Same p q
  · exact Or.inr (Or.inl ⟨hs, d_same hs⟩)
  · have h1 : ∃ a b, d p q = via p q a b := by
      unfold d
      rw [ite_eq_right hs]
      rcases min_choice (min (via p q false false) (via p q false true))
        (min (via p q true false) (via p q true true)) with h | h <;> rw [h]
      · rcases min_choice (via p q false false) (via p q false true) with h | h <;> rw [h]
        · exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
      · rcases min_choice (via p q true false) (via p q true true) with h | h <;> rw [h]
        · exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
    obtain ⟨a, b, h⟩ := h1
    unfold via at h
    split_ifs at h with h2
    · rcases min_choice 1 (δ a p + δ b q) with h3 | h3 <;> rw [h3] at h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨a, b, h2, h⟩)
    · exact Or.inl h

theorem d_nonneg (p q : Pt) : 0 ≤ d p q := by
  rcases d_cases p q with h | ⟨-, h⟩ | ⟨a, b, -, h⟩ <;> rw [h]
  · exact zero_le_one
  · exact abs_nonneg _
  · exact add_nonneg (δ_nonneg _ _) (δ_nonneg _ _)

theorem Same.symm {p q : Pt} (h : Same p q) : Same q p := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Same.E {p q : Pt} (h : Same p q) (a : Bool) : E a p = E a q := by
  cases a <;> simp [Pt.E, h.1, h.2.1, h.2.2]

theorem Same.δ_le {p q : Pt} (h : Same p q) (a : Bool) : δ a p ≤ δ a q + |p.t - q.t| := by
  have h1 := abs_le.1 (le_refl |p.t - q.t|)
  cases a <;> simp only [Pt.δ, h.1, h.2.1] <;> linarith

theorem d_symm_le (p q : Pt) : d p q ≤ d q p := by
  rcases d_cases q p with h | ⟨hs, h⟩ | ⟨a, b, he, h⟩ <;> rw [h]
  · exact d_le_one _ _
  · rw [d_same hs.symm, abs_sub_comm]
  · rw [add_comm]; exact d_le he.symm

theorem d_triangle (p q s : Pt) : d p s ≤ d p q + d q s := by
  have h0 := d_le_one p s
  rcases d_cases p q with h | ⟨hs, h⟩ | ⟨a, b, he, h⟩
  · have := d_nonneg q s; linarith
  · rcases d_cases q s with h' | ⟨hs', h'⟩ | ⟨a', b', he', h'⟩
    · have := d_nonneg p q; linarith
    · rw [h, h', d_same ⟨hs.1.trans hs'.1, hs.2.1.trans hs'.2.1, hs.2.2.trans hs'.2.2⟩]
      exact abs_sub_le _ _ _
    · have h1 := d_le ((hs.E a').trans he')
      have h2 := hs.δ_le a'
      linarith
  · rcases d_cases q s with h' | ⟨hs', h'⟩ | ⟨a', b', he', h'⟩
    · have := d_nonneg p q; linarith
    · have h1 := d_le (he.trans (hs'.E b))
      have h2 := hs'.symm.δ_le b
      rw [abs_sub_comm] at h2
      linarith
    · by_cases hb : b = a'
      · subst hb
        have h1 := d_le (he.trans he')
        have h2 := δ_nonneg b q
        linarith
      · have h1 := one_le_add q hb
        have h2 := δ_nonneg a p
        have h3 := δ_nonneg b' s
        linarith

theorem eq_of_δ {p : Pt} {a : Bool} (h : δ a p ≤ 0) : a = false ∧ p.l = p.r := by
  have h1 := p.le; have h2 := p.t0; have h3 := p.t1
  cases a <;> simp only [δ] at h
  · exact ⟨rfl, by linarith⟩
  · have h4 : p.l = p.r := by linarith
    have := p.vert h4
    linarith

theorem eq_of_d {p q : Pt} (h : d p q = 0) : p = q := by
  rcases d_cases p q with h' | ⟨hs, h'⟩ | ⟨a, b, he, h'⟩ <;> rw [h] at h'
  · exact absurd h' zero_ne_one
  · exact Pt.ext hs.1 hs.2.1 hs.2.2 (sub_eq_zero.1 (abs_eq_zero.1 h'.symm))
  · have h1 := δ_nonneg a p
    have h2 := δ_nonneg b q
    obtain ⟨rfl, h3⟩ := eq_of_δ (p := p) (a := a) (by linarith)
    obtain ⟨rfl, h4⟩ := eq_of_δ (p := q) (a := b) (by linarith)
    simp only [E, Prod.mk.injEq] at he
    exact Pt.ext he.1 (by rw [← h3, ← h4, he.1]) he.2 (by rw [p.vert h3, q.vert h4])

noncomputable instance : MetricSpace Pt where
  dist := d
  dist_self p := by rw [d_same ⟨rfl, rfl, rfl⟩]; simp
  dist_comm p q := le_antisymm (d_symm_le p q) (d_symm_le q p)
  dist_triangle := d_triangle
  eq_of_dist_eq_zero := eq_of_d

theorem dist_def (p q : Pt) : dist p q = d p q := rfl

/-! ### The weak selection (Section 4 of the written proof) -/

/-- `x` is an end of the interval of `p`. -/
def Touch (p : Pt) (x : ℝ) : Prop := x = p.l ∨ x = p.r

open Classical in
/-- The colour of `p` at its end `x`. -/
noncomputable def lab (p : Pt) (x : ℝ) : ZMod 3 := if x = p.l then p.c else p.c + 1

/-- Points close to a vertex. -/
theorem of_dist_vertex {p q : Pt} (hp : p.l = p.r) {ε : ℝ} (hε : ε ≤ 1) (h : dist q p < ε) :
    q.Touch p.l ∧ q.lab p.l = p.c ∧ q.r - q.l < ε := by
  have h0 : 0 < ε := dist_nonneg.trans_lt h
  rw [dist_def] at h
  rcases d_cases q p with h' | ⟨hs, h'⟩ | ⟨a, b, he, h'⟩ <;> rw [h'] at h
  · exact absurd h (not_lt.2 hε)
  · refine ⟨Or.inl hs.1.symm, by rw [lab, ite_eq_left hs.1.symm, hs.2.2], ?_⟩
    rw [hs.1, hs.2.1, hp, sub_self]
    exact h0
  · have h1 := δ_nonneg a q
    have h2 := q.le; have h3 := q.t0; have h4 := q.t1
    cases b
    · have h5 : δ false p = 0 := by simp [δ, p.vert hp, hp]
      rw [h5, add_zero] at h
      cases a <;> simp only [E, Prod.mk.injEq] at he <;> simp only [δ] at h
      · exact ⟨Or.inl he.1.symm, by rw [lab, ite_eq_left he.1.symm, he.2], by linarith⟩
      · have h6 : q.l ≠ q.r := by
          intro h6
          have := q.vert h6
          linarith
        refine ⟨Or.inr he.1.symm, ?_, by linarith⟩
        rw [lab, ite_eq_right (by rw [← he.1]; exact h6.symm), he.2]
    · exfalso
      have h5 : δ true p = 1 := by simp [δ, p.vert hp, hp]
      linarith

/-- Points close to a point of an arc. -/
theorem of_dist_arc {p q : Pt} {ε : ℝ} (hε : ε ≤ 1) (hp : ε ≤ p.r - p.l) (h : dist q p < ε) :
    Same q p ∧ |q.t - p.t| < ε := by
  rw [dist_def] at h
  rcases d_cases q p with h' | ⟨hs, h'⟩ | ⟨a, b, he, h'⟩ <;> rw [h'] at h
  · exact absurd h (not_lt.2 hε)
  · exact ⟨hs, h⟩
  · exfalso
    have h1 := δ_nonneg a q
    have h2 := p.t0; have h3 := p.t1
    have h4 : p.r - p.l ≤ δ b p := by cases b <;> simp only [δ] <;> linarith
    linarith

/-- At a common end the colour of `q` follows the colour of `p`. -/
def Turn (p q : Pt) : Prop := ∃ x, p.Touch x ∧ q.Touch x ∧ q.lab x = p.lab x + 1

/-- The rule for two points without different colours at a common end: disjoint intervals are
compared as sets of numbers, otherwise the shorter interval comes first. -/
def Rest (p q : Pt) : Prop :=
  p.r < q.l ∨ (¬ q.r < p.l ∧ (p.r - p.l < q.r - q.l ∨
    (p.r - p.l = q.r - q.l ∧ (p.l < q.l ∨ (p.l = q.l ∧ p.t < q.t)))))

/-- `p` is chosen from `{p, q}`. -/
def First (p q : Pt) : Prop := Turn p q ∨ (¬ Turn q p ∧ Rest p q)

/-- The difference of the colours does not depend on the common end. -/
theorem lab_diff {p q : Pt} {x y : ℝ} (hx : p.Touch x) (hx' : q.Touch x) (hy : p.Touch y)
    (hy' : q.Touch y) : q.lab x - p.lab x = q.lab y - p.lab y := by
  have h1 := p.le; have h2 := q.le
  by_cases hxy : x = y
  · rw [hxy]
  · have h3 : ∀ s : Pt, s.Touch x → s.Touch y → x < y → s.lab x = s.c ∧ s.lab y = s.c + 1 := by
      intro s hx hy hlt
      have h4 := s.le
      have h5 : x = s.l := by
        rcases hx with h | h
        · exact h
        · rcases hy with h' | h' <;> linarith
      exact ⟨by rw [lab, ite_eq_left h5],
        by rw [lab, ite_eq_right (by rw [← h5]; exact Ne.symm hxy)]⟩
    have h3' : ∀ s : Pt, s.Touch x → s.Touch y → y < x → s.lab x = s.c + 1 ∧ s.lab y = s.c := by
      intro s hx hy hlt
      have h4 := s.le
      have h5 : y = s.l := by
        rcases hy with h | h
        · exact h
        · rcases hx with h' | h' <;> linarith
      exact ⟨by rw [lab, ite_eq_right (by rw [← h5]; exact hxy)], by rw [lab, ite_eq_left h5]⟩
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [(h3 p hx hy h).1, (h3 p hx hy h).2, (h3 q hx' hy' h).1, (h3 q hx' hy' h).2]; ring
    · rw [(h3' p hx hy h).1, (h3' p hx hy h).2, (h3' q hx' hy' h).1, (h3' q hx' hy' h).2]; ring

theorem zmod_two : (1 : ZMod 3) ≠ -1 := by decide

theorem zmod_cases (a b : ZMod 3) (h : a ≠ b) : b = a + 1 ∨ a = b + 1 := by
  revert a b; decide

theorem Turn.asymm {p q : Pt} (h : Turn p q) : ¬ Turn q p := by
  rintro ⟨y, hy, hy', h2⟩
  obtain ⟨x, hx, hx', h1⟩ := h
  have h3 := lab_diff hx hx' hy' hy
  rw [h1, h2] at h3
  exact zmod_two (by linear_combination h3)

theorem turn_or {p q : Pt} (hl : p.l = q.l) (hc : p.c ≠ q.c) : Turn p q ∨ Turn q p := by
  have hs : ∀ s : Pt, s.lab s.l = s.c := fun s => ite_eq_left rfl
  rcases zmod_cases _ _ hc with h | h
  · exact Or.inl ⟨p.l, Or.inl rfl, Or.inl hl, by rw [hs p, hl, hs q, h]⟩
  · exact Or.inr ⟨p.l, Or.inl hl, Or.inl rfl, by rw [hs p, hl, hs q, h]⟩

theorem first_total {p q : Pt} (h : p ≠ q) : First p q ↔ ¬ First q p := by
  by_cases h1 : Turn p q
  · exact iff_of_true (Or.inl h1) fun h2 => h2.elim h1.asymm fun h3 => h3.1 h1
  by_cases h2 : Turn q p
  · exact iff_of_false (fun h3 => h3.elim h1 fun h4 => h4.1 h2) fun h3 => h3 (Or.inl h2)
  have h3 : ∀ a b : Pt, ¬ Turn a b → ¬ Turn b a → (First a b ↔ Rest a b) := fun a b h h' =>
    ⟨fun h3 => h3.elim (fun h4 => absurd h4 h) fun h4 => h4.2, fun h3 => Or.inr ⟨h', h3⟩⟩
  rw [h3 p q h1 h2, h3 q p h2 h1]
  have h4 := p.le; have h5 := q.le
  unfold Rest
  by_cases h6 : p.l = q.l ∧ p.r = q.r ∧ p.t = q.t
  · exfalso
    exact (turn_or h6.1 fun hc => h (Pt.ext h6.1 h6.2.1 hc h6.2.2)).elim h1 h2
  · constructor
    · rintro (h7 | ⟨h7, h8 | ⟨h8, h9 | ⟨h9, h10⟩⟩⟩) (h7' | ⟨h7', h8' | ⟨h8', h9' | ⟨h9', h10'⟩⟩⟩)
      all_goals first | exact h7 h7' | exact h7' h7 | linarith
    · intro h7
      push Not at h7
      obtain ⟨h7, h8⟩ := h7
      by_cases h9 : p.r < q.l
      · exact Or.inl h9
      · obtain ⟨h10, h11⟩ := h8 (not_lt.1 h9)
        refine Or.inr ⟨not_lt.2 h7, ?_⟩
        rcases h10.lt_or_eq with h12 | h12
        · exact Or.inl h12
        · refine Or.inr ⟨h12, ?_⟩
          obtain ⟨h13, h14⟩ := h11 h12.symm
          rcases h13.lt_or_eq with h15 | h15
          · exact Or.inl h15
          · refine Or.inr ⟨h15, lt_of_le_of_ne (h14 h15.symm) fun h16 => h6 ⟨h15, ?_, h16⟩⟩
            linarith

theorem Touch.le {p : Pt} {x : ℝ} (h : p.Touch x) : p.l ≤ x ∧ x ≤ p.r := by
  have := p.le
  rcases h with rfl | rfl
  · exact ⟨le_rfl, this⟩
  · exact ⟨this, le_rfl⟩

theorem first_of_turn {p q : Pt} {x : ℝ} (hp : p.Touch x) (hq : q.Touch x)
    (h : q.lab x = p.lab x + 1) : First p q := Or.inl ⟨x, hp, hq, h⟩

theorem first_of_lt {p q : Pt} (h : p.r < q.l) : First p q := by
  refine Or.inr ⟨?_, Or.inl h⟩
  rintro ⟨x, hx, hx', -⟩
  linarith [hx.le.1, hx'.le.2]

theorem first_of_inside {p q : Pt} (h : q.l < p.l) (h' : p.r < q.r) : First p q := by
  have h1 := p.le
  refine Or.inr ⟨?_, Or.inr ⟨by linarith, Or.inl (by linarith)⟩⟩
  rintro ⟨x, hx, hx', -⟩
  rcases hx with rfl | rfl
  · linarith [hx'.le.1]
  · linarith [hx'.le.2]

theorem first_of_short {p q : Pt} {x : ℝ} (hp : p.Touch x) (hq : q.Touch x)
    (h : q.lab x = p.lab x) (hl : p.r - p.l < q.r - q.l) : First p q := by
  refine Or.inr ⟨?_, Or.inr ⟨by linarith [hp.le.1, hq.le.2], Or.inl hl⟩⟩
  rintro ⟨y, hy, hy', h1⟩
  have h2 := lab_diff hp hq hy' hy
  rw [h, h1, sub_self] at h2
  have : (1 : ZMod 3) = 0 := by linear_combination h2
  revert this
  decide

/-- The choice from a vertex and a point of an arc is stable. -/
theorem stable_vertex_arc {p q : Pt} (hp : p.l = p.r) (hq : q.l < q.r) :
    (∃ ε > 0, ∀ p' q', dist p' p < ε → dist q' q < ε → First p' q') ∨
      ∃ ε > 0, ∀ p' q', dist p' p < ε → dist q' q < ε → First q' p' := by
  have hQ : ∀ {q' : Pt}, Same q' q → ∀ x, q.Touch x → q'.Touch x ∧ q'.lab x = q.lab x := by
    rintro q' ⟨h1, h2, h3⟩ x hx
    refine ⟨by unfold Touch; rw [h1, h2]; exact hx, by unfold lab; rw [h1, h3]⟩
  by_cases hT : q.Touch p.l
  · by_cases hc : q.lab p.l = p.c
    · left
      refine ⟨min 1 (q.r - q.l), lt_min one_pos (sub_pos.2 hq), fun p' q' h1 h2 => ?_⟩
      obtain ⟨h3, h4, h5⟩ := of_dist_vertex hp (min_le_left _ _) h1
      obtain ⟨h6, -⟩ := of_dist_arc (min_le_left _ _) (min_le_right _ _) h2
      obtain ⟨h7, h8⟩ := hQ h6 _ hT
      refine first_of_short h3 h7 (by rw [h8, h4, hc]) ?_
      rw [h6.1, h6.2.1]
      exact h5.trans_le (min_le_right _ _)
    · rcases zmod_cases _ _ (Ne.symm hc) with h | h
      · left
        refine ⟨min 1 (q.r - q.l), lt_min one_pos (sub_pos.2 hq), fun p' q' h1 h2 => ?_⟩
        obtain ⟨h3, h4, -⟩ := of_dist_vertex hp (min_le_left _ _) h1
        obtain ⟨h6, -⟩ := of_dist_arc (min_le_left _ _) (min_le_right _ _) h2
        obtain ⟨h7, h8⟩ := hQ h6 _ hT
        exact first_of_turn h3 h7 (by rw [h8, h4, h])
      · right
        refine ⟨min 1 (q.r - q.l), lt_min one_pos (sub_pos.2 hq), fun p' q' h1 h2 => ?_⟩
        obtain ⟨h3, h4, -⟩ := of_dist_vertex hp (min_le_left _ _) h1
        obtain ⟨h6, -⟩ := of_dist_arc (min_le_left _ _) (min_le_right _ _) h2
        obtain ⟨h7, h8⟩ := hQ h6 _ hT
        exact first_of_turn h7 h3 (by rw [h8, h4, h])
  · have h0 : p.l ≠ q.l ∧ p.l ≠ q.r := not_or.1 hT
    rcases lt_or_gt_of_ne h0.1 with h | h
    · left
      refine ⟨min (min 1 (q.r - q.l)) (q.l - p.l), lt_min (lt_min one_pos (sub_pos.2 hq))
        (sub_pos.2 h), fun p' q' h1 h2 => ?_⟩
      obtain ⟨h3, -, h5⟩ := of_dist_vertex hp ((min_le_left _ _).trans (min_le_left _ _)) h1
      obtain ⟨h6, -⟩ := of_dist_arc ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_left _ _).trans (min_le_right _ _)) h2
      have h7 := h5.trans_le (min_le_right _ _)
      exact first_of_lt (by rw [h6.1]; linarith [h3.le.1])
    · rcases lt_or_gt_of_ne h0.2 with h' | h'
      · left
        refine ⟨min (min 1 (q.r - q.l)) (min (p.l - q.l) (q.r - p.l)), lt_min (lt_min one_pos
          (sub_pos.2 hq)) (lt_min (sub_pos.2 h) (sub_pos.2 h')), fun p' q' h1 h2 => ?_⟩
        obtain ⟨h3, -, h5⟩ := of_dist_vertex hp ((min_le_left _ _).trans (min_le_left _ _)) h1
        obtain ⟨h6, -⟩ := of_dist_arc ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_left _ _).trans (min_le_right _ _)) h2
        have h7 := h5.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have h8 := h5.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        exact first_of_inside (by rw [h6.1]; linarith [h3.le.2])
          (by rw [h6.2.1]; linarith [h3.le.1])
      · right
        refine ⟨min (min 1 (q.r - q.l)) (p.l - q.r), lt_min (lt_min one_pos (sub_pos.2 hq))
          (sub_pos.2 h'), fun p' q' h1 h2 => ?_⟩
        obtain ⟨h3, -, h5⟩ := of_dist_vertex hp ((min_le_left _ _).trans (min_le_left _ _)) h1
        obtain ⟨h6, -⟩ := of_dist_arc ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_left _ _).trans (min_le_right _ _)) h2
        have h7 := h5.trans_le (min_le_right _ _)
        exact first_of_lt (by rw [h6.2.1]; linarith [h3.le.2])

/-- The choice from every pair of points is stable. -/
theorem stable {p q : Pt} (hpq : p ≠ q) :
    (∃ ε > 0, ∀ p' q', dist p' p < ε → dist q' q < ε → First p' q') ∨
      ∃ ε > 0, ∀ p' q', dist p' p < ε → dist q' q < ε → First q' p' := by
  rcases p.le.eq_or_lt with hp | hp <;> rcases q.le.eq_or_lt with hq | hq
  · -- two vertices
    rcases lt_trichotomy p.l q.l with h | h | h
    · left
      refine ⟨min 1 ((q.l - p.l) / 2), lt_min one_pos (by linarith), fun p' q' h1 h2 => ?_⟩
      obtain ⟨h3, -, h5⟩ := of_dist_vertex hp (min_le_left _ _) h1
      obtain ⟨h6, -, h8⟩ := of_dist_vertex hq (min_le_left _ _) h2
      have h9 := h5.trans_le (min_le_right _ _)
      have h10 := h8.trans_le (min_le_right _ _)
      exact first_of_lt (by linarith [h3.le.1, h6.le.2])
    · have hc : p.c ≠ q.c := fun hc => hpq (Pt.ext h (by rw [← hp, ← hq, h]) hc
        (by rw [p.vert hp, q.vert hq]))
      rcases zmod_cases _ _ hc with h' | h'
      · left
        refine ⟨1, one_pos, fun p' q' h1 h2 => ?_⟩
        obtain ⟨h3, h4, -⟩ := of_dist_vertex hp le_rfl h1
        obtain ⟨h6, h7, -⟩ := of_dist_vertex hq le_rfl h2
        rw [← h] at h6 h7
        exact first_of_turn h3 h6 (by rw [h4, h7, h'])
      · right
        refine ⟨1, one_pos, fun p' q' h1 h2 => ?_⟩
        obtain ⟨h3, h4, -⟩ := of_dist_vertex hp le_rfl h1
        obtain ⟨h6, h7, -⟩ := of_dist_vertex hq le_rfl h2
        rw [← h] at h6 h7
        exact first_of_turn h6 h3 (by rw [h4, h7, h'])
    · right
      refine ⟨min 1 ((p.l - q.l) / 2), lt_min one_pos (by linarith), fun p' q' h1 h2 => ?_⟩
      obtain ⟨h3, -, h5⟩ := of_dist_vertex hp (min_le_left _ _) h1
      obtain ⟨h6, -, h8⟩ := of_dist_vertex hq (min_le_left _ _) h2
      have h9 := h5.trans_le (min_le_right _ _)
      have h10 := h8.trans_le (min_le_right _ _)
      exact first_of_lt (by linarith [h3.le.2, h6.le.1])
  · exact stable_vertex_arc hp hq
  · rcases stable_vertex_arc hq hp with ⟨ε, hε, h⟩ | ⟨ε, hε, h⟩
    · exact Or.inr ⟨ε, hε, fun p' q' h1 h2 => h q' p' h2 h1⟩
    · exact Or.inl ⟨ε, hε, fun p' q' h1 h2 => h q' p' h2 h1⟩
  · -- two points of arcs
    by_cases hs : Same p q
    · have ht : p.t ≠ q.t := fun ht => hpq (Pt.ext hs.1 hs.2.1 hs.2.2 ht)
      have key : ∀ a b : Pt, a.l < a.r → Same a b → a.t < b.t → ∃ ε > 0, ∀ a' b',
          dist a' a < ε → dist b' b < ε → First a' b' := by
        intro a b ha hs ht
        refine ⟨min (min 1 (a.r - a.l)) ((b.t - a.t) / 2), lt_min (lt_min one_pos (sub_pos.2 ha))
          (by linarith), fun a' b' h1 h2 => ?_⟩
        obtain ⟨h3, h4⟩ := of_dist_arc ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_left _ _).trans (min_le_right _ _)) h1
        obtain ⟨h5, h6⟩ := of_dist_arc ((min_le_left _ _).trans (min_le_left _ _))
          (by rw [← hs.1, ← hs.2.1]; exact (min_le_left _ _).trans (min_le_right _ _)) h2
        have h7 := abs_lt.1 (h4.trans_le (min_le_right _ _))
        have h8 := abs_lt.1 (h6.trans_le (min_le_right _ _))
        have h9 : a'.l = b'.l := h3.1.trans (hs.1.trans h5.1.symm)
        have h10 : a'.r = b'.r := h3.2.1.trans (hs.2.1.trans h5.2.1.symm)
        have h11 : a'.c = b'.c := h3.2.2.trans (hs.2.2.trans h5.2.2.symm)
        have h12 := b'.le
        refine Or.inr ⟨?_, Or.inr ⟨by rw [h9]; exact not_lt.2 h12, Or.inr ⟨by rw [h9, h10],
          Or.inr ⟨h9, by linarith⟩⟩⟩⟩
        rintro ⟨x, -, -, h13⟩
        have h14 : a'.lab x = b'.lab x := by unfold lab; rw [h9, h11]
        rw [h14] at h13
        exact zmod_ne _ h13.symm
      rcases lt_or_gt_of_ne ht with h | h
      · exact Or.inl (key p q hp hs h)
      · obtain ⟨ε, hε, h1⟩ := key q p hq hs.symm h
        exact Or.inr ⟨ε, hε, fun p' q' h2 h3 => h1 q' p' h3 h2⟩
    · have key : ∀ a b : Pt, ¬ Same a b → First a b → ∀ a' b', Same a' a → Same b' b →
          First a' b' := by
        intro a b hs h a' b' h1 h2
        have e1 : ∀ {s s' : Pt}, Same s' s →
            ∀ x, (s'.Touch x ↔ s.Touch x) ∧ s'.lab x = s.lab x := by
          rintro s s' ⟨h1, h2, h3⟩ x
          exact ⟨by unfold Touch; rw [h1, h2], by unfold lab; rw [h1, h3]⟩
        have e2 : ∀ {s s' u u' : Pt}, Same s' s → Same u' u → (Turn s' u' ↔ Turn s u) := by
          intro s s' u u' h1 h2
          refine exists_congr fun x => ?_
          rw [(e1 h1 x).1, (e1 h1 x).2, (e1 h2 x).1, (e1 h2 x).2]
        by_cases hT : Turn a b
        · exact Or.inl ((e2 h1 h2).2 hT)
        · obtain ⟨h, h'⟩ := h.resolve_left hT
          refine Or.inr ⟨fun h3 => h ((e2 h2 h1).1 h3), ?_⟩
          unfold Rest at h' ⊢
          rw [h1.1, h1.2.1, h2.1, h2.2.1]
          rcases h' with h3 | ⟨h3, h4 | ⟨h4, h5 | ⟨h5, -⟩⟩⟩
          · exact Or.inl h3
          · exact Or.inr ⟨h3, Or.inl h4⟩
          · exact Or.inr ⟨h3, Or.inr ⟨h4, Or.inl h5⟩⟩
          · exact absurd (turn_or h5 fun hc => hs ⟨h5, by linarith, hc⟩) (not_or.2 ⟨hT, h⟩)
      by_cases h : First p q
      · refine Or.inl ⟨min (min 1 (p.r - p.l)) (q.r - q.l), lt_min (lt_min one_pos (sub_pos.2 hp))
          (sub_pos.2 hq), fun p' q' h1 h2 => key p q hs h p' q' ?_ ?_⟩
        · exact (of_dist_arc ((min_le_left _ _).trans (min_le_left _ _))
            ((min_le_left _ _).trans (min_le_right _ _)) h1).1
        · exact (of_dist_arc ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _) h2).1
      · have h' : First q p := (first_total hpq.symm).2 h
        refine Or.inr ⟨min (min 1 (p.r - p.l)) (q.r - q.l), lt_min (lt_min one_pos (sub_pos.2 hp))
          (sub_pos.2 hq), fun p' q' h1 h2 => key q p (fun h => hs h.symm) h' q' p' ?_ ?_⟩
        · exact (of_dist_arc ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _) h2).1
        · exact (of_dist_arc ((min_le_left _ _).trans (min_le_left _ _))
            ((min_le_left _ _).trans (min_le_right _ _)) h1).1

/-- The space has a continuous weak selection. -/
theorem hasSelection_two : HasSelection (finiteFamily Pt 2) := by
  have : Nonempty Pt := ⟨⟨0, 0, 0, 0, le_rfl, le_rfl, zero_le_one, fun _ => rfl⟩⟩
  refine ArcSpace.hasSelection_two First (fun p q h => first_total h) fun p q hpq h => ?_
  rcases stable hpq with ⟨ε, hε, h1⟩ | ⟨ε, hε, h1⟩
  · exact ⟨Metric.ball p ε, Metric.ball q ε, Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self hε, Metric.mem_ball_self hε, fun p' hp' q' hq' => h1 p' q' hp' hq'⟩
  · exact absurd (h1 p q (by simpa using hε) (by simpa using hε)) ((first_total hpq).1 h)

/-! ### No selection for the sets with three points (Section 3 of the written proof) -/

/-- The rotation of the colours. -/
def turn (p : Pt) : Pt := { p with c := p.c + 1 }

theorem turn_turn_turn (p : Pt) : p.turn.turn.turn = p := by
  refine Pt.ext rfl rfl ?_ rfl
  change p.c + 1 + 1 + 1 = p.c
  have : ∀ a : ZMod 3, a + 1 + 1 + 1 = a := by decide
  exact this _

theorem turn_ne (p : Pt) : p.turn ≠ p := fun h => zmod_ne p.c (congrArg Pt.c h)

theorem dist_turn_le (p q : Pt) : dist p.turn q.turn ≤ dist p q := by
  rw [dist_def, dist_def]
  rcases d_cases p q with h | ⟨hs, h⟩ | ⟨a, b, he, h⟩ <;> rw [h]
  · exact d_le_one _ _
  · exact (d_same (p := p.turn) (q := q.turn) ⟨hs.1, hs.2.1, by simp [turn, hs.2.2]⟩).le
  · have h1 : ∀ (a : Bool) (s : Pt), E a s.turn = ((E a s).1, (E a s).2 + 1) := by
      intro a s; cases a <;> rfl
    have h2 : ∀ (a : Bool) (s : Pt), δ a s.turn = δ a s := by intro a s; cases a <;> rfl
    have h3 := d_le (p := p.turn) (q := q.turn) (a := a) (b := b) (by rw [h1, h1, he])
    rwa [h2, h2] at h3

theorem continuous_turn : Continuous turn :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by simpa using dist_turn_le p q).continuous

/-- The arc with the ends `x` and `y` and the colour `c`. -/
def arc {x y : ℝ} (h : x < y) (c : ZMod 3) (t : Set.Icc (0 : ℝ) 1) : Pt :=
  ⟨x, y, c, t, h.le, t.2.1, t.2.2, fun h' => absurd h' h.ne⟩

theorem continuous_arc {x y : ℝ} (h : x < y) (c : ZMod 3) : Continuous (arc h c) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    rw [dist_def, d_same (p := arc h c s) (q := arc h c t) ⟨rfl, rfl, rfl⟩]
    simp [arc, Subtype.dist_eq, Real.dist_eq]).continuous

/-- The vertex `(x, c)`. -/
def vtx (x : ℝ) (c : ZMod 3) : Pt := ⟨x, x, c, 0, le_rfl, le_rfl, zero_le_one, fun _ => rfl⟩

/-- Every open set `A` that contains exactly one point of every orbit leads to a contradiction. -/
theorem no_section {A : Set Pt} (hA : IsOpen A)
    (h1 : ∀ p : Pt, p ∈ A ∨ p.turn ∈ A ∨ p.turn.turn ∈ A)
    (h2 : ∀ p : Pt, p ∈ A → p.turn ∉ A) : False := by
  have hcl : IsClopen A := by
    refine ⟨⟨?_⟩, hA⟩
    have : Aᶜ = turn ⁻¹' A ∪ (turn ∘ turn) ⁻¹' A := by
      ext p
      constructor
      · intro hp
        exact (h1 p).resolve_left hp
      · rintro (hp | hp) hp'
        · exact h2 p hp' hp
        · have h3 := h2 _ hp
          exact h3 (by change p.turn.turn.turn ∈ A; rwa [turn_turn_turn])
    rw [this]
    exact (hA.preimage continuous_turn).union (hA.preimage (continuous_turn.comp continuous_turn))
  have h3 : ∀ x : ℝ, ∃ c : ZMod 3, ∃ N : ℕ, Metric.ball (vtx x c) (1 / (N + 1)) ⊆ A := by
    intro x
    have h4 : ∃ c, vtx x c ∈ A := by
      rcases h1 (vtx x 0) with h | h | h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    obtain ⟨c, hc⟩ := h4
    obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 hA _ hc
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨c, N, (Metric.ball_subset_ball hN.le).trans h5⟩
  choose s N h3 using h3
  obtain ⟨x, y, ⟨hs, hN, hfl⟩, hxy⟩ : ∃ x y : ℝ, (s x = s y ∧ N x = N y ∧
      ⌊x * (N x + 1)⌋ = ⌊y * (N y + 1)⌋) ∧ x < y := by
    have h2 := not_injective_uncountable_countable
      fun x : ℝ => (s x, N x, ⌊x * ((N x : ℝ) + 1)⌋)
    unfold Function.Injective at h2
    push Not at h2
    obtain ⟨x, y, h3, h4⟩ := h2
    simp only [Prod.mk.injEq] at h3
    rcases lt_or_gt_of_ne h4 with h | h
    · exact ⟨x, y, h3, h⟩
    · exact ⟨y, x, ⟨h3.1.symm, h3.2.1.symm, h3.2.2.symm⟩, h⟩
  have hclose : y - x < 1 / ((N x : ℝ) + 1) := by
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    have h3 : (0 : ℝ) < N x + 1 := by positivity
    rw [← hN, ← sub_mul, abs_mul, abs_of_pos h3, abs_sub_comm, abs_of_pos (sub_pos.2 hxy)] at h2
    rwa [lt_div_iff₀ h3]
  -- the arc that starts near `(x, s x)`
  have h4 : arc hxy (s x) ⟨0, le_rfl, zero_le_one⟩ ∈ A := by
    refine h3 x ?_
    rw [Metric.mem_ball, dist_def]
    refine (d_le (a := false) (b := false) (by simp [E, arc, vtx])).trans_lt ?_
    simpa [δ, arc, vtx] using hclose
  have h5 : arc hxy (s x) ⟨1, zero_le_one, le_rfl⟩ ∈ A := by
    have h6 : IsClopen (arc hxy (s x) ⁻¹' A) := hcl.preimage (continuous_arc hxy (s x))
    rcases isClopen_iff.1 h6 with h7 | h7
    · exact absurd h4 (by simpa using Set.eq_empty_iff_forall_notMem.1 h7 ⟨0, le_rfl, zero_le_one⟩)
    · exact Set.eq_univ_iff_forall.1 h7 ⟨1, zero_le_one, le_rfl⟩
  -- the arc that ends near `(y, s y)`
  have h6 : arc hxy (s y - 1) ⟨1, zero_le_one, le_rfl⟩ ∈ A := by
    refine h3 y ?_
    rw [Metric.mem_ball, dist_def]
    refine (d_le (a := true) (b := false) (by simp [E, arc, vtx])).trans_lt ?_
    rw [← hN]
    simpa [δ, arc, vtx] using hclose
  refine h2 _ h6 ?_
  have h7 : (arc hxy (s y - 1) ⟨1, zero_le_one, le_rfl⟩).turn =
      arc hxy (s x) ⟨1, zero_le_one, le_rfl⟩ := by
    simp [arc, turn, hs]
  rwa [h7]

/-! ### The metric is complete (Lemma 1 of the written proof) -/

theorem dist_vtx_le (p : Pt) (a : Bool) : dist p (vtx (E a p).1 (E a p).2) ≤ δ a p := by
  have h := d_le (p := p) (q := vtx (E a p).1 (E a p).2) (a := a) (b := false) rfl
  simpa [δ, vtx, dist_def] using h

theorem eq_of_dist_vtx {v w : ℝ × ZMod 3} (h : dist (vtx v.1 v.2) (vtx w.1 w.2) < 1) : v = w := by
  obtain ⟨h1, h2, -⟩ := of_dist_vertex (p := vtx w.1 w.2) (q := vtx v.1 v.2) rfl le_rfl h
  have h3 : w.1 = v.1 := by simpa [Touch, vtx] using h1
  have h4 : v.2 = w.2 := by simpa [lab, vtx, h3] using h2
  exact Prod.ext h3.symm h4

instance : CompleteSpace Pt := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  by_cases H : ∃ M, ∀ n ≥ M, Same (u n) (u M)
  · -- from some point on the sequence stays on one arc or at one vertex
    obtain ⟨M, hM⟩ := H
    have h1 : ∀ m n, dist (u (m + M)) (u (n + M)) = |(u (m + M)).t - (u (n + M)).t| := by
      intro m n
      have h2 := hM (m + M) (Nat.le_add_left _ _)
      have h3 := hM (n + M) (Nat.le_add_left _ _)
      exact d_same ⟨h2.1.trans h3.1.symm, h2.2.1.trans h3.2.1.symm, h2.2.2.trans h3.2.2.symm⟩
    have h2 : CauchySeq fun n => (u (n + M)).t := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [Real.dist_eq, ← h1]
      exact hN _ (hm.le.trans (Nat.le_add_right _ _)) _ (hn.le.trans (Nat.le_add_right _ _))
    obtain ⟨τ, hτ⟩ := cauchySeq_tendsto_of_complete h2
    have h3 : 0 ≤ τ := ge_of_tendsto' hτ fun n => (u (n + M)).t0
    have h4 : τ ≤ 1 := le_of_tendsto' hτ fun n => (u (n + M)).t1
    have h5 : (u M).l = (u M).r → τ = 0 := by
      intro h
      refine tendsto_nhds_unique hτ (tendsto_const_nhds.congr fun n => ?_)
      have h6 := hM (n + M) (Nat.le_add_left _ _)
      exact ((u (n + M)).vert (by rw [h6.1, h6.2.1, h])).symm
    refine ⟨⟨(u M).l, (u M).r, (u M).c, τ, (u M).le, h3, h4, h5⟩, ?_⟩
    rw [← tendsto_add_atTop_iff_nat M, tendsto_iff_dist_tendsto_zero]
    have h6 := (tendsto_iff_dist_tendsto_zero.1 hτ)
    refine h6.congr fun n => ?_
    rw [Real.dist_eq]
    have h7 := hM (n + M) (Nat.le_add_left _ _)
    exact (d_same (p := u (n + M)) (q := ⟨(u M).l, (u M).r, (u M).c, τ, (u M).le, h3, h4, h5⟩)
      ⟨h7.1, h7.2.1, h7.2.2⟩).symm
  · -- otherwise it converges to a vertex
    push Not at H
    have h1 : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∃ a, δ a (u m) < ε := by
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu (min ε 1) (lt_min hε one_pos)
      refine ⟨M, fun m hm => ?_⟩
      obtain ⟨n, hn, hs⟩ := H m
      have h2 := hM n (hm.le.trans hn) m hm
      rw [dist_def] at h2
      rcases d_cases (u n) (u m) with h | ⟨h, -⟩ | ⟨a, b, -, h⟩
      · rw [h] at h2
        exact absurd h2 (not_lt.2 (min_le_right _ _))
      · exact absurd h hs
      · rw [h] at h2
        have h3 := δ_nonneg a (u n)
        exact ⟨b, by linarith [h2.trans_le (min_le_left _ _)]⟩
    obtain ⟨M₁, hM₁⟩ := h1 (1 / 4) (by norm_num)
    obtain ⟨M₂, hM₂⟩ := Metric.cauchySeq_iff.1 hu (1 / 4) (by norm_num)
    obtain ⟨a₀, h2⟩ := hM₁ (max M₁ M₂) (le_max_left _ _)
    refine ⟨vtx (E a₀ (u (max M₁ M₂))).1 (E a₀ (u (max M₁ M₂))).2, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₃, hM₃⟩ := h1 (min ε (1 / 4)) (lt_min hε (by norm_num))
    refine ⟨max (max M₁ M₂) M₃, fun m hm => ?_⟩
    obtain ⟨a, h3⟩ := hM₃ m ((le_max_right _ _).trans hm)
    have h4 := dist_vtx_le (u m) a
    have h5 := dist_vtx_le (u (max M₁ M₂)) a₀
    have h6 := hM₂ m ((le_max_right _ _).trans ((le_max_left _ _).trans hm)) (max M₁ M₂)
      (le_max_right _ _)
    have h7 : E a (u m) = E a₀ (u (max M₁ M₂)) := by
      refine eq_of_dist_vtx ?_
      have h8 := dist_triangle4 (vtx (E a (u m)).1 (E a (u m)).2) (u m) (u (max M₁ M₂))
        (vtx (E a₀ (u (max M₁ M₂))).1 (E a₀ (u (max M₁ M₂))).2)
      rw [dist_comm _ (u m)] at h8
      have h9 := h3.trans_le (min_le_right _ _)
      linarith
    rw [← h7]
    exact h4.trans_lt (h3.trans_le (min_le_left _ _))

end Pt

/-! ### The results -/

/-- There is a complete metric space with a continuous weak selection such that the sets with
exactly three points have no continuous selection. The space is not weakly orderable. -/
theorem exists_complete_space : ∃ (X : Type) (_ : MetricSpace X), CompleteSpace X ∧
    HasSelection (finiteFamily X 2) ∧ ¬ HasSelection (exactFamily X 3) ∧ ¬ WeaklyOrderable X := by
  refine ⟨Pt, inferInstance, inferInstance, Pt.hasSelection_two, fun h => ?_, fun h => ?_⟩
  · obtain ⟨A, hA, h1, h2⟩ := exists_section_of_selection Pt.continuous_turn Pt.turn_turn_turn
      Pt.turn_ne h
    exact Pt.no_section hA h1 h2
  · obtain ⟨A, hA, h1, h2⟩ := exists_section_of_order Pt.continuous_turn Pt.turn_turn_turn
      Pt.turn_ne h
    exact Pt.no_section hA h1 h2

/-- The answer to Question 48 for metrizable spaces is negative. -/
theorem question_48_metrizable : ¬ ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X],
    HasSelection (finiteFamily X 2) → HasSelection (exactFamily X 3) := by
  intro h
  obtain ⟨X, _, -, h1, h2, -⟩ := exists_complete_space
  exact h2 (h X h1)

/-- A metrizable space with a continuous weak selection need not be weakly orderable. -/
theorem weak_orderability_metrizable : ¬ ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X],
    HasSelection (finiteFamily X 2) → WeaklyOrderable X := by
  intro h
  obtain ⟨X, _, -, h1, -, h2⟩ := exists_complete_space
  exact h2 (h X h1)

end ArcSpace

#print axioms ArcSpace.exists_complete_space
#print axioms ArcSpace.question_48_metrizable
#print axioms ArcSpace.weak_orderability_metrizable
