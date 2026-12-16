import HereditaryFinset
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Tactic.Tauto

/-! Stage 4 draft. Uses the classical Mathlib shattering cardinality theorem.
    The new content is the additive bridge. Not locally compiled. -/

open scoped BigOperators
namespace SmallLayer
namespace Cube

/-- Binary encoding with the highest coordinate most significant. -/
def bitCode (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2^i

theorem cube_subset_closed {n : ℕ} {s t : Finset ℕ}
    (hs : s ∈ cubeSets n) (ht : t ⊆ s) : t ∈ cubeSets n := by
  exact mem_cubeSets.mpr (fun i hi => mem_cubeSets.mp hs i (ht hi))

theorem cube_insert_code {n : ℕ} {s : Finset ℕ} (hs : s ∈ cubeSets n) :
    bitCode (insert n s) = 2^n + bitCode s := by
  simp only [bitCode, Finset.sum_insert (cubeSets_not_mem hs)]

theorem bitCode_lt : ∀ n : ℕ, ∀ s ∈ cubeSets n, bitCode s < 2^n := by
  intro n
  induction n with
  | zero =>
      intro s hs
      have h : s = ∅ := by
        have hc : cubeSets 0 = {∅} := by simp [cubeSets]
        rwa [hc, Finset.mem_singleton] at hs
      simp [h, bitCode]
  | succ n ih =>
      intro s hs
      rw [cubeSets_succ, Finset.mem_union] at hs
      rw [pow_succ]
      rcases hs with hs | hs
      · have h := ih s hs
        omega
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        rw [cube_insert_code ht]
        have h := ih t ht
        omega

theorem bitCode_inj : ∀ n : ℕ, ∀ s ∈ cubeSets n, ∀ t ∈ cubeSets n,
    bitCode s = bitCode t → s = t := by
  intro n
  induction n with
  | zero =>
      intro s hs t ht _
      have h : cubeSets 0 = {∅} := by simp [cubeSets]
      rw [h, Finset.mem_singleton] at hs ht
      exact hs.trans ht.symm
  | succ n ih =>
      intro s hs t ht he
      rw [cubeSets_succ, Finset.mem_union] at hs ht
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · exact ih s hs t ht he
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
        rw [cube_insert_code hv] at he
        have h := bitCode_lt n s hs
        omega
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
        rw [cube_insert_code hu] at he
        have h := bitCode_lt n t ht
        omega
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
        rw [cube_insert_code hu, cube_insert_code hv] at he
        have huv : bitCode u = bitCode v := by omega
        rw [ih u hu v hv huv]

/-- Sum and size, with no restrictions on signed integer weights. -/
def sumWeight (w : ℕ → ℤ) (s : Finset ℕ) : ℤ := ∑ i ∈ s, w i

def tagged (w : ℕ → ℤ) (s : Finset ℕ) : ℕ × ℤ := (s.card, sumWeight w s)

def taggedSupport (n : ℕ) (w : ℕ → ℤ) : Finset (ℕ × ℤ) :=
  (cubeSets n).image (tagged w)

def untaggedSupport (n : ℕ) (w : ℕ → ℤ) : Finset ℤ :=
  (cubeSets n).image (sumWeight w)

/-- All restrictions on which tagged sums are injective. -/
noncomputable def independentSets (n : ℕ) (w : ℕ → ℤ) : Finset (Finset ℕ) := by
  classical
  exact (cubeSets n).filter (fun U => ∀ A ⊆ U, ∀ B ⊆ U,
    tagged w A = tagged w B → A = B)

theorem mem_independentSets {n : ℕ} {w : ℕ → ℤ} {U : Finset ℕ} :
    U ∈ independentSets n w ↔ U ∈ cubeSets n ∧
      ∀ A ⊆ U, ∀ B ⊆ U, tagged w A = tagged w B → A = B := by
  classical
  simp only [independentSets, Finset.mem_filter]

theorem independent_subset_cube (n : ℕ) (w : ℕ → ℤ) :
    independentSets n w ⊆ cubeSets n := by
  intro U hU
  exact (mem_independentSets.mp hU).1

theorem independent_down (n : ℕ) (w : ℕ → ℤ) :
    ∀ J U : Finset ℕ, J ⊆ U → U ∈ independentSets n w → J ∈ independentSets n w := by
  intro J U hJU hU
  obtain ⟨hUc, hI⟩ := mem_independentSets.mp hU
  refine mem_independentSets.mpr ⟨cube_subset_closed hUc hJU, ?_⟩
  intro A hA B hB he
  exact hI A (hA.trans hJU) B (hB.trans hJU) he

theorem independent_empty (n : ℕ) (w : ℕ → ℤ) :
    (∅ : Finset ℕ) ∈ independentSets n w := by
  refine mem_independentSets.mpr ⟨mem_cubeSets.mpr (by simp), ?_⟩
  intro A hA B hB _
  have hAe : A = ∅ := Finset.Subset.antisymm hA (Finset.empty_subset A)
  have hBe : B = ∅ := Finset.Subset.antisymm hB (Finset.empty_subset B)
  exact hAe.trans hBe.symm

/-- Every tagged fibre is represented by its minimum binary code. -/
noncomputable def canonicalSets (n : ℕ) (w : ℕ → ℤ) : Finset (Finset ℕ) := by
  classical
  exact (cubeSets n).filter (fun X => ∀ Y ∈ cubeSets n,
    tagged w Y = tagged w X → bitCode X ≤ bitCode Y)

theorem mem_canonicalSets {n : ℕ} {w : ℕ → ℤ} {X : Finset ℕ} :
    X ∈ canonicalSets n w ↔ X ∈ cubeSets n ∧
      ∀ Y ∈ cubeSets n, tagged w Y = tagged w X → bitCode X ≤ bitCode Y := by
  classical
  simp only [canonicalSets, Finset.mem_filter]

theorem canonical_exists (n : ℕ) (w : ℕ → ℤ) (z : ℕ × ℤ)
    (hz : z ∈ taggedSupport n w) :
    ∃ X ∈ canonicalSets n w, tagged w X = z := by
  classical
  let F := (cubeSets n).filter (fun X => tagged w X = z)
  let B := F.image bitCode
  obtain ⟨Y, hY, hYz⟩ := Finset.mem_image.mp hz
  have hB : B.Nonempty := ⟨bitCode Y, Finset.mem_image.mpr
    ⟨Y, Finset.mem_filter.mpr ⟨hY,hYz⟩, rfl⟩⟩
  obtain ⟨X,hX,hXmin⟩ := Finset.mem_image.mp (Finset.min'_mem B hB)
  obtain ⟨hXc,hXz⟩ := Finset.mem_filter.mp hX
  refine ⟨X,mem_canonicalSets.mpr ⟨hXc,?_⟩,hXz⟩
  intro T hT hTe
  have hTz : tagged w T = z := hTe.trans hXz
  have hTb : bitCode T ∈ B := Finset.mem_image.mpr
    ⟨T,Finset.mem_filter.mpr ⟨hT,hTz⟩,rfl⟩
  rw [hXmin]
  exact Finset.min'_le B _ hTb

theorem canonical_card (n : ℕ) (w : ℕ → ℤ) :
    (canonicalSets n w).card = (taggedSupport n w).card := by
  classical
  have hi : Set.InjOn (tagged w) (↑(canonicalSets n w) : Set (Finset ℕ)) := by
    intro X hX Y hY he
    obtain ⟨hXc,hXm⟩ := mem_canonicalSets.mp hX
    obtain ⟨hYc,hYm⟩ := mem_canonicalSets.mp hY
    exact bitCode_inj n X hXc Y hYc (le_antisymm (hXm Y hYc he.symm) (hYm X hXc he))
  have he : (canonicalSets n w).image (tagged w) = taggedSupport n w := by
    ext z
    constructor
    · intro hz
      obtain ⟨X,hX,hXe⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨X,(mem_canonicalSets.mp hX).1,hXe⟩
    · intro hz
      exact Finset.mem_image.mpr (canonical_exists n w z hz)
  rw [← he, Finset.card_image_of_injOn hi]

/-- Replacing the trace inside U leaves the outside part unchanged. -/
theorem trace_split (X U A : Finset ℕ) (hA : U ∩ X = A) :
    (X \ U) ∪ A = X := by
  ext i
  rw [← hA]
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem trace_disjoint (X U B : Finset ℕ) (hB : B ⊆ U) :
    Disjoint (X \ U) B := by
  apply Finset.disjoint_left.mpr
  intro i hi hb
  exact (Finset.mem_sdiff.mp hi).2 (hB hb)

theorem tagged_union (w : ℕ → ℤ) (X Y : Finset ℕ) (h : Disjoint X Y) :
    tagged w (X ∪ Y) = (X.card + Y.card, sumWeight w X + sumWeight w Y) := by
  simp only [tagged, sumWeight, Finset.card_union_of_disjoint h, Finset.sum_union h]

theorem bitCode_union (X Y : Finset ℕ) (h : Disjoint X Y) :
    bitCode (X ∪ Y) = bitCode X + bitCode Y := by
  exact Finset.sum_union h

/-- No shattered set can contain two different equal-tagged subsets.
    The greater-code trace is replaced by the smaller one. -/
theorem shattered_independent (n : ℕ) (w : ℕ → ℤ) (U : Finset ℕ)
    (hU : (canonicalSets n w).Shatters U) : U ∈ independentSets n w := by
  classical
  obtain ⟨X,hX,hUX⟩ := hU.exists_superset
  have hUc := cube_subset_closed (mem_canonicalSets.mp hX).1 hUX
  refine mem_independentSets.mpr ⟨hUc,?_⟩
  have forbid : ∀ A ⊆ U, ∀ B ⊆ U, tagged w A = tagged w B → bitCode B < bitCode A → False := by
    intro A hA B hB he hlt
    obtain ⟨Z,hZ,hZA⟩ := hU hA
    obtain ⟨hZc,hZm⟩ := mem_canonicalSets.mp hZ
    let T := (Z \ U) ∪ B
    have hTc : T ∈ cubeSets n := by
      apply mem_cubeSets.mpr
      intro i hi
      change i ∈ (Z \ U) ∪ B at hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact mem_cubeSets.mp hZc i (Finset.mem_sdiff.mp hi).1
      · exact mem_cubeSets.mp hUc i (hB hi)
    have hZA' : (Z \ U) ∪ A = Z := trace_split Z U A hZA
    have hcard : A.card = B.card := congrArg Prod.fst he
    have hsum : sumWeight w A = sumWeight w B := congrArg Prod.snd he
    have hTe : tagged w T = tagged w Z := by
      change tagged w ((Z \ U) ∪ B) = tagged w Z
      calc
        tagged w ((Z \ U) ∪ B) = tagged w ((Z \ U) ∪ A) := by
          rw [tagged_union w _ _ (trace_disjoint Z U B hB),
            tagged_union w _ _ (trace_disjoint Z U A hA), hcard, hsum]
        _ = tagged w Z := congrArg (tagged w) hZA' 
    have hlt' : bitCode T < bitCode Z := by
      change bitCode ((Z \ U) ∪ B) < bitCode Z
      calc
        bitCode ((Z \ U) ∪ B) < bitCode ((Z \ U) ∪ A) := by
          rw [bitCode_union _ _ (trace_disjoint Z U B hB),
            bitCode_union _ _ (trace_disjoint Z U A hA)]
          omega
        _ = bitCode Z := congrArg bitCode hZA' 
    exact (Nat.not_lt_of_ge (hZm T hTc hTe)) hlt'
  intro A hA B hB he
  by_contra hne
  have hcodes : bitCode A ≠ bitCode B := by
    intro hc
    exact hne (bitCode_inj n A (cube_subset_closed hUc hA) B (cube_subset_closed hUc hB) hc)
  rcases lt_or_gt_of_ne hcodes with hlt | hlt
  · exact forbid B hB A hA he.symm hlt
  · exact forbid A hA B hB he hlt

theorem tagged_card_le_independent (n : ℕ) (w : ℕ → ℤ) :
    (taggedSupport n w).card ≤ (independentSets n w).card := by
  classical
  have hsub : (canonicalSets n w).shatterer ⊆ independentSets n w := by
    intro U hU
    exact shattered_independent n w U (Finset.mem_shatterer.mp hU)
  calc
    (taggedSupport n w).card = (canonicalSets n w).card := (canonical_card n w).symm
    _ ≤ (canonicalSets n w).shatterer.card := Finset.card_le_card_shatterer _
    _ ≤ (independentSets n w).card := Finset.card_le_card hsub

theorem untagged_card_le_tagged (n : ℕ) (w : ℕ → ℤ) :
    (untaggedSupport n w).card ≤ (taggedSupport n w).card := by
  have he : (taggedSupport n w).image Prod.snd = untaggedSupport n w := by
    simp [taggedSupport, untaggedSupport, Finset.image_image, Function.comp_def, tagged]
  rw [← he]
  exact Finset.card_image_le

/-- Stage 4 endpoint: the verified budget applied to the genuine additive family. -/
theorem additive_hereditary_budget (n : ℕ) (w : ℕ → ℤ) :
    (taggedSupport n w).card *
      (∑ U ∈ cubeSets n, 2^(n-U.card)*deletionWeight (independentSets n w) U) ≤ 6^n := by
  calc
    _ ≤ (independentSets n w).card *
      (∑ U ∈ cubeSets n, 2^(n-U.card)*deletionWeight (independentSets n w) U) :=
        Nat.mul_le_mul_right _ (tagged_card_le_independent n w)
    _ ≤ 6^n := hereditary_finset_budget n _ (independent_subset_cube n w) (independent_down n w)

#print axioms cube_subset_closed
#print axioms cube_insert_code
#print axioms bitCode_lt
#print axioms bitCode_inj
#print axioms mem_independentSets
#print axioms independent_subset_cube
#print axioms independent_down
#print axioms independent_empty
#print axioms mem_canonicalSets
#print axioms canonical_exists
#print axioms canonical_card
#print axioms trace_split
#print axioms trace_disjoint
#print axioms tagged_union
#print axioms bitCode_union
#print axioms shattered_independent
#print axioms tagged_card_le_independent
#print axioms untagged_card_le_tagged
#print axioms additive_hereditary_budget

end Cube
end SmallLayer
