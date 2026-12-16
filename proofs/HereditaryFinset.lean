import HereditaryCube
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-! Stage 3 draft: bridge the verified recursive family inequality to
ordinary finite subsets of `Finset.range n`. No new axioms.
Target Lean 4.19.0 / Mathlib v4.19.0. Not compiled locally. -/

open scoped BigOperators
namespace SmallLayer
namespace Cube

/-- All subsets of the first n natural-number coordinates. -/
def cubeSets (n : ℕ) : Finset (Finset ℕ) := (Finset.range n).powerset

theorem mem_cubeSets {n : ℕ} {s : Finset ℕ} :
    s ∈ cubeSets n ↔ ∀ i ∈ s, i < n := by
  rw [cubeSets, Finset.mem_powerset]
  constructor
  · intro h i hi; exact Finset.mem_range.mp (h hi)
  · intro h i hi; exact Finset.mem_range.mpr (h i hi)

theorem cubeSets_card_le {n : ℕ} {s : Finset ℕ} (hs : s ∈ cubeSets n) :
    s.card ≤ n := by
  have hsub : s ⊆ Finset.range n := Finset.mem_powerset.mp (show s ∈ (Finset.range n).powerset from hs)
  simpa using Finset.card_le_card hsub

theorem cubeSets_not_mem {n : ℕ} {s : Finset ℕ} (hs : s ∈ cubeSets n) :
    n ∉ s := by
  intro h
  exact (Nat.lt_irrefl n) (mem_cubeSets.mp hs n h)

theorem cubeSets_succ (n : ℕ) :
    cubeSets (n+1) = cubeSets n ∪ (cubeSets n).image (insert n) := by
  ext s
  simp only [Finset.mem_union, Finset.mem_image, mem_cubeSets]
  constructor
  · intro hs
    by_cases hn : n ∈ s
    · right
      refine ⟨s.erase n, ?_, Finset.insert_erase hn⟩
      intro i hi
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
      have hlt := hs i hmem
      omega
    · left
      intro i hi
      have hlt := hs i hi
      have hne : i ≠ n := by intro he; exact hn (he ▸ hi)
      omega
  · intro hs
    rcases hs with hs | ⟨t, ht, hts⟩
    · intro i hi
      have hlt := hs i hi
      omega
    · intro i hi
      rw [← hts] at hi
      rcases Finset.mem_insert.mp hi with he | hi
      · omega
      · have hlt := ht i hi
        omega

theorem cubeSets_sections_disjoint (n : ℕ) :
    Disjoint (cubeSets n) ((cubeSets n).image (insert n)) := by
  apply Finset.disjoint_left.mpr
  intro s hs hsi
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hsi
  have hn : n ∈ s := by rw [← he]; simp
  exact cubeSets_not_mem hs hn

theorem insert_injective_on_cube (n : ℕ) :
    ∀ s ∈ cubeSets n, ∀ t ∈ cubeSets n, insert n s = insert n t → s = t := by
  intro s hs t ht he
  ext i
  by_cases hi : i = n
  · subst i
    simp [cubeSets_not_mem hs, cubeSets_not_mem ht]
  · have h : i ∈ insert n s ↔ i ∈ insert n t := by rw [he]
    simpa only [Finset.mem_insert, hi, false_or] using h

theorem sum_cubeSets_succ (n : ℕ) (g : Finset ℕ → ℕ) :
    (∑ s ∈ cubeSets (n+1), g s) =
      (∑ s ∈ cubeSets n, g s) + ∑ s ∈ cubeSets n, g (insert n s) := by
  rw [cubeSets_succ, Finset.sum_union (cubeSets_sections_disjoint n)]
  congr 1
  apply Finset.sum_image
  intro s hs t ht he
  exact insert_injective_on_cube n s hs t ht he

/-- Convert recursive masks to ordinary subsets; the outer bit is n. -/
def toSet : {n : ℕ} → Mask n → Finset ℕ
  | _, .nil => ∅
  | _, .off u => toSet u
  | n+1, .on u => insert n (toSet u)

theorem toSet_mem_cube : ∀ {n : ℕ} (u : Mask n), toSet u ∈ cubeSets n := by
  intro n u
  induction u with
  | nil => simp [toSet, cubeSets]
  | @off n u ih =>
      apply mem_cubeSets.mpr
      intro i hi
      have h := mem_cubeSets.mp ih i hi
      omega
  | @on n u ih =>
      apply mem_cubeSets.mpr
      intro i hi
      change i ∈ insert n (toSet u) at hi
      rcases Finset.mem_insert.mp hi with he | hi
      · omega
      · have h := mem_cubeSets.mp ih i hi
        omega

theorem toSet_not_mem {n : ℕ} (u : Mask n) : n ∉ toSet u :=
  cubeSets_not_mem (toSet_mem_cube u)

theorem toSet_surj : ∀ (n : ℕ) (s : Finset ℕ), s ∈ cubeSets n →
    ∃ u : Mask n, toSet u = s := by
  intro n
  induction n with
  | zero =>
      intro s hs
      have he : s = ∅ := by
        ext i
        constructor
        · intro hi
          have h := mem_cubeSets.mp hs i hi
          omega
        · intro hi; simp at hi
      exact ⟨.nil, he.symm⟩
  | succ n ih =>
      intro s hs
      rw [cubeSets_succ] at hs
      rcases Finset.mem_union.mp hs with h | h
      · obtain ⟨u, hu⟩ := ih s h
        exact ⟨.off u, hu⟩
      · obtain ⟨t, ht, he⟩ := Finset.mem_image.mp h
        obtain ⟨u, hu⟩ := ih t ht
        exact ⟨.on u, by change insert n (toSet u) = s; rw [hu, he]⟩

theorem toSet_injective : ∀ {n : ℕ}, Function.Injective (@toSet n) := by
  intro n u
  induction u with
  | nil => intro v h; cases v; rfl
  | @off n u ih =>
      intro v h
      cases v with
      | off v => exact congrArg Mask.off (ih h)
      | on v =>
          have hn : n ∈ toSet u := by rw [show toSet u = insert n (toSet v) from h]; simp
          exact False.elim (toSet_not_mem u hn)
  | @on n u ih =>
      intro v h
      cases v with
      | off v =>
          have hn : n ∈ toSet v := by rw [show toSet v = insert n (toSet u) from h.symm]; simp
          exact False.elim (toSet_not_mem v hn)
      | on v =>
          exact congrArg Mask.on (ih (insert_injective_on_cube n _ (toSet_mem_cube u) _ (toSet_mem_cube v) h))

theorem fits_iff_subset : ∀ {n : ℕ} (j u : Mask n),
    fits j u ↔ toSet j ⊆ toSet u := by
  intro n j
  induction j with
  | nil => intro u; cases u; simp [fits, toSet]
  | @off n j ih =>
      intro u
      cases u with
      | off u => exact ih u
      | on u =>
          change fits j u ↔ toSet j ⊆ insert n (toSet u)
          rw [ih u]
          constructor
          · intro h i hi; exact Finset.mem_insert_of_mem (h hi)
          · intro h i hi
            rcases Finset.mem_insert.mp (h hi) with he | hu
            · subst i; exact False.elim (toSet_not_mem j hi)
            · exact hu
  | @on n j ih =>
      intro u
      cases u with
      | off u =>
          change False ↔ insert n (toSet j) ⊆ toSet u
          constructor
          · exact False.elim
          · intro h; exact toSet_not_mem u (h (Finset.mem_insert_self _ _))
      | on u =>
          change fits j u ↔ insert n (toSet j) ⊆ insert n (toSet u)
          rw [ih u]
          constructor
          · intro h i hi
            rcases Finset.mem_insert.mp hi with he | hj
            · subst i; simp
            · exact Finset.mem_insert_of_mem (h hj)
          · intro h i hi
            rcases Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hi)) with he | hu
            · subst i; exact False.elim (toSet_not_mem j hi)
            · exact hu

/-- Deletion weight has the intended set-theoretic value for every fitted pair. -/
theorem eraseWeight_eq_pow : ∀ {n : ℕ} (j u : Mask n), fits j u →
    eraseWeight j u = 2^((toSet u \ toSet j).card) := by
  intro n j
  induction j with
  | nil => intro u h; cases u; simp [eraseWeight, toSet]
  | @off n j ih =>
      intro u h
      cases u with
      | off u => exact ih u h
      | on u =>
          change 2 * eraseWeight j u = 2^((insert n (toSet u) \ toSet j).card)
          have he : insert n (toSet u) \ toSet j = insert n (toSet u \ toSet j) := by
            ext i
            by_cases hi : i = n
            · subst i; simp [toSet_not_mem j]
            · simp [Finset.mem_insert, Finset.mem_sdiff, hi]
          have hn : n ∉ toSet u \ toSet j := by simp [Finset.mem_sdiff, toSet_not_mem u]
          have hc : (insert n (toSet u \ toSet j)).card = (toSet u \ toSet j).card + 1 := by
            first | exact Finset.card_insert_of_notMem hn | exact Finset.card_insert_of_not_mem hn | simp [hn]
          rw [he, hc, pow_succ, ih u h] <;> ring
  | @on n j ih =>
      intro u h
      cases u with
      | off u => exact False.elim h
      | on u =>
          change eraseWeight j u = 2^((insert n (toSet u) \ insert n (toSet j)).card)
          have he : insert n (toSet u) \ insert n (toSet j) = toSet u \ toSet j := by
            ext i
            by_cases hi : i = n
            · subst i; simp [Finset.mem_sdiff, toSet_not_mem u]
            · simp [Finset.mem_insert, Finset.mem_sdiff, hi]
          rw [he, ih u h]

/-- Build the membership tree of any set predicate, without assuming heredity. -/
noncomputable def fromPred : (n : ℕ) → (Finset ℕ → Prop) → Family n := by
  classical
  exact fun n => Nat.rec (motive := fun n => (Finset ℕ → Prop) → Family n)
    (fun P => .leaf (decide (P ∅)))
    (fun n ih P => .fork (ih P) (ih (fun s => P (insert n s)))) n

theorem member_fromPred : ∀ (n : ℕ) (P : Finset ℕ → Prop) (u : Mask n),
    member (fromPred n P) u ↔ P (toSet u) := by
  classical
  intro n
  induction n with
  | zero => intro P u; cases u; simp [fromPred, member, toSet]
  | succ n ih =>
      intro P u
      cases u with
      | off u => exact ih P u
      | on u => exact ih (fun s => P (insert n s)) u

theorem included_iff_member : ∀ {n : ℕ} (f g : Family n),
    included f g ↔ ∀ u, member f u → member g u := by
  intro n f
  induction f with
  | leaf b =>
      intro g
      cases g with
      | leaf c =>
          constructor
          · intro h u hu; cases u; exact h hu
          · intro h; exact h .nil
  | fork l r ihl ihr =>
      intro g
      cases g with
      | fork l' r' =>
          constructor
          · intro h u hu
            cases u with
            | off u => exact (ihl l').mp h.1 u hu
            | on u => exact (ihr r').mp h.2 u hu
          · intro h
            exact ⟨(ihl l').mpr (fun u hu => h (.off u) hu),
              (ihr r').mpr (fun u hu => h (.on u) hu)⟩

theorem hereditary_iff_member : ∀ {n : ℕ} (f : Family n),
    hereditary f ↔ ∀ j u, fits j u → member f u → member f j := by
  intro n f
  induction f with
  | leaf b =>
      constructor
      · intro h j u hj hu; cases j; cases u; exact hu
      · intro h; trivial
  | fork l r ihl ihr =>
      constructor
      · intro h j u hj hu
        cases j with
        | off j =>
            cases u with
            | off u => exact ihl.mp h.1 j u hj hu
            | on u => exact ihl.mp h.1 j u hj ((included_iff_member r l).mp h.2.2 u hu)
        | on j =>
            cases u with
            | off u => exact False.elim hj
            | on u => exact ihr.mp h.2.1 j u hj hu
      · intro h
        exact ⟨ihl.mpr (fun j u hj hu => h (.off j) (.off u) hj hu),
          ihr.mpr (fun j u hj hu => h (.on j) (.on u) hj hu),
          (included_iff_member r l).mpr (fun u hu => h (.off u) (.on u)
            ((fits_iff_subset u u).mpr (fun _ hi => hi)) hu)⟩

theorem hereditary_fromPred (n : ℕ) (P : Finset ℕ → Prop)
    (h : ∀ j u : Finset ℕ, j ⊆ u → P u → P j) :
    hereditary (fromPred n P) := by
  apply (hereditary_iff_member _).mpr
  intro j u hj hu
  exact (member_fromPred n P j).mpr
    (h _ _ ((fits_iff_subset j u).mp hj) ((member_fromPred n P u).mp hu))

/-- Exact equivalence, for families contained in the coordinate cube. -/
theorem hereditary_fromPred_iff (n : ℕ) (F : Finset (Finset ℕ))
    (hF : F ⊆ cubeSets n) :
    hereditary (fromPred n (fun s => s ∈ F)) ↔
      ∀ j u : Finset ℕ, j ⊆ u → u ∈ F → j ∈ F := by
  constructor
  · intro hh j u hsub hu
    have hju : j ∈ cubeSets n := mem_cubeSets.mpr
      (fun i hi => mem_cubeSets.mp (hF hu) i (hsub hi))
    obtain ⟨jm, hjm⟩ := toSet_surj n j hju
    obtain ⟨um, hum⟩ := toSet_surj n u (hF hu)
    have hf : fits jm um := (fits_iff_subset jm um).mpr (by rw [hjm, hum]; exact hsub)
    have hmem : member (fromPred n (fun s => s ∈ F)) um :=
      (member_fromPred n _ um).mpr (by rw [hum]; exact hu)
    have h := (hereditary_iff_member _).mp hh jm um hf hmem
    have hj := (member_fromPred n _ jm).mp h
    simpa only [hjm] using hj
  · exact hereditary_fromPred n _

theorem card_fromPred_sum : ∀ (n : ℕ) (P : Finset ℕ → Prop) [DecidablePred P],
    card (fromPred n P) = (∑ s ∈ cubeSets n, if P s then 1 else 0) := by
  classical
  intro n
  induction n with
  | zero =>
      intro P inst
      have hc0 : cubeSets 0 = {∅} := by simp [cubeSets]
      rw [hc0, Finset.sum_singleton]
      by_cases h : P ∅ <;> simp [fromPred, card, h]
  | succ n ih =>
      intro P inst
      change card (fromPred n P) + card (fromPred n (fun s => P (insert n s))) = _
      rw [ih P, ih (fun s => P (insert n s)), sum_cubeSets_succ]

theorem card_fromPred (n : ℕ) (F : Finset (Finset ℕ)) (hF : F ⊆ cubeSets n) :
    card (fromPred n (fun s => s ∈ F)) = F.card := by
  classical
  rw [card_fromPred_sum, ← Finset.sum_filter]
  have he : (cubeSets n).filter (fun s => s ∈ F) = F := by
    ext s
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hF h, h⟩⟩
  simp [he]

theorem integrate_toSet : ∀ (n : ℕ) (g : Finset ℕ → ℕ),
    integrate n (fun u => g (toSet u)) = ∑ s ∈ cubeSets n, 2^(n-s.card)*g s := by
  intro n
  induction n with
  | zero => intro g; simp [integrate, toSet, cubeSets]
  | succ n ih =>
      intro g
      change 2 * integrate n (fun u => g (toSet u)) +
        integrate n (fun u => g (insert n (toSet u))) = _
      rw [ih g, ih (fun s => g (insert n s)), sum_cubeSets_succ, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro s hs
        have hc := cubeSets_card_le hs
        have he : n+1-s.card = (n-s.card)+1 := by omega
        rw [he, pow_succ]
        ring
      · apply Finset.sum_congr rfl
        intro s hs
        have hn := cubeSets_not_mem hs
        have hc : (insert n s).card = s.card + 1 := by
          first | exact Finset.card_insert_of_notMem hn | exact Finset.card_insert_of_not_mem hn | simp [hn]
        rw [hc]
        have he : n+1-(s.card+1) = n-s.card := by omega
        rw [he]

/-- Standard finite family of possible deletion weights. -/
def deletionWeights (F : Finset (Finset ℕ)) (U : Finset ℕ) : Finset ℕ :=
  (F.filter (fun J => J ⊆ U)).image (fun J => 2^((U \ J).card))

/-- The minimum of actual deletion weights (zero only for no witnesses). -/
def deletionWeight (F : Finset (Finset ℕ)) (U : Finset ℕ) : ℕ :=
  if h : (deletionWeights F U).Nonempty then (deletionWeights F U).min' h else 0

/-- The recursive value is an attained lower bound on all ordinary deletion weights. -/
theorem cost_set_min_spec (n : ℕ) (F : Finset (Finset ℕ))
    (hF : F ⊆ cubeSets n) (hpos : 0 < F.card)
    (hdown : ∀ j u : Finset ℕ, j ⊆ u → u ∈ F → j ∈ F) (u : Mask n) :
    let v := cost (fromPred n (fun s => s ∈ F)) u
    v ∈ deletionWeights F (toSet u) ∧ ∀ z ∈ deletionWeights F (toSet u), v ≤ z := by
  classical
  let f := fromPred n (fun s => s ∈ F)
  have hh : hereditary f := hereditary_fromPred n _ hdown
  have hp : 0 < card f := by change 0 < card (fromPred n (fun s => s ∈ F)); rw [card_fromPred n F hF]; exact hpos
  change cost f u ∈ deletionWeights F (toSet u) ∧ _
  constructor
  · obtain ⟨j, hj, hf, he⟩ := cost_attained f hh hp u
    refine Finset.mem_image.mpr ⟨toSet j, Finset.mem_filter.mpr ⟨(member_fromPred n _ j).mp hj, (fits_iff_subset j u).mp hf⟩, ?_⟩
    rw [he, eraseWeight_eq_pow j u hf]
  · intro z hz
    obtain ⟨J, hJ, he⟩ := Finset.mem_image.mp hz
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hJ
    obtain ⟨j, hj⟩ := toSet_surj n J (hF hm)
    have hf : fits j u := (fits_iff_subset j u).mpr (by rw [hj]; exact hs)
    have hmem : member f j := (member_fromPred n _ j).mpr (by rw [hj]; exact hm)
    calc
      cost f u ≤ eraseWeight j u := cost_lower f u j hmem hf
      _ = z := by rw [eraseWeight_eq_pow j u hf, hj, he]

theorem cost_eq_deletionWeight (n : ℕ) (F : Finset (Finset ℕ))
    (hF : F ⊆ cubeSets n) (hpos : 0 < F.card)
    (hdown : ∀ j u : Finset ℕ, j ⊆ u → u ∈ F → j ∈ F) (u : Mask n) :
    cost (fromPred n (fun s => s ∈ F)) u = deletionWeight F (toSet u) := by
  have h := cost_set_min_spec n F hF hpos hdown u
  dsimp only at h
  have hn : (deletionWeights F (toSet u)).Nonempty := ⟨_, h.1⟩
  rw [deletionWeight, dif_pos hn]
  exact le_antisymm (h.2 _ (Finset.min'_mem _ hn)) (Finset.min'_le _ _ h.1)

/-- The geometric budget for ordinary finite downward-closed set families. -/
theorem hereditary_finset_budget (n : ℕ) (F : Finset (Finset ℕ))
    (hF : F ⊆ cubeSets n)
    (hdown : ∀ j u : Finset ℕ, j ⊆ u → u ∈ F → j ∈ F) :
    F.card * (∑ U ∈ cubeSets n, 2^(n-U.card)*deletionWeight F U) ≤ 6^n := by
  by_cases hz : F.card = 0
  · simp [hz]
  · have hp : 0 < F.card := by omega
    let f := fromPred n (fun s => s ∈ F)
    have h := hereditary_moment_budget f (hereditary_fromPred n _ hdown)
    have hc : card f = F.card := card_fromPred n F hF
    have he : moment f = ∑ U ∈ cubeSets n, 2^(n-U.card)*deletionWeight F U := by
      unfold moment
      calc
        integrate n (cost f) = integrate n (fun u => deletionWeight F (toSet u)) := by
          congr 1
          funext u
          exact cost_eq_deletionWeight n F hF hp hdown u
        _ = _ := integrate_toSet n (deletionWeight F)
    rw [hc, he] at h
    exact h

#print axioms mem_cubeSets
#print axioms cubeSets_card_le
#print axioms cubeSets_not_mem
#print axioms cubeSets_succ
#print axioms cubeSets_sections_disjoint
#print axioms insert_injective_on_cube
#print axioms sum_cubeSets_succ
#print axioms toSet_mem_cube
#print axioms toSet_not_mem
#print axioms toSet_surj
#print axioms toSet_injective
#print axioms fits_iff_subset
#print axioms eraseWeight_eq_pow
#print axioms member_fromPred
#print axioms included_iff_member
#print axioms hereditary_iff_member
#print axioms hereditary_fromPred
#print axioms hereditary_fromPred_iff
#print axioms card_fromPred_sum
#print axioms card_fromPred
#print axioms integrate_toSet
#print axioms cost_set_min_spec
#print axioms cost_eq_deletionWeight
#print axioms hereditary_finset_budget

end Cube
end SmallLayer
