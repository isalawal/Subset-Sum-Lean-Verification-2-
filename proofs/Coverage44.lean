import Combined
import Rounding
set_option maxHeartbeats 3000000
-- ProbabilityInterfaces.lean

open scoped BigOperators
namespace SubsetSumTransfer

section FiniteMass
variable {Ω : Type*} [DecidableEq Ω]

noncomputable def eventMass (S : Finset Ω) (w : Ω → ℝ) (E : Finset Ω) : ℝ :=
  ∑ x ∈ S, if x ∈ E then w x else 0

theorem eventMass_mono (S : Finset Ω) (w : Ω → ℝ) (E F : Finset Ω)
    (hw : ∀ x ∈ S, 0 ≤ w x) (h : E ⊆ F) :
    eventMass S w E ≤ eventMass S w F := by
  unfold eventMass
  apply Finset.sum_le_sum
  intro x hx
  by_cases he : x ∈ E
  · simp [he, h he]
  · by_cases hf : x ∈ F <;> simp [he, hf, hw x hx]

theorem eventMass_union (S : Finset Ω) (w : Ω → ℝ) (E F : Finset Ω)
    (hw : ∀ x ∈ S, 0 ≤ w x) :
    eventMass S w (E ∪ F) ≤ eventMass S w E + eventMass S w F := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  by_cases he : x ∈ E <;> by_cases hf : x ∈ F <;>
    simp [he, hf] <;> linarith [hw x hx]

/-- Markov with an explicit event contained in the large-cost event.
    Work is averaged over the original law, not conditioned on coverage. -/
theorem event_markov (S : Finset Ω) (w cost : Ω → ℝ) (E : Finset Ω) (B : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hc : ∀ x ∈ S, 0 ≤ cost x)
    (hE : ∀ x ∈ S, x ∈ E → B ≤ cost x) :
    B * eventMass S w E ≤ ∑ x ∈ S, w x * cost x := by
  unfold eventMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  by_cases he : x ∈ E
  · simp only [if_pos he]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hE x hx he) (hw x hx)
  · simpa [he] using mul_nonneg (hw x hx) (hc x hx)

/-- No conditioning on the preliminary decision: wrong outcomes are contained
    in the union of isolation, sampler, alias and checksum bad events. -/
theorem four_event_bound (S : Finset Ω) (w : Ω → ℝ) (bad I D A C : Finset Ω)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hbad : bad ⊆ ((I ∪ D) ∪ A) ∪ C) :
    eventMass S w bad ≤ eventMass S w I + eventMass S w D +
      eventMass S w A + eventMass S w C := by
  have h1 := eventMass_mono S w bad (((I ∪ D) ∪ A) ∪ C) hw hbad
  have h2 := eventMass_union S w ((I ∪ D) ∪ A) C hw
  have h3 := eventMass_union S w (I ∪ D) A hw
  have h4 := eventMass_union S w I D hw
  linarith

/-- Two-sided error budget: 1/12 isolation and at most 1/4 other errors. -/
theorem composed_error_budget (S : Finset Ω) (w : Ω → ℝ) (bad I D A C : Finset Ω)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hbad : bad ⊆ ((I ∪ D) ∪ A) ∪ C)
    (hi : eventMass S w I ≤ 1/12)
    (hm : eventMass S w D + eventMass S w A + eventMass S w C ≤ 1/4) :
    eventMass S w bad ≤ 1/3 := by
  have h := four_event_bound S w bad I D A C hw hbad
  linarith

/-- A cap overflow probability bound, once the unconditional ideal work
    expectation has been established. No independence assumption. -/
theorem cap_overflow_bound (S : Finset Ω) (w cost : Ω → ℝ) (E : Finset Ω)
    (B delta : ℝ) (hB : 0 < B) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hc : ∀ x ∈ S, 0 ≤ cost x) (hE : ∀ x ∈ S, x ∈ E → B ≤ cost x)
    (hmean : (∑ x ∈ S, w x * cost x) ≤ B * delta) :
    eventMass S w E ≤ delta := by
  have h := (event_markov S w cost E B hw hc hE).trans hmean
  exact le_of_mul_le_mul_left h hB
end FiniteMass
end SubsetSumTransfer
-- IndependentMoments.lean

namespace SubsetSumTransfer
variable {Ω : Type*}

noncomputable def firstMoment (S : Finset Ω) (w X : Ω → ℝ) : ℝ :=
  ∑ x ∈ S, w x * X x
noncomputable def secondMoment (S : Finset Ω) (w X : Ω → ℝ) : ℝ :=
  ∑ x ∈ S, w x * (X x)^2

theorem centered_mean_zero (S : Finset Ω) (w X : Ω → ℝ)
    (hn : (∑ x ∈ S, w x) = 1) :
    firstMoment S w (fun x => X x - firstMoment S w X) = 0 := by
  unfold firstMoment
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hn, one_mul, sub_self]

theorem centered_second_moment (S : Finset Ω) (w X : Ω → ℝ)
    (hn : (∑ x ∈ S, w x) = 1) :
    secondMoment S w (fun x => X x - firstMoment S w X) =
      secondMoment S w X - (firstMoment S w X)^2 := by
  let m := firstMoment S w X
  change (∑ x ∈ S, w x * (X x - m)^2) = (∑ x ∈ S, w x * (X x)^2) - m^2
  calc
    _ = ∑ x ∈ S, (w x * (X x)^2 - (2*m)*(w x * X x) + w x * m^2) := by
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hn, one_mul]
      change secondMoment S w X - 2*m*m + m^2 = secondMoment S w X - m^2
      ring
end SubsetSumTransfer
-- TableProduct.lean

open scoped BigOperators
namespace SubsetSumTransfer
variable {β Ω : Type*} [DecidableEq Ω]

def prependTable : Ω × List Ω ↪ List Ω where
  toFun p := p.1 :: p.2
  inj' := by
    intro p q h
    have hh := List.cons.inj h
    exact Prod.ext hh.1 hh.2

def wholeTables (menu : β → Finset Ω) : List β → Finset (List Ω)
  | [] => {[]}
  | b :: bs => ((menu b).product (wholeTables menu bs)).map prependTable

theorem mem_whole_cons (menu : β → Finset Ω) (b : β) (bs : List β)
    (x : Ω) (xs : List Ω) :
    x :: xs ∈ wholeTables menu (b :: bs) ↔ x ∈ menu b ∧ xs ∈ wholeTables menu bs := by
  simp only [wholeTables, Finset.mem_map]
  constructor
  · rintro ⟨⟨y,ys⟩,hp,he⟩
    have hp' : (y,ys) ∈ (menu b).product (wholeTables menu bs) := hp
    have hm : y ∈ menu b ∧ ys ∈ wholeTables menu bs := Finset.mem_product.mp hp'
    change y :: ys = x :: xs at he
    obtain ⟨h1,h2⟩ := List.cons.inj he
    subst y; subst ys
    exact hm
  · rintro ⟨hx,hxs⟩
    have hp : (x,xs) ∈ (menu b).product (wholeTables menu bs) :=
      Finset.mem_product.mpr ⟨hx,hxs⟩
    exact ⟨(x,xs),hp,rfl⟩

theorem whole_cons_not_nil (menu : β → Finset Ω) (b : β) (bs : List β) :
    [] ∉ wholeTables menu (b :: bs) := by
  simp [wholeTables, prependTable, Finset.mem_map]

theorem whole_card (menu : β → Finset Ω) (bs : List β) :
    (wholeTables menu bs).card = (bs.map (fun b => (menu b).card)).prod := by
  induction bs with
  | nil => simp [wholeTables]
  | cons b bs ih =>
    simp only [wholeTables, Finset.card_map, Finset.product_eq_sprod,
      Finset.card_product, List.map_cons, List.prod_cons, ih]

/-- A common passing whole table is exactly a choice of a common passing
    block-table index in each block. -/
theorem whole_inter (H L : β → Finset Ω) (bs : List β) :
    wholeTables (fun b => H b ∩ L b) bs = wholeTables H bs ∩ wholeTables L bs := by
  induction bs with
  | nil => simp [wholeTables]
  | cons b bs ih =>
    ext t
    cases t with
    | nil => simp [whole_cons_not_nil]
    | cons x xs =>
      simp only [Finset.mem_inter, mem_whole_cons, ih]
      tauto

theorem whole_nonempty (menu : β → Finset Ω) (bs : List β)
    (h : ∀ b ∈ bs, (menu b).Nonempty) : (wholeTables menu bs).Nonempty := by
  induction bs with
  | nil => exact ⟨[], by simp [wholeTables]⟩
  | cons b bs ih =>
    obtain ⟨x,hx⟩ := h b (by simp)
    obtain ⟨xs,hxs⟩ := ih (fun j hj => h j (by simp [hj]))
    exact ⟨x :: xs, (mem_whole_cons menu b bs x xs).2 ⟨hx,hxs⟩⟩

/-- Actual multiplicity for a fixed unique high/low digit pair. -/
theorem whole_match_multiplicity (H L : β → Finset Ω) (bs : List β) :
    (wholeTables H bs ∩ wholeTables L bs).card =
      (bs.map (fun b => (H b ∩ L b).card)).prod := by
  rw [← whole_inter, whole_card]

theorem whole_match_covered (H L : β → Finset Ω) (bs : List β)
    (h : ∀ b ∈ bs, (H b ∩ L b).Nonempty) :
    0 < (wholeTables H bs ∩ wholeTables L bs).card := by
  rw [← whole_inter]
  exact Finset.card_pos.mpr (whole_nonempty _ _ h)

/-- Ordered digits of a genuine frequency are reconstructed by division. -/
theorem digit_reconstruct (k B : ℕ) : (k / B)*B + k % B = k := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod k B

/-- Expanding a finite sum over the actual Cartesian-product table space. -/
theorem whole_sum_cons (menu : β → Finset Ω) (b : β) (bs : List β)
    (f : List Ω → ℝ) :
    (∑ t ∈ wholeTables menu (b :: bs), f t) =
      ∑ x ∈ menu b, ∑ xs ∈ wholeTables menu bs, f (x :: xs) := by
  rw [wholeTables, Finset.sum_map, Finset.product_eq_sprod, Finset.sum_product] <;> rfl

noncomputable def tableWeight (w : β → Ω → ℝ) : List β → List Ω → ℝ
  | [], [] => 1
  | b :: bs, x :: xs => w b x * tableWeight w bs xs
  | _, _ => 0

noncomputable def tableScore (X : β → Ω → ℝ) : List β → List Ω → ℝ
  | b :: bs, x :: xs => X b x + tableScore X bs xs
  | _, _ => 0

/-- Exact factorization of mass, valid for non-identical coordinate laws. -/
theorem table_mass_product (menu : β → Finset Ω) (w : β → Ω → ℝ) (bs : List β) :
    (∑ t ∈ wholeTables menu bs, tableWeight w bs t) =
      (bs.map (fun b => ∑ x ∈ menu b, w b x)).prod := by
  induction bs with
  | nil => simp [wholeTables, tableWeight]
  | cons b bs ih =>
    rw [whole_sum_cons]
    simp only [tableWeight, ← Finset.mul_sum, ih, List.map_cons, List.prod_cons,
      ← Finset.sum_mul]

theorem table_mass_one (menu : β → Finset Ω) (w : β → Ω → ℝ) (bs : List β)
    (hn : ∀ b, (∑ x ∈ menu b, w b x) = 1) :
    (∑ t ∈ wholeTables menu bs, tableWeight w bs t) = 1 := by
  rw [table_mass_product]
  induction bs with
  | nil => simp
  | cons b bs ih => simp [hn, ih]

theorem table_weight_nonneg (w : β → Ω → ℝ) (h : ∀ b x, 0 ≤ w b x)
    (bs : List β) (t : List Ω) : 0 ≤ tableWeight w bs t := by
  induction bs generalizing t with
  | nil => cases t <;> simp [tableWeight]
  | cons b bs ih =>
    cases t with
    | nil => simp [tableWeight]
    | cons x xs => exact mul_nonneg (h b x) (ih xs)

theorem table_weight_tilt (w r : β → Ω → ℝ) (bs : List β) (t : List Ω) :
    tableWeight (fun b x => w b x * r b x) bs t =
      tableWeight w bs t * tableWeight r bs t := by
  induction bs generalizing t with
  | nil => cases t <;> simp [tableWeight]
  | cons b bs ih =>
    cases t with
    | nil => simp [tableWeight]
    | cons x xs => simp only [tableWeight, ih]; ring

/-- The pointwise likelihood ratio is the exponential of the total log-ratio,
    for a genuine table. Scores here use natural logarithms. -/
theorem table_exp_score (menu : β → Finset Ω) (X : β → Ω → ℝ)
    (bs : List β) (t : List Ω) (ht : t ∈ wholeTables menu bs) :
    tableWeight (fun b x => Real.exp (X b x)) bs t = Real.exp (tableScore X bs t) := by
  induction bs generalizing t with
  | nil =>
    have h : t = [] := by simpa [wholeTables] using ht
    subst t
    simp [tableWeight, tableScore]
  | cons b bs ih =>
    cases t with
    | nil => exact False.elim (whole_cons_not_nil menu b bs ht)
    | cons x xs =>
      have hx := (mem_whole_cons menu b bs x xs).1 ht
      simp only [tableWeight, tableScore, Real.exp_add, ih xs hx.2]

#print axioms mem_whole_cons
#print axioms whole_cons_not_nil
#print axioms whole_card
#print axioms whole_inter
#print axioms whole_nonempty
#print axioms whole_match_multiplicity
#print axioms whole_match_covered
#print axioms digit_reconstruct
#print axioms whole_sum_cons
#print axioms table_mass_product
#print axioms table_mass_one
#print axioms table_weight_nonneg
#print axioms table_weight_tilt
#print axioms table_exp_score
end SubsetSumTransfer
-- TableCoverage.lean

open scoped BigOperators
namespace SubsetSumTransfer
variable {β Ω : Type*} [DecidableEq Ω]

/-- Non-identically distributed, centered, independent score coordinates. -/
theorem table_centered_second (menu : β → Finset Ω) (w X : β → Ω → ℝ)
    (bs : List β) (a : ℝ)
    (hn : ∀ b, (∑ x ∈ menu b, w b x) = 1)
    (hz : ∀ b, firstMoment (menu b) (w b) (X b) = 0) :
    (∑ t ∈ wholeTables menu bs, tableWeight w bs t * (a + tableScore X bs t)^2) =
      a^2 + (bs.map (fun b => secondMoment (menu b) (w b) (X b))).sum := by
  induction bs generalizing a with
  | nil => simp [wholeTables, tableWeight, tableScore]
  | cons b bs ih =>
    rw [whole_sum_cons]
    simp only [List.map_cons, List.sum_cons]
    let V := (bs.map (fun j => secondMoment (menu j) (w j) (X j))).sum
    calc
      _ = ∑ x ∈ menu b, w b x * ((a + X b x)^2 + V) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← ih (a + X b x), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        simp only [tableWeight, tableScore]
        ring
      _ = ∑ x ∈ menu b, (w b x * (a^2 + V) +
          (2*a)*(w b x*X b x) + w b x*(X b x)^2) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          hn b, one_mul, ← Finset.mul_sum]
        change a^2 + V + 2*a*firstMoment (menu b) (w b) (X b) +
          secondMoment (menu b) (w b) (X b) = _
        rw [hz b]
        ring

noncomputable def centeredScore (menu : β → Finset Ω) (w X : β → Ω → ℝ) : β → Ω → ℝ :=
  fun b x => X b x - firstMoment (menu b) (w b) (X b)

theorem centered_one_bound (S : Finset Ω) (w X : Ω → ℝ) (C : ℝ)
    (hn : (∑ x ∈ S, w x) = 1) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hX : ∀ x ∈ S, (X x)^2 ≤ C^2) :
    secondMoment S w (fun x => X x - firstMoment S w X) ≤ C^2 := by
  rw [centered_second_moment S w X hn]
  have hb : secondMoment S w X ≤ C^2 := by
    unfold secondMoment
    calc
      _ ≤ ∑ x ∈ S, w x * C^2 :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hX x hx) (hw x hx)
      _ = C^2 := by rw [← Finset.sum_mul, hn, one_mul]
  linarith [sq_nonneg (firstMoment S w X)]

theorem table_centered_energy (menu : β → Finset Ω) (w X : β → Ω → ℝ)
    (bs : List β) (C : ℝ)
    (hn : ∀ b, (∑ x ∈ menu b, w b x) = 1)
    (hw : ∀ b x, 0 ≤ w b x) (hX : ∀ b x, x ∈ menu b → (X b x)^2 ≤ C^2) :
    (∑ t ∈ wholeTables menu bs, tableWeight w bs t *
      (tableScore (centeredScore menu w X) bs t)^2) ≤ (bs.length : ℝ)*C^2 := by
  let Y := centeredScore menu w X
  have hz : ∀ b, firstMoment (menu b) (w b) (Y b) = 0 := by
    intro b
    exact centered_mean_zero (menu b) (w b) (X b) (hn b)
  have he := table_centered_second menu w Y bs 0 hn hz
  simp only [zero_add, zero_pow (by decide : 2 ≠ 0)] at he
  change (∑ t ∈ wholeTables menu bs, tableWeight w bs t * (tableScore Y bs t)^2) ≤ _
  rw [he]
  have h1 : ∀ b, secondMoment (menu b) (w b) (Y b) ≤ C^2 := by
    intro b
    exact centered_one_bound (menu b) (w b) (X b) C (hn b) (fun x _ => hw b x) (hX b)
  clear he
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    calc
      _ ≤ C^2 + (bs.length : ℝ)*C^2 := add_le_add (h1 b) ih
      _ = _ := by ring

/-- Score deviations are measured on the actual table space. -/
noncomputable def tripleGood (T : Finset (List Ω)) (a b c : List Ω → ℝ) (r : ℝ) :
    Finset (List Ω) := by
  classical
  exact T.filter (fun t => (a t)^2 ≤ r^2 ∧ (b t)^2 ≤ r^2 ∧ (c t)^2 ≤ r^2)

/-- Three simultaneous deviations, without assuming their mutual independence.
    The three raw second moments may each be as large as v. -/
theorem triple_good_mass (T : Finset (List Ω)) (w a b c : List Ω → ℝ) (r v : ℝ)
    (hr : 0 < r) (hw : ∀ t ∈ T, 0 ≤ w t) (hn : (∑ t ∈ T, w t) = 1)
    (ha : (∑ t ∈ T, w t*(a t)^2) ≤ v)
    (hb : (∑ t ∈ T, w t*(b t)^2) ≤ v)
    (hc : (∑ t ∈ T, w t*(c t)^2) ≤ v) (hsmall : 6*v ≤ r^2) :
    1/2 ≤ eventMass T w (tripleGood T a b c r) := by
  classical
  let Q := tripleGood T a b c r
  let Bad := T \ Q
  let energy := fun t => (a t)^2 + (b t)^2 + (c t)^2
  have hE : ∀ t ∈ T, t ∈ Bad → r^2 ≤ energy t := by
    intro t ht hbad
    have hq : t ∉ Q := (Finset.mem_sdiff.mp hbad).2
    have hnot : ¬ ((a t)^2 ≤ r^2 ∧ (b t)^2 ≤ r^2 ∧ (c t)^2 ≤ r^2) := by
      intro h
      exact hq (Finset.mem_filter.mpr ⟨ht,h⟩)
    unfold energy
    by_cases h1 : (a t)^2 ≤ r^2
    · by_cases h2 : (b t)^2 ≤ r^2
      · have h3 : ¬ (c t)^2 ≤ r^2 := fun h3 => hnot ⟨h1,h2,h3⟩
        linarith [lt_of_not_ge h3, sq_nonneg (a t), sq_nonneg (b t)]
      · linarith [lt_of_not_ge h2, sq_nonneg (a t), sq_nonneg (c t)]
    · linarith [lt_of_not_ge h1, sq_nonneg (b t), sq_nonneg (c t)]
  have hm := event_markov T w energy Bad (r^2) hw
    (fun t _ => by unfold energy; positivity) hE
  have he : (∑ t ∈ T, w t * energy t) ≤ 3*v := by
    unfold energy
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  have hbad : eventMass T w Bad ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < r^2 by positivity)
    nlinarith [hm.trans he]
  have hsplit : eventMass T w Bad + eventMass T w Q = 1 := by
    unfold eventMass
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ t ∈ T, w t := by
        apply Finset.sum_congr rfl
        intro t ht
        by_cases hq : t ∈ Q <;> simp [Bad,hq,ht]
      _ = 1 := hn
  change 1/2 ≤ eventMass T w Q
  linarith

/-- Exact finite change of measure. A tilted event of mass 1/2 with
    likelihood ratio ≤ R is a base-law event of mass at least 1/(2R).
    Both laws are represented by products of coordinate weights. -/
theorem table_tilt_coverage (menu : β → Finset Ω) (w r : β → Ω → ℝ)
    (bs : List β) (Q Accept : Finset (List Ω)) (R : ℝ)
    (hR : 0 < R) (hw : ∀ b x, 0 ≤ w b x) (hQA : Q ⊆ Accept)
    (hRatio : ∀ t ∈ wholeTables menu bs, t ∈ Q → tableWeight r bs t ≤ R)
    (hQ : 1/2 ≤ eventMass (wholeTables menu bs)
      (tableWeight (fun b x => w b x*r b x) bs) Q) :
    1/(2*R) ≤ eventMass (wholeTables menu bs) (tableWeight w bs) Accept := by
  have h : eventMass (wholeTables menu bs) (tableWeight (fun b x => w b x*r b x) bs) Q ≤
      R * eventMass (wholeTables menu bs) (tableWeight w bs) Accept := by
    unfold eventMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    by_cases hq : t ∈ Q
    · simp only [if_pos hq, if_pos (hQA hq), table_weight_tilt]
      rw [mul_comm R]
      exact mul_le_mul_of_nonneg_left (hRatio t ht hq) (table_weight_nonneg w hw bs t)
    · simp only [if_neg hq]
      by_cases hh : t ∈ Accept
      · simpa [hh] using mul_nonneg (le_of_lt hR) (table_weight_nonneg w hw bs t)
      · simp [hh]
  apply (div_le_iff₀ (show 0 < 2*R by positivity)).2
  nlinarith [hQ.trans h]

/-- Normalization of the high/low exponential product under the ORIGINAL
    phase law. `F` is the phase factor, `G` the label factor. The inner row
    is normalized by translation of the phase, not by fixing the phase. -/
theorem phase_label_joint_factor {α γ : Type*} (S : Finset α) (T : Finset γ)
    (p : α → ℝ) (q G : γ → ℝ) (F : α → γ → ℝ)
    (hF : ∀ y ∈ T, (∑ x ∈ S, p x * F x y) = 1)
    (hG : (∑ y ∈ T, q y * G y) = 1) :
    (∑ xy ∈ T.product S, (q xy.1 * p xy.2) * (F xy.2 xy.1 * G xy.1)) = 1 := by
  rw [Finset.product_eq_sprod, Finset.sum_product]
  calc
    _ = ∑ y ∈ T, (q y * G y) * ∑ x ∈ S, p x * F x y := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = ∑ y ∈ T, q y * G y := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [hF y hy, mul_one]
    _ = 1 := hG

/-- Star/non-star mixture of normalized densities. This includes α=1;
    zero-mass star labels require no Radon-Nikodym division. -/
theorem star_mixture_normalized (alpha : ℝ) (S : Finset Ω) (f : Ω → ℝ)
    (h : (∑ x ∈ S, f x) = 1) :
    1-alpha + ∑ x ∈ S, alpha*f x = 1 := by
  rw [← Finset.mul_sum, h]
  ring

/-- Finite relative entropy order directly from log(t) ≤ t-1.
    The probabilities are strictly positive and both have mass one. -/
theorem finite_entropy_order (S : Finset Ω) (p q : Ω → ℝ)
    (hp : ∀ x ∈ S, 0 < p x) (hq : ∀ x ∈ S, 0 < q x)
    (hp1 : (∑ x ∈ S, p x) = 1) (hq1 : (∑ x ∈ S, q x) = 1) :
    (∑ x ∈ S, p x * (Real.log (q x) - Real.log (p x))) ≤ 0 := by
  calc
    _ ≤ ∑ x ∈ S, (q x - p x) := by
      apply Finset.sum_le_sum
      intro x hx
      have h := Real.log_le_sub_one_of_pos (div_pos (hq x hx) (hp x hx))
      rw [Real.log_div (ne_of_gt (hq x hx)) (ne_of_gt (hp x hx))] at h
      have h1 := mul_le_mul_of_nonneg_left h (le_of_lt (hp x hx))
      have he : p x * (q x / p x - 1) = q x-p x := by
        field_simp [ne_of_gt (hp x hx)] <;> ring
      simpa only [he] using h1
    _ = 0 := by rw [Finset.sum_sub_distrib,hp1,hq1,sub_self]

#print axioms table_centered_second
#print axioms centered_one_bound
#print axioms table_centered_energy
#print axioms triple_good_mass
#print axioms table_tilt_coverage
#print axioms phase_label_joint_factor
#print axioms star_mixture_normalized
#print axioms finite_entropy_order
end SubsetSumTransfer
-- BlockAcceptance.lean

open scoped BigOperators
namespace SubsetSumTransfer
variable {β Ω : Type*} [DecidableEq Ω]

noncomputable def scoreMean (menu : β → Finset Ω) (w X : β → Ω → ℝ) (bs : List β) : ℝ :=
  (bs.map (fun b => firstMoment (menu b) (w b) (X b))).sum

/-- Center each coordinate by its own actual tilted expectation. -/
theorem score_center_identity (menu : β → Finset Ω) (w X : β → Ω → ℝ)
    (bs : List β) (t : List Ω) (ht : t ∈ wholeTables menu bs) :
    tableScore X bs t = tableScore (centeredScore menu w X) bs t + scoreMean menu w X bs := by
  induction bs generalizing t with
  | nil =>
    have h : t = [] := by simpa [wholeTables] using ht
    subst t
    simp [tableScore, scoreMean]
  | cons b bs ih =>
    cases t with
    | nil => exact False.elim (whole_cons_not_nil menu b bs ht)
    | cons x xs =>
      have h := (mem_whole_cons menu b bs x xs).1 ht
      simp only [tableScore, centeredScore, scoreMean, List.map_cons, List.sum_cons] at *
      linarith [ih xs h.2]

/-- Directional error control for the actual sum of the approximate scores. -/
theorem score_lower_bound (menu : β → Finset Ω) (X Y : β → Ω → ℝ) (delta : ℝ)
    (h : ∀ b x, x ∈ menu b → X b x - delta ≤ Y b x)
    (bs : List β) (t : List Ω) (ht : t ∈ wholeTables menu bs) :
    tableScore X bs t - delta*(bs.length : ℝ) ≤ tableScore Y bs t := by
  induction bs generalizing t with
  | nil =>
    have he : t = [] := by simpa [wholeTables] using ht
    subst t
    simp [tableScore]
  | cons b bs ih =>
    cases t with
    | nil => exact False.elim (whole_cons_not_nil menu b bs ht)
    | cons x xs =>
      have hm := (mem_whole_cons menu b bs x xs).1 ht
      simp only [tableScore, List.length_cons, Nat.cast_succ]
      nlinarith [h b x hm.1, ih xs hm.2]

theorem score_square_upper (x r : ℝ) (hr : 0 ≤ r) (h : x^2 ≤ r^2) : x ≤ r := by
  by_contra! hn
  have hh := mul_pos (show 0 < x-r by linarith) (show 0 < x+r by linarith)
  nlinarith

theorem score_square_lower (x r : ℝ) (hr : 0 ≤ r) (h : x^2 ≤ r^2) : -r ≤ x := by
  have hh := score_square_upper (-x) r hr (by nlinarith : (-x)^2 ≤ r^2)
  linarith

noncomputable def blockPass (menu : β → Finset Ω) (H E : β → Ω → ℝ)
    (bs : List β) (highCut lowCut : ℝ) : Finset (List Ω) := by
  classical
  exact (wholeTables menu bs).filter (fun t => highCut ≤ tableScore H bs t ∧ lowCut ≤ tableScore E bs t)

/-- Complete finite one-block lower bound with score and density hypotheses.
    Concentration, high/low acceptance, likelihood bound and base-law mass are
    all conclusions, not probability premises. The actual filter construction
    must supply normalized weights, log ratios, score bounds and rounded cuts. -/
theorem block_acceptance_mass (menu : β → Finset Ω) (w H E D Htilde Etilde : β → Ω → ℝ)
    (bs : List β) (C delta r highCut lowCut logCap : ℝ)
    (hw : ∀ b x, 0 ≤ w b x)
    (hn : ∀ b, (∑ x ∈ menu b, w b x * Real.exp (D b x)) = 1)
    (hH : ∀ b x, x ∈ menu b → (H b x)^2 ≤ C^2)
    (hE : ∀ b x, x ∈ menu b → (E b x)^2 ≤ C^2)
    (hD : ∀ b x, x ∈ menu b → (D b x)^2 ≤ C^2)
    (hHt : ∀ b x, x ∈ menu b → H b x-delta ≤ Htilde b x)
    (hEt : ∀ b x, x ∈ menu b → E b x-delta ≤ Etilde b x)
    (hr : 0 < r) (hsmall : 6*((bs.length : ℝ)*C^2) ≤ r^2)
    (hhigh : highCut ≤ scoreMean menu (fun b x => w b x*Real.exp (D b x)) H bs-r-delta*(bs.length : ℝ))
    (hlow : lowCut ≤ scoreMean menu (fun b x => w b x*Real.exp (D b x)) E bs-r-delta*(bs.length : ℝ))
    (hcap : scoreMean menu (fun b x => w b x*Real.exp (D b x)) D bs+r ≤ logCap) :
    1/(2*Real.exp logCap) ≤ eventMass (wholeTables menu bs) (tableWeight w bs)
      (blockPass menu Htilde Etilde bs highCut lowCut) := by
  classical
  let v := fun b x => w b x * Real.exp (D b x)
  let T := wholeTables menu bs
  let a := fun t => tableScore (centeredScore menu v H) bs t
  let b := fun t => tableScore (centeredScore menu v E) bs t
  let c := fun t => tableScore (centeredScore menu v D) bs t
  let Q := tripleGood T a b c r
  have hv : ∀ i x, 0 ≤ v i x := fun i x => mul_nonneg (hw i x) (le_of_lt (Real.exp_pos _))
  have hvn : ∀ i, (∑ x ∈ menu i, v i x) = 1 := hn
  have hq : 1/2 ≤ eventMass T (tableWeight v bs) Q :=
    triple_good_mass T (tableWeight v bs) a b c r ((bs.length : ℝ)*C^2) hr
      (fun t _ => table_weight_nonneg v hv bs t) (table_mass_one menu v bs hvn)
      (table_centered_energy menu v H bs C hvn hv hH)
      (table_centered_energy menu v E bs C hvn hv hE)
      (table_centered_energy menu v D bs C hvn hv hD) hsmall
  have hgood : ∀ t ∈ Q, t ∈ T ∧ (a t)^2 ≤ r^2 ∧ (b t)^2 ≤ r^2 ∧ (c t)^2 ≤ r^2 := by
    intro t ht
    exact Finset.mem_filter.mp ht
  have hpass : Q ⊆ blockPass menu Htilde Etilde bs highCut lowCut := by
    intro t ht
    obtain ⟨hm,ha,hb,hc⟩ := hgood t ht
    have hh := score_square_lower (a t) r (le_of_lt hr) ha
    have he := score_square_lower (b t) r (le_of_lt hr) hb
    have idH := score_center_identity menu v H bs t hm
    have idE := score_center_identity menu v E bs t hm
    have lowH := score_lower_bound menu H Htilde delta hHt bs t hm
    have lowE := score_lower_bound menu E Etilde delta hEt bs t hm
    change -r ≤ tableScore (centeredScore menu v H) bs t at hh
    change -r ≤ tableScore (centeredScore menu v E) bs t at he
    change highCut ≤ scoreMean menu v H bs-r-delta*(bs.length : ℝ) at hhigh
    change lowCut ≤ scoreMean menu v E bs-r-delta*(bs.length : ℝ) at hlow
    exact Finset.mem_filter.mpr ⟨hm, by linarith, by linarith⟩
  have hratio : ∀ t ∈ T, t ∈ Q → tableWeight (fun i x => Real.exp (D i x)) bs t ≤ Real.exp logCap := by
    intro t ht hqt
    have hc := (hgood t hqt).2.2.2
    have hu := score_square_upper (c t) r (le_of_lt hr) hc
    change tableScore (centeredScore menu v D) bs t ≤ r at hu
    have hid := score_center_identity menu v D bs t ht
    change scoreMean menu v D bs+r ≤ logCap at hcap
    rw [table_exp_score menu D bs t ht]
    exact Real.exp_le_exp.mpr (by linarith)
  exact table_tilt_coverage menu w (fun i x => Real.exp (D i x)) bs Q
    (blockPass menu Htilde Etilde bs highCut lowCut) (Real.exp logCap)
    (Real.exp_pos _) hw hpass hratio hq
end SubsetSumTransfer
-- FiniteCircleFilter.lean
namespace SubsetSumTransfer
variable {G : Type*} [Fintype G] [DecidableEq G] [groupG : AddCommGroup G]
include groupG
/-- A finite-circle star label or a residue. The residue coordinate is w=z-theta,
    not theta itself; circle_reflect_sum certifies the change of variables. -/
def filterMenu : Finset (Option G) := insert none (Finset.univ.map ⟨some, fun _ _ h => Option.some.inj h⟩)

noncomputable def starLaw (α : ℝ) : Option G → ℝ
  | none => 1-α
  | some _ => α/(Fintype.card G : ℝ)

noncomputable def starLog (f : G → ℝ) : Option G → ℝ
  | none => 0
  | some w => Real.log (f w)

theorem star_sum (f : Option G → ℝ) :
    (∑ t ∈ (filterMenu : Finset (Option G)), f t) = f none + ∑ w : G, f (some w) := by
  unfold filterMenu
  rw [Finset.sum_insert (by simp), Finset.sum_map] <;> rfl

theorem star_law_nonneg (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1) (t : Option G) :
    0 ≤ starLaw α t := by
  cases t with
  | none => exact sub_nonneg.mpr hb
  | some w => exact div_nonneg ha (by positivity)

theorem star_tilt_normalized (α : ℝ) (f : G → ℝ) (hp : ∀ w, 0 < f w) (hn : circleMean f = 1) :
    (∑ t ∈ filterMenu, (starLaw α t : ℝ)*Real.exp (starLog f t)) = 1 := by
  rw [star_sum]
  simp only [starLaw, starLog, Real.exp_zero, mul_one]
  have he : (∑ w : G, α / (Fintype.card G : ℝ) * Real.exp (Real.log (f w))) = α * circleMean f := by
    calc
      _ = ∑ w : G, (α/(Fintype.card G : ℝ))*f w := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [Real.exp_log (hp w)]
      _ = _ := by rw [← Finset.mul_sum]; unfold circleMean; ring
  rw [he, hn]
  ring

theorem star_tilt_mean (α : ℝ) (f g : G → ℝ) (hp : ∀ w, 0 < f w) :
    (∑ t ∈ filterMenu, starLaw α t * Real.exp (starLog f t) * starLog g t) =
      α * circleMean (fun w => f w * Real.log (g w)) := by
  rw [star_sum]
  simp only [starLaw, starLog, Real.exp_zero, mul_one, mul_zero, zero_add, circleMean]
  calc
    _ = ∑ w : G, (α/(Fintype.card G : ℝ))*(f w*Real.log (g w)) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Real.exp_log (hp w)]
      ring
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Actual exponential filter, not an assumed success distribution. -/
theorem concrete_filter_tilt (r s : G → ℝ) (x : G) (α : ℝ) :
    (∑ t ∈ filterMenu, starLaw α t * Real.exp (starLog (filterK r s x) t)) = 1 :=
  star_tilt_normalized α _ (exp_density_positive _) (exp_density_mean _)

theorem concrete_filter_high_mean (r s : G → ℝ) (x : G) (κ α : ℝ) :
    (∑ t ∈ filterMenu, starLaw α t * Real.exp (starLog (filterK r s x) t) *
      starLog (fun w => filterF r κ (x+w)) t) =
      α * circleMean (fun w => filterK r s x w * Real.log (filterF r κ (x+w))) :=
  star_tilt_mean α _ _ (exp_density_positive _)

theorem concrete_filter_low_mean (r s : G → ℝ) (x : G) (κ α : ℝ) :
    (∑ t ∈ filterMenu, starLaw α t * Real.exp (starLog (filterK r s x) t) * starLog (filterG s κ) t) =
      α * circleMean (fun w => filterK r s x w * Real.log (filterG s κ w)) :=
  star_tilt_mean α _ _ (exp_density_positive _)

theorem concrete_filter_lr_mean (r s : G → ℝ) (x : G) (α : ℝ) :
    (∑ t ∈ filterMenu, starLaw α t * Real.exp (starLog (filterK r s x) t) * starLog (filterK r s x) t) =
      α * circleMean (fun w => filterK r s x w * Real.log (filterK r s x w)) :=
  star_tilt_mean α _ _ (exp_density_positive _)

/-- The uniform circle really is a probability distribution. -/
theorem circle_mean_one : circleMean (fun _ : G => (1:ℝ)) = 1 := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card G))
  simp [circleMean, hc]

theorem star_base_normalized (α : ℝ) : (∑ t ∈ (filterMenu : Finset (Option G)), starLaw α t) = 1 := by
  have h := star_tilt_normalized α (fun _ : G => (1:ℝ)) (fun _ => by norm_num) circle_mean_one
  have he : ∀ t : Option G, Real.exp (starLog (fun _ : G => (1:ℝ)) t) = 1 := by
    intro t
    cases t <;> simp [starLog]
  simpa only [he, mul_one] using h

/-- Single-digit moment for a fixed phase. The shifted density has mean one. -/
theorem star_fixed_shift_moment (f : G → ℝ) (α : ℝ) (x : G)
    (hp : ∀ w, 0 < f w) (hn : circleMean f = 1) :
    (∑ t ∈ filterMenu, starLaw α t * Real.exp (starLog (fun w => f (x+w)) t)) = 1 :=
  star_tilt_normalized α _ (fun w => hp (x+w)) ((circle_mean_shift f x).trans hn)

/-- Joint score normalization over uniform phase AND labels, not conditioned
on a fixed phase. The phase variable here is the translated phase x, uniform
by circle_shift_sum. -/
theorem star_joint_phase_moment (f g : G → ℝ) (α : ℝ)
    (hf : ∀ w, 0 < f w) (hg : ∀ w, 0 < g w)
    (hnf : circleMean f = 1) (hng : circleMean g = 1) :
    (∑ t ∈ (filterMenu : Finset (Option G)).product (Finset.univ : Finset G),
      (starLaw α t.1 * (1/(Fintype.card G : ℝ))) *
        (Real.exp (starLog (fun w => f (t.2+w)) t.1) * Real.exp (starLog g t.1))) = 1 := by
  apply phase_label_joint_factor (Finset.univ : Finset G) filterMenu
    (fun _ => 1/(Fintype.card G : ℝ)) (starLaw α) (fun t => Real.exp (starLog g t))
    (fun x t => Real.exp (starLog (fun w => f (x+w)) t))
  · intro t ht
    cases t with
    | none =>
      have h : (∑ x : G, (1/(Fintype.card G : ℝ))*1) = 1 := by
        rw [← Finset.mul_sum]
        have h' := (circle_mean_one (G := G))
        unfold circleMean at h'
        simpa [div_eq_mul_inv, mul_comm] using h'
      simpa [starLog] using h
    | some w =>
      have he : (∑ x : G, (1/(Fintype.card G : ℝ))*Real.exp (starLog (fun v => f (x+v)) (some w))) =
          ∑ x : G, (1/(Fintype.card G : ℝ))*f (w+x) := by
        apply Finset.sum_congr rfl
        intro x hx
        change (1/(Fintype.card G : ℝ))*Real.exp (Real.log (f (x+w))) = (1/(Fintype.card G : ℝ))*f (w+x)
        rw [Real.exp_log (hf (x+w)), add_comm x w]
      rw [he]
      have h : circleMean (fun x => f (w+x)) = 1 := (circle_mean_shift f w).trans hnf
      unfold circleMean at h
      rw [← Finset.mul_sum]
      simpa [div_eq_mul_inv, add_comm, mul_comm] using h
  · exact star_tilt_normalized α g hg hng
end SubsetSumTransfer
-- FrozenBlockBridge.lean

open scoped BigOperators
namespace SubsetSumTransfer
variable {G β : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

noncomputable def filterHigh (r : G → ℝ) (κ : ℝ) (x : β → G) : β → Option G → ℝ :=
  fun b => starLog (fun w => filterF r κ (x b+w))
noncomputable def filterLow (s : G → ℝ) (κ : ℝ) : β → Option G → ℝ :=
  fun _ => starLog (filterG s κ)
noncomputable def filterLR (r s : G → ℝ) (x : β → G) : β → Option G → ℝ :=
  fun b => starLog (filterK r s (x b))

noncomputable def filterBase (α : ℝ) : β → Option G → ℝ := fun _ => starLaw α
noncomputable def filterTilt (r s : G → ℝ) (x : β → G) (α : ℝ) : β → Option G → ℝ :=
  fun b t => filterBase α b t * Real.exp (filterLR r s x b t)

noncomputable def filterMeanTotal (r s : G → ℝ) (x : β → G) (f : β → G → ℝ)
    (bs : List β) : ℝ :=
  (bs.map (fun b => circleMean (fun w => filterK r s (x b) w * Real.log (f b w)))).sum

theorem filter_score_mean (r s : G → ℝ) (x : β → G) (f : β → G → ℝ) (α : ℝ) (bs : List β) :
    scoreMean (fun _ : β => filterMenu) (filterTilt r s x α) (fun b => starLog (f b)) bs =
      α * filterMeanTotal r s x f bs := by
  induction bs with
  | nil => simp [scoreMean, filterMeanTotal]
  | cons b bs ih =>
    simp only [scoreMean, filterMeanTotal, List.map_cons, List.sum_cons] at *
    have h : firstMoment filterMenu (filterTilt r s x α b) (starLog (f b)) =
        α * circleMean (fun w => filterK r s (x b) w * Real.log (f b w)) := by
      exact star_tilt_mean α _ _ (exp_density_positive _)
    rw [h, ih]
    ring

theorem star_score_square (f : G → ℝ) (C : ℝ) (h : ∀ w, |Real.log (f w)| ≤ C)
    (t : Option G) : (starLog f t)^2 ≤ C^2 := by
  cases t with
  | none => simp [starLog, sq_nonneg]
  | some w =>
    change (Real.log (f w))^2 ≤ C^2
    have hh := abs_le.mp (h w)
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith [hh.1] : 0 ≤ C+Real.log (f w))]

theorem filter_lr_square (r s : G → ℝ) (x : β → G) (R S C : ℝ)
    (hr : ∀ w, |r w| ≤ R) (hs : ∀ w, |s w| ≤ S) (hC : 2*(R+S) ≤ C) (b : β) (t : Option G) :
    (filterLR r s x b t)^2 ≤ C^2 := by
  apply star_score_square
  intro w
  have h : ∀ v : G, |r (x b+v)+s v| ≤ R+S := fun v =>
    (abs_add_le _ _).trans (add_le_add (hr _) (hs _))
  exact (exp_density_log_bound _ _ h w).trans hC

theorem filter_high_square (r : G → ℝ) (κ : ℝ) (x : β → G) (R C : ℝ)
    (hk : 0 ≤ κ) (hr : ∀ w, |r w| ≤ R) (hC : 2*κ*R ≤ C) (b : β) (t : Option G) :
    (filterHigh r κ x b t)^2 ≤ C^2 := by
  apply star_score_square
  intro w
  have h : ∀ v : G, |κ*r v| ≤ κ*R := by
    intro v
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (hr v) hk
  have hb := exp_density_log_bound (fun v => κ*r v) (κ*R) h (x b+w)
  exact hb.trans (by linarith only [hC])

theorem filter_low_square (s : G → ℝ) (κ : ℝ) (R C : ℝ)
    (hk : 0 ≤ κ) (hs : ∀ w, |s w| ≤ R) (hC : 2*κ*R ≤ C) (b : β) (t : Option G) :
    (filterLow (β := β) s κ b t)^2 ≤ C^2 := by
  apply star_score_square
  intro w
  have h : ∀ v : G, |κ*s v| ≤ κ*R := by
    intro v
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (hs v) hk
  have hb := exp_density_log_bound (fun v => κ*s v) (κ*R) h w
  exact hb.trans (by linarith only [hC])

/-- Complete finite block acceptance for the actual exponential filter.
Rounded D/A/E are per-coordinate natural-log quantities. The direction of
rounding is expressed without division, including the finite block size. -/
theorem concrete_block_acceptance (r s : G → ℝ) (x : β → G) (κ α R S C eps D A E : ℝ)
    (bs : List β) (Htilde Etilde : β → Option G → ℝ)
    (hk : 0 ≤ κ) (ha : 0 ≤ α) (ha1 : α ≤ 1)
    (hr : ∀ w, |r w| ≤ R) (hs : ∀ w, |s w| ≤ S)
    (hC : 2*(R+S) ≤ C) (hCH : 2*κ*R ≤ C) (hCE : 2*κ*S ≤ C)
    (heps : 0 < eps) (hbs : 0 < (bs.length : ℝ))
    (hsize : 6*((bs.length : ℝ)*C^2) ≤ (eps*(bs.length : ℝ))^2)
    (hHt : ∀ b t, t ∈ filterMenu → filterHigh r κ x b t-eps ≤ Htilde b t)
    (hEt : ∀ b t, t ∈ filterMenu → filterLow s κ b t-eps ≤ Etilde b t)
    (hA : (bs.length : ℝ)*A ≤ filterMeanTotal r s x (fun b w => filterF r κ (x b+w)) bs)
    (hE : (bs.length : ℝ)*E ≤ filterMeanTotal r s x (fun _ => filterG s κ) bs)
    (hD : filterMeanTotal r s x (fun b => filterK r s (x b)) bs ≤ (bs.length : ℝ)*D) :
    1/(2*Real.exp ((α*D+eps)*(bs.length : ℝ))) ≤
      eventMass (wholeTables (fun _ : β => filterMenu) bs) (tableWeight (filterBase α) bs)
        (blockPass (fun _ : β => filterMenu) Htilde Etilde bs
          ((α*A-3*eps)*(bs.length : ℝ)) ((α*E-3*eps)*(bs.length : ℝ))) := by
  apply block_acceptance_mass (fun _ : β => filterMenu) (filterBase α)
    (filterHigh r κ x) (filterLow s κ) (filterLR r s x) Htilde Etilde bs C eps (eps*(bs.length : ℝ))
  · exact fun _ t => star_law_nonneg α ha ha1 t
  · exact fun b => concrete_filter_tilt r s (x b) α
  · exact fun b t _ => filter_high_square r κ x R C hk hr hCH b t
  · exact fun b t _ => filter_low_square s κ S C hk hs hCE b t
  · exact fun b t _ => filter_lr_square r s x R S C hr hs hC b t
  · exact hHt
  · exact hEt
  · exact mul_pos heps hbs
  · exact hsize
  · change _ ≤ scoreMean _ (filterTilt r s x α) _ bs - _ - _
    unfold filterHigh
    rw [filter_score_mean]
    have hh := mul_le_mul_of_nonneg_left hA ha
    nlinarith only [hh, mul_nonneg (le_of_lt heps) (le_of_lt hbs)]
  · change _ ≤ scoreMean _ (filterTilt r s x α) _ bs - _ - _
    unfold filterLow
    rw [filter_score_mean]
    have hh := mul_le_mul_of_nonneg_left hE ha
    nlinarith only [hh, mul_nonneg (le_of_lt heps) (le_of_lt hbs)]
  · change scoreMean _ (filterTilt r s x α) _ bs + _ ≤ _
    unfold filterLR
    rw [filter_score_mean]
    have hh := mul_le_mul_of_nonneg_left hD ha
    nlinarith only [hh]

end SubsetSumTransfer
#print axioms SubsetSumTransfer.concrete_block_acceptance
