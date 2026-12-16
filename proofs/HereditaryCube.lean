import HereditaryBudget

/-! Finite binary-cube implementation of the hereditary distance induction.
Draft for Lean 4.19.0 / Mathlib v4.19.0; not compiled in this environment.
The index is the dimension. A family is its complete Boolean membership tree.
-/
namespace SmallLayer
namespace Cube

inductive Mask : ℕ → Type where
  | nil : Mask 0
  | off {n : ℕ} : Mask n → Mask (n+1)
  | on {n : ℕ} : Mask n → Mask (n+1)

inductive Family : ℕ → Type where
  | leaf : Bool → Family 0
  | fork {n : ℕ} : Family n → Family n → Family (n+1)

/-- Cardinality of the family. -/
def card : {n : ℕ} → Family n → ℕ
  | _, .leaf b => if b then 1 else 0
  | _, .fork l r => card l + card r

/-- Pointwise inclusion of membership trees. -/
def included : {n : ℕ} → Family n → Family n → Prop
  | _, .leaf b, .leaf c => b = true → c = true
  | _, .fork l r, .fork l' r' => included l l' ∧ included r r'

/-- Recursive characterization of downward closure. -/
def hereditary : {n : ℕ} → Family n → Prop
  | _, .leaf _ => True
  | _, .fork l r => hereditary l ∧ hereditary r ∧ included r l

def member : {n : ℕ} → Family n → Mask n → Prop
  | _, .leaf b, .nil => b = true
  | _, .fork l _, .off u => member l u
  | _, .fork _ r, .on u => member r u

/-- Coordinatewise inclusion of masks. -/
def fits : {n : ℕ} → Mask n → Mask n → Prop
  | _, .nil, .nil => True
  | _, .off j, .off u => fits j u
  | _, .off j, .on u => fits j u
  | _, .on _, .off _ => False
  | _, .on j, .on u => fits j u

/-- 2 to the power of the number of deleted coordinates, for J ⊆ U. -/
def eraseWeight : {n : ℕ} → Mask n → Mask n → ℕ
  | _, .nil, .nil => 1
  | _, .off j, .off u => eraseWeight j u
  | _, .off j, .on u => 2 * eraseWeight j u
  | _, .on j, .off u => eraseWeight j u -- irrelevant when not `fits`
  | _, .on j, .on u => eraseWeight j u

/-- Minimum deletion weight, on nonempty hereditary families. The value
on an empty family is immaterial; an empty upper section is skipped. -/
def cost : {n : ℕ} → Family n → Mask n → ℕ
  | _, .leaf _, .nil => 1
  | _, .fork l _, .off u => cost l u
  | _, .fork l r, .on u =>
      if card r = 0 then 2 * cost l u else min (2 * cost l u) (cost r u)

/-- Integer weighted summation over the cube; the absent bit has weight 2. -/
def integrate : (n : ℕ) → (Mask n → ℕ) → ℕ
  | 0, f => f .nil
  | n+1, f => 2 * integrate n (fun u => f (.off u)) +
      integrate n (fun u => f (.on u))

def moment {n : ℕ} (f : Family n) : ℕ := integrate n (cost f)

/-- Inclusion implies the corresponding cardinality comparison. -/
theorem card_mono : ∀ {n : ℕ} (f g : Family n),
    included f g → card f ≤ card g := by
  intro n f
  induction f with
  | leaf b =>
      intro g h
      cases g with
      | leaf c => cases b <;> cases c <;> simp_all [included, card]
  | fork l r ihl ihr =>
      intro g h
      cases g with
      | fork l' r' =>
          exact Nat.add_le_add (ihl l' h.1) (ihr r' h.2)

/-- Membership certifies positive family cardinality. -/
theorem member_pos : ∀ {n : ℕ} (f : Family n) (u : Mask n),
    member f u → 0 < card f := by
  intro n f
  induction f with
  | leaf b =>
      intro u h
      cases u
      cases b <;> simp_all [member, card]
  | fork l r ihl ihr =>
      intro u h
      cases u with
      | off u =>
          have hp := ihl u h
          simp only [card]
          omega
      | on u =>
          have hp := ihr u h
          simp only [card]
          omega

/-- Recursive cost is no larger than any admissible deletion witness. -/
theorem cost_lower : ∀ {n : ℕ} (f : Family n) (u j : Mask n),
    member f j → fits j u → cost f u ≤ eraseWeight j u := by
  intro n f
  induction f with
  | leaf b =>
      intro u j hm hf
      cases u
      cases j
      exact le_rfl
  | fork l r ihl ihr =>
      intro u j hm hf
      cases u with
      | off u =>
          cases j with
          | off j => exact ihl u j hm hf
          | on j => exact False.elim hf
      | on u =>
          cases j with
          | off j =>
              have h := Nat.mul_le_mul_left 2 (ihl u j hm hf)
              simp only [cost, eraseWeight]
              split
              · exact h
              · exact le_trans (min_le_left _ _) h
          | on j =>
              have hp := member_pos r j hm
              have hz : card r ≠ 0 := by omega
              simp only [cost, eraseWeight, if_neg hz]
              exact le_trans (min_le_right _ _) (ihr u j hm hf)

/-- The recursively computed minimum is attained, including empty sections. -/
theorem cost_attained : ∀ {n : ℕ} (f : Family n), hereditary f →
    0 < card f → ∀ u : Mask n, ∃ j : Mask n,
    member f j ∧ fits j u ∧ cost f u = eraseWeight j u := by
  intro n f
  induction f with
  | leaf b =>
      intro hh hp u
      cases u
      cases b with
      | false => simp [card] at hp
      | true => exact ⟨.nil, rfl, trivial, rfl⟩
  | fork l r ihl ihr =>
      intro hh hp u
      have hrl : card r ≤ card l := card_mono r l hh.2.2
      have hl : 0 < card l := by
        simp only [card] at hp
        omega
      cases u with
      | off u =>
          obtain ⟨j, hm, hf, he⟩ := ihl hh.1 hl u
          exact ⟨.off j, hm, hf, he⟩
      | on u =>
          obtain ⟨j, hm, hf, he⟩ := ihl hh.1 hl u
          by_cases hz : card r = 0
          · refine ⟨.off j, hm, hf, ?_⟩
            simp only [cost, eraseWeight, if_pos hz, he]
          · have hr : 0 < card r := by omega
            by_cases hmin : 2 * cost l u ≤ cost r u
            · refine ⟨.off j, hm, hf, ?_⟩
              simp only [cost, eraseWeight, if_neg hz]
              rw [min_eq_left hmin, he]
            · obtain ⟨j', hm', hf', he'⟩ := ihr hh.2.1 hr u
              refine ⟨.on j', hm', hf', ?_⟩
              have hmin' : cost r u ≤ 2 * cost l u := by omega
              simp only [cost, eraseWeight, if_neg hz]
              rw [min_eq_right hmin', he']

/-- Monotonicity of integer-weighted cube integration. -/
theorem integrate_mono : ∀ (n : ℕ) (f g : Mask n → ℕ),
    (∀ u, f u ≤ g u) → integrate n f ≤ integrate n g := by
  intro n
  induction n with
  | zero => intro f g h; exact h .nil
  | succ n ih =>
      intro f g h
      simp only [integrate]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left 2 (ih _ _ (fun u => h (.off u))))
        (ih _ _ (fun u => h (.on u)))

/-- A factor of two can be taken outside the integral. -/
theorem integrate_twice : ∀ (n : ℕ) (f : Mask n → ℕ),
    integrate n (fun u => 2 * f u) = 2 * integrate n f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
      intro f
      simp only [integrate, ih]
      ring

/-- Contribution of the upper section of a family. -/
def upperMoment {n : ℕ} (l r : Family n) : ℕ :=
  integrate n (fun u => cost (.fork l r) (.on u))

theorem moment_fork {n : ℕ} (l r : Family n) :
    moment (.fork l r) = 2 * moment l + upperMoment l r := by
  rfl

theorem upper_le_twice {n : ℕ} (l r : Family n) :
    upperMoment l r ≤ 2 * moment l := by
  unfold upperMoment moment
  rw [← integrate_twice]
  apply integrate_mono
  intro u
  simp only [cost]
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem upper_le_right {n : ℕ} (l r : Family n) (hr : card r ≠ 0) :
    upperMoment l r ≤ moment r := by
  unfold upperMoment moment
  apply integrate_mono
  intro u
  simp only [cost, if_neg hr]
  exact min_le_right _ _

/-- Main hereditary-distance inequality in exact integer form. -/
theorem hereditary_moment_budget : ∀ {n : ℕ} (f : Family n),
    hereditary f → card f * moment f ≤ 6^n := by
  intro n f
  induction f with
  | leaf b => cases b <;> simp [card, moment, integrate, cost]
  | @fork n l r ihl ihr =>
      intro hh
      have hrl : card r ≤ card l := card_mono r l hh.2.2
      by_cases hz : card l = 0
      · have hr : card r = 0 := by omega
        simp [card, hz, hr]
      · have hl : 0 < card l := by omega
        have hby : card r * upperMoment l r ≤ 6^n := by
          by_cases hr : card r = 0
          · simp [hr]
          · exact le_trans (Nat.mul_le_mul_left (card r) (upper_le_right l r hr))
              (ihr hh.2.1)
        rw [moment_fork]
        change (card l + card r) * (2 * moment l + upperMoment l r) ≤ 6^(n+1)
        exact hereditary_budget_step n (card l) (card r) (moment l)
          (upperMoment l r) hl hrl (ihl hh.1) hby (upper_le_twice l r)

#print axioms card_mono
#print axioms member_pos
#print axioms cost_lower
#print axioms cost_attained
#print axioms integrate_mono
#print axioms integrate_twice
#print axioms moment_fork
#print axioms upper_le_twice
#print axioms upper_le_right
#print axioms hereditary_moment_budget

end Cube
end SmallLayer
