import Lean

namespace SpeedrunDraft

/-- Remaining rectangle in a two-pointer search. The right endpoint is exclusive. -/
def rectangle (a b : Nat → Nat) (L t i j : Nat) : Prop :=
  ∃ u v : Nat, i ≤ u ∧ u < L ∧ v < j ∧ a u + b v = t

def increasingPrefix (a : Nat → Nat) (L : Nat) : Prop :=
  ∀ u v, u ≤ v → v < L → a u ≤ a v

theorem rectangle_empty (a b : Nat → Nat) (L t i j : Nat)
    (h : L ≤ i ∨ j = 0) : ¬ rectangle a b L t i j := by
  rintro ⟨u, v, hi, hu, hv, _⟩
  omega

theorem rectangle_drop_left (a b : Nat → Nat) (L R t i j : Nat)
    (hs : increasingPrefix b R) (hj : j ≤ R)
    (hsmall : a i + b (j - 1) < t) :
    rectangle a b L t i j ↔ rectangle a b L t (i + 1) j := by
  constructor
  · rintro ⟨u, v, hi, hu, hv, he⟩
    have hne : u ≠ i := by
      intro h
      subst u
      have hle := hs v (j - 1) (by omega) (by omega)
      omega
    exact ⟨u, v, by omega, hu, hv, he⟩
  · rintro ⟨u, v, hi, hu, hv, he⟩
    exact ⟨u, v, by omega, hu, hv, he⟩

theorem rectangle_drop_right (a b : Nat → Nat) (L t i j : Nat)
    (hs : increasingPrefix a L) (hlarge : t < a i + b (j - 1)) :
    rectangle a b L t i j ↔ rectangle a b L t i (j - 1) := by
  constructor
  · rintro ⟨u, v, hi, hu, hv, he⟩
    have hne : v ≠ j - 1 := by
      intro h
      rw [h] at he
      have hle := hs i u hi hu
      omega
    exact ⟨u, v, hi, hu, by omega, he⟩
  · rintro ⟨u, v, hi, hu, hv, he⟩
    exact ⟨u, v, hi, hu, by omega, he⟩

/-- Executable natural-number scan. None is fuel exhaustion, not rejection. -/
def scan (a b : Nat → Nat) (L t : Nat) : Nat → Nat → Nat → Option Bool
  | 0, _, _ => none
  | fuel + 1, i, j =>
    if i < L then
      if 0 < j then
        if a i + b (j - 1) < t then scan a b L t fuel (i + 1) j
        else if t < a i + b (j - 1) then scan a b L t fuel i (j - 1)
        else some true
      else some false
    else some false

/-- The invariant and termination proof are simultaneous. No assumption of
    distinct sums, and no hidden unbounded search. -/
theorem scan_correct (a b : Nat → Nat) (L R t : Nat)
    (ha : increasingPrefix a L) (hb : increasingPrefix b R)
    (fuel i j : Nat) (hi : i ≤ L) (hj : j ≤ R)
    (hf : L - i + j < fuel) :
    ∃ verdict : Bool, scan a b L t fuel i j = some verdict ∧
      (verdict = true ↔ rectangle a b L t i j) := by
  induction fuel generalizing i j with
  | zero => omega
  | succ fuel ih =>
    by_cases hleft : i < L
    · by_cases hright : 0 < j
      · by_cases hsmall : a i + b (j - 1) < t
        · obtain ⟨v, hv, hp⟩ := ih (i + 1) j (by omega) hj (by omega)
          refine ⟨v, ?_, hp.trans (rectangle_drop_left a b L R t i j hb hj hsmall).symm⟩
          simpa only [scan, if_pos hleft, if_pos hright, if_pos hsmall] using hv
        · by_cases hlarge : t < a i + b (j - 1)
          · obtain ⟨v, hv, hp⟩ := ih i (j - 1) hi (by omega) (by omega)
            refine ⟨v, ?_, hp.trans (rectangle_drop_right a b L t i j ha hlarge).symm⟩
            simpa only [scan, if_pos hleft, if_pos hright, if_neg hsmall, if_pos hlarge] using hv
          · refine ⟨true, by simp [scan, hleft, hright, hsmall, hlarge], ?_⟩
            constructor
            · intro _
              exact ⟨i, j - 1, Nat.le_refl _, hleft, by omega, by omega⟩
            · intro _; rfl
      · refine ⟨false, by simp [scan, hleft, hright], ?_⟩
        constructor
        · intro h; cases h
        · intro h
          exact False.elim (rectangle_empty a b L t i j (Or.inr (by omega)) h)
    · refine ⟨false, by simp [scan, hleft], ?_⟩
      constructor
      · intro h; cases h
      · intro h
        exact False.elim (rectangle_empty a b L t i j (Or.inl (by omega)) h)

theorem scan_full_rectangle (a b : Nat → Nat) (L R t : Nat)
    (ha : increasingPrefix a L) (hb : increasingPrefix b R) :
    ∃ verdict : Bool, scan a b L t (L + R + 1) 0 R = some verdict ∧
      (verdict = true ↔ ∃ u v, u < L ∧ v < R ∧ a u + b v = t) := by
  obtain ⟨v, hv, hp⟩ := scan_correct a b L R t ha hb (L + R + 1) 0 R
    (Nat.zero_le _) (Nat.le_refl _) (by omega)
  refine ⟨v, hv, hp.trans ?_⟩
  simp [rectangle]

#print axioms rectangle_empty
#print axioms rectangle_drop_left
#print axioms rectangle_drop_right
#print axioms scan_correct
#print axioms scan_full_rectangle
end SpeedrunDraft
