import Range38
import Range63
import Range96
import Range116
import Range136
import Range156
import Range176
import Range196
import Range216
import Range236

namespace Stage47
theorem allMiddle : Span 38 256 := by
  refine Stage47.append range38 ?_
  refine Stage47.append range63 ?_
  refine Stage47.append range96 ?_
  refine Stage47.append range116 ?_
  refine Stage47.append range136 ?_
  refine Stage47.append range156 ?_
  refine Stage47.append range176 ?_
  refine Stage47.append range196 ?_
  refine Stage47.append range216 ?_
  exact range236

theorem finite38 (P : ℕ) (h : 38 ≤ P) :
    actual P false < rhoC ∧ actual P true < rhoC :=
  uniformC allMiddle P h

theorem finite36 (P : ℕ) (h : 36 ≤ P) :
    actual P false < rhoF ∧ actual P true < rhoF :=
  uniformF (uniformC allMiddle) P h

theorem sharpF (n : ℕ) : From n rhoF ↔ 36 ≤ n := by
  constructor
  · intro hall
    by_contra hn
    exact (not_lt_of_ge counter35.1.le) (hall 35 (by omega)).1
  · exact fun hn P hp => finite36 P (hn.trans hp)

theorem sharpC (n : ℕ) : From n rhoC ↔ 38 ≤ n := by
  constructor
  · intro hall
    by_contra hn
    exact (not_lt_of_ge counter37.2.2.le) (hall 37 (by omega)).2
  · exact fun hn P hp => finite38 P (hn.trans hp)

#print axioms allMiddle
#print axioms finite38
#print axioms finite36
#print axioms sharpF
#print axioms sharpC
end Stage47
