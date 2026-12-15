import Frozen
open Stage46 Finset
namespace Stage47
set_option maxHeartbeats 1000000
def fits (a b : Box) := a.ok && b.ok && decide (b.lo ≤ a.lo) && decide (a.hi ≤ b.hi)
theorem fits_ok {a b : Box} {x : ℝ} (h : Holds a x) (e : fits a b = true) :
    b.ok = true ∧ Holds b x := by
  simp [fits] at e
  obtain ⟨⟨⟨p,q⟩,u⟩,v⟩ := e
  exact ⟨q,fun _ => ⟨(leVal u).trans (h p).1,(h p).2.trans (leVal v)⟩⟩

/-- Digit extraction is only a way to present a table of guesses. No
    packing assumption is needed, since each value is checked after decoding. -/
def get (t i : ℕ) : ℕ := (t >>> (144*i)) % (2^144)
def guess (t i : ℕ) (offset rad : ℤ) : Box :=
  widen (point ((get t i : ℤ) - offset)) rad

def allB (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _,0 => true
  | i,k+1 => f i && allB f (i+1) k
theorem allB_ok {f : ℕ → Bool} {i k : ℕ} (e : allB f i k = true) :
    ∀ j, i ≤ j → j < i+k → f j = true := by
  induction k generalizing i with
  | zero => intros; omega
  | succ k ih =>
    rw [allB,Bool.and_eq_true] at e
    intro j h₁ h₂
    by_cases h : i = j
    · exact h ▸ e.1
    exact ih e.2 _ (by omega) (by omega)
def tab (ct st i : ℕ) := (guess ct i (2*D) 1000000000000,guess st i (2*D) 1000000000000)
def tabCheck (n ct st i : ℕ) :=
  let a := trig (angle n i)
  let b := tab ct st i
  fits a.1 b.1 && fits a.2 b.2
def AtAll (n : ℕ) (f : ℕ → Bool) := ∀ i < n, f i = true
theorem tab_ok {n ct st : ℕ} (hn : 0 < n) (h : AtAll n (tabCheck n ct st)) (i : ℕ) :
    Holds (tab ct st (i%n)).1 (Real.cos (node n i)) ∧
    Holds (tab ct st (i%n)).2 (Real.sin (node n i)) := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp (h (i%n) (Nat.mod_lt _ hn))
  exact ⟨(fits_ok (table_ok hn i).1 p).2,(fits_ok (table_ok hn i).2 q).2⟩

def polyBox (a : List ℤ) (n ct st i : ℕ) : Box :=
  total (fun j =>
    let t := tab ct st (((j+1)*i)%n)
    add (mul (frac (entry a j) coeffDen) t.1)
        (mul (frac (entry a (j+16)) coeffDen) t.2)) 16

theorem polyBox_ok (a : List ℤ) {n ct st : ℕ} (hn : 0 < n) (h : AtAll n (tabCheck n ct st)) (i : ℕ) :
    Holds (polyBox a n ct st i) (trigR a (node n i)) := by
  apply total_ok
  intro j _
  have t := tab_ok hn h ((j+1)*i)
  have e : node n ((j+1)*i) = (↑j+1)*node n i := by unfold node; push_cast; ring
  rw [e] at t
  exact add_ok (mul_ok (frac_ok _ _) t.1) (mul_ok (frac_ok _ _) t.2)
#print axioms tab_ok
#print axioms polyBox_ok
end Stage47
