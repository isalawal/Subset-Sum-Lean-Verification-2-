import EmitLoop50
import Find50

/-! Linearize a rectangular bank of pairs into two signed streams and a
    scratch output interval. The posterior uses the exact Find50.table
    specification without an oracle for candidate indices. -/
namespace Stage50.Emit
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine Stage49.Lock Stage50.Fix
variable {n w a B : Nat} {x : Instance n} {m u : Mem w}
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def row (n : Nat) (l : Raw) : Find.Row :=
  l.map (fun p => (value n p.1, value n p.2))

def rows (n : Nat) (ls : List Raw) : List Find.Row := ls.map (row n)

def fields : Raw → List Pair → List Pair
  | [], right => right
  | p::l,right => p.1::p.2::fields l right

def flat : List Raw → List Pair
  | [] => []
  | l :: ls => fields l (flat ls)

theorem len (n : Nat) (ls : List Raw) : (rows n ls).length = ls.length := List.length_map _

theorem fields_length (l : Raw) (r : List Pair) :
    (fields l r).length = 2*l.length + r.length := by
  induction l with
  | nil => simp [fields]
  | cons p l ih => rw [fields,List.length_cons,List.length_cons,ih,List.length_cons]; omega

theorem flat_length (ls : List Raw) (h : ∀ l ∈ ls, l.length = n) :
    (flat ls).length = 2*n*ls.length := by
  induction ls with
  | nil => simp [flat]
  | cons l ls ih =>
    rw [flat,fields_length,h l (by simp),ih (fun x hx => h x (by simp [hx])),
        List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem Written.next {c : Pair} {cs : List Pair} (h : Written m n a (c::cs)) :
    Written m n (a+1) cs := by
  intro i p hp
  rw [show a+1+i=a+(i+1) by omega]
  exact h (i+1) p (by simpa using hp)

theorem Written.bank (l : Raw) (r : List Pair) (h : Written m n a (fields l r)) :
    Mask.Bank m a (row n l) ∧ Written m n (a+2*l.length) r := by
  induction l generalizing a with
  | nil =>
    refine ⟨?_,h⟩
    intro i p hp; simp [row] at hp
  | cons p l ih =>
    rw [fields] at h
    obtain ⟨hd,ht⟩ := ih h.next.next
    refine ⟨?_,?_⟩
    · intro i q he
      cases i with
      | zero =>
        simp only [row,List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at he
        subst q
        exact ⟨h 0 p.1 rfl,h 1 p.2 rfl,Nat.min_le_left _ _,Nat.min_le_left _ _⟩
      | succ i =>
        rw [show a+2*i.succ = a+1+1+2*i by omega]
        exact hd i q (by simpa [row] using he)
    · rw [List.length_cons,show a+2*(l.length+1)=a+1+1+2*l.length by omega]
      exact ht

theorem Written.table (ls : List Raw) (hw : ∀ l ∈ ls, l.length = n)
    (h : Written m n a (flat ls)) : Find.table n m a (rows n ls) := by
  induction ls generalizing a with
  | nil => trivial
  | cons l ls ih =>
    obtain ⟨hd,ht⟩ := h.bank l (flat ls)
    have hl := hw l (by simp)
    rw [hl] at ht
    exact ⟨(List.length_map _).trans hl,hd,ih (fun x hx => hw x (by simp [hx])) ht⟩

theorem Frame.seal {m z : Memory x} {endp : Nat} (h : Frame m z a endp)
    (hs : Seal x m B) (hb : (m 127).toNat ≤ a) : Seal x z B := by
  have hn := hs.hn
  rw [hs.boundary] at hb
  refine ⟨hn,?_,?_,?_,hs.image.low,hs.image.high,?_,?_⟩
  · simp only [Stage48.Watchdog.Live,h 8 (by decide) (by omega),
      h 9 (by decide) (by omega),h 10 (by decide) (by omega)]
    exact hs.live
  · rw [h 126 (by decide) (by omega),hs.len]
  · rw [h 127 (by decide) (by omega),hs.boundary]
  · intro i hi
    rw [h _ (by omega) (by omega),hs.image.items i hi]
  · rw [h _ (by omega) (by omega),hs.image.goal]

theorem run (pre tail : List Instr) (ρ m : Memory x) (r a i j K : Nat) (ls : List Raw)
    (hs : Seal x m B) (hl : 0 < ls.length) (hw : ∀ l ∈ ls, l.length = n)
    (ha : (m 50).toNat = a) (hb : (m 56).toNat = a+2*n*ls.length)
    (hc : (m 127).toNat ≤ a) (hx : (m 60).toNat = i) (hy : (m 61).toNat = j)
    (hi : a+2*n*ls.length ≤ i) (hj : a+2*n*ls.length ≤ j)
    (wi : i+18*n*ls.length < 2^wordLength n x.bits)
    (wj : j+18*n*ls.length < 2^wordLength n x.bits)
    (v : Stream m n K i j (flat ls)) :
    ∃ t ≤ 3+218*n*ls.length, ∃ u, Traced (pre ++ (code pre.length ++ tail)) ρ
      ⟨pre.length,r,m⟩ t ⟨pre.length+45,r,u⟩ ∧ Seal x u B ∧
      (u 50).toNat = a ∧ (u 56).toNat = a+2*n*ls.length ∧ Find.table n u a (rows n ls) := by
  have hn := hs.hn
  have low : 128 ≤ a := by have := hs.boundary; omega
  have h := flat_length ls hw
  have pos : 0 < (flat ls).length := by
    rw [h]; exact Nat.mul_pos (by omega) hl
  have size : 9*(flat ls).length = 18*n*ls.length := by
    rw [h,← Nat.mul_assoc,← Nat.mul_assoc]
  obtain ⟨t,ht,u,tr,out,fr,_⟩ := trace ρ r (Placed.append pre tail) (flat ls)
    (by unfold wordLength; omega) (by omega) pos low hc ha (by rw [h,hb]) hx hy
    (by rw [h]; exact hi) (by rw [h]; exact hj)
    (by rw [size]; exact wi) (by rw [size]; exact wj) v
  refine ⟨t,?_,u,tr,fr.seal hs hc,?_,?_,out.table ls hw⟩
  · rw [h,← Nat.mul_assoc 109,← Nat.mul_assoc 109] at ht
    exact ht
  · rw [fr 50 (by decide) (by omega),ha]
  · rw [fr 56 (by decide) (by omega),hb]

#print axioms len
#print axioms fields_length
#print axioms flat_length
#print axioms Written.next
#print axioms Written.bank
#print axioms Written.table
#print axioms Frame.seal
#print axioms run
end Stage50.Emit
