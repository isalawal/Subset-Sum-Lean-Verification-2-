import ProbeRAM
namespace Stage50.Fix
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {w i j a x y r : Nat} {m u : Mem w} {bs : List Nat}

def low (m : Mem w) (i : Nat) : List Nat → Nat
  | [] => 0
  | b::ds => (m i).toNat + b * low m (i+1) ds

def Valid (m : Mem w) (i : Nat) : List Nat → Prop
  | [] => True
  | b::ds => (m i).toNat < b ∧ Valid m (i+1) ds

def read (m : Mem w) (i : Nat) (bs : List Nat) :=
  low m i bs + (m (i+bs.length)).toNat * bs.prod

/-- A common excess bias is subtracted only in the denotation. The high
    quotient may use every bit of the machine word. -/
def Signed (m : Mem w) (i : Nat) (bs : List Nat) (bias : Nat) (value : Int) :=
  Valid m i bs ∧ (read m i bs : Int) - bias = value

theorem bounded (h : Valid m i bs) : low m i bs < bs.prod := by
  induction bs generalizing i with
  | nil => simp [low]
  | cons b bs ih =>
    have ha := Nat.mul_le_mul_left b (show low m (i+1) bs + 1 ≤ bs.prod from ih h.2)
    rw [Nat.mul_succ] at ha
    have hb := h.1
    rw [low,List.prod_cons]
    omega

theorem transport (h : ∀ k, i ≤ k → k < i + bs.length → u k = m k) :
    low u i bs = low m i bs ∧ (Valid u i bs ↔ Valid m i bs) := by
  induction bs generalizing i with
  | nil => simp [low,Valid]
  | cons b bs ih =>
    simp only [List.length_cons] at h
    obtain ⟨hl,hv⟩ := ih (i:=i+1) (by intro k hk hk'; exact h k (by omega) (by omega))
    simp only [low,Valid,h i (by omega) (by omega),hl,hv,true_and]

def borrow (x y b : Nat) := if x<y then 1 else if y<x then 0 else b

theorem borrow_bit {b : Nat} (hb : b ≤ 1) : borrow x y b ≤ 1 := by
  unfold borrow
  split <;> first | omega | (split <;> omega)

theorem borrow_cons {d b : Nat} (hx : (m i).toNat < d) (hy : (m j).toNat < d) :
    borrow (low m i (d::bs)) (low m j (d::bs)) b =
    borrow (low m (i+1) bs) (low m (j+1) bs) (borrow (m i).toNat (m j).toNat b) := by
  rw [low,low]
  rcases Nat.lt_trichotomy (low m (i+1) bs) (low m (j+1) bs) with h|h|h
  · have hh := Nat.mul_le_mul_left d (show low m (i+1) bs+1 ≤ _ from h)
    rw [Nat.mul_succ] at hh
    rw [borrow,ite_eq_left (by omega),borrow,ite_eq_left h]
  · rw [h]
    simp only [borrow,Nat.add_lt_add_iff_right, Nat.lt_irrefl, ↓reduceIte]
  · have hh := Nat.mul_le_mul_left d (show low m (j+1) bs+1 ≤ _ from h)
    rw [Nat.mul_succ] at hh
    rw [borrow,ite_eq_right (by omega),ite_eq_left (by omega),borrow,ite_eq_right (by omega),ite_eq_left h]

theorem truncate {a b c d U : Nat} (hc : c < U) (hd : d < U) :
    (c+a*U - (d+b*U))/U = a-b-borrow c d 0 := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul,Nat.sub_mul]
    unfold borrow
    split <;> simp [Nat.one_mul] <;> omega
  · rw [Nat.succ_mul,Nat.sub_mul,Nat.sub_mul]
    unfold borrow
    by_cases hh : a ≤ b
    · have := Nat.mul_le_mul_right U hh
      split <;> simp <;> omega
    · have hu := Nat.mul_le_mul_right U (show b+1 ≤ a by omega)
      rw [Nat.succ_mul] at hu
      split <;> simp <;> omega

def sat (a b x y : Nat) := min 15 (max (a-b-x) (b-a-y))

def nibble (X Y : Int) (unit : Nat) := min 15 ((X-Y).natAbs / unit)

theorem sat_signed {K : Nat} {X Y : Int}
    (hx : Signed m i bs K X) (hy : Signed m j bs K Y) :
    sat (m (i+bs.length)).toNat (m (j+bs.length)).toNat
      (borrow (low m i bs) (low m j bs) 0)
      (borrow (low m j bs) (low m i bs) 0) = nibble X Y bs.prod := by
  unfold sat nibble
  rw [← truncate (bounded hx.1) (bounded hy.1),← truncate (bounded hy.1) (bounded hx.1)]
  change min 15 (max ((read m i bs - read m j bs) / bs.prod)
    ((read m j bs - read m i bs) / bs.prod)) = _
  have h₁ := hx.2
  have h₂ := hy.2
  by_cases he : read m i bs < read m j bs
  · rw [Nat.sub_eq_zero_of_le (by omega : read m i bs ≤ read m j bs),Nat.zero_div,Nat.max_eq_right (Nat.zero_le _),
        show (X-Y).natAbs = read m j bs - read m i bs by omega]
  · rw [Nat.sub_eq_zero_of_le (by omega : read m j bs ≤ read m i bs),Nat.zero_div,Nat.max_eq_left (Nat.zero_le _),
        show (X-Y).natAbs = read m i bs - read m j bs by omega]

def radix (n : Nat) := 2^(n+4)
def digits (n : Nat) := [2^(n-1), radix n, radix n, radix n, radix n, radix n, radix n, radix n]

theorem scaled {n : Nat} (hn : 1 ≤ n) : (digits n).prod * 32 = 2^(8*n+32) := by
  simp only [digits,List.prod_cons,List.prod_nil,Nat.mul_one,radix,
    show (32:Nat) = 2^5 by decide,← Nat.pow_add]
  congr 1
  omega

theorem exact_nibble {n : Nat} (hn : 1 ≤ n) (X Y : Int) :
    nibble X Y (digits n).prod = min 15 (32*(X-Y).natAbs / 2^(8*n+32)) := by
  rw [nibble,← scaled hn,Nat.mul_comm (digits n).prod 32,Nat.mul_div_mul_left _ _ (by decide)]

#print axioms bounded
#print axioms borrow_cons
#print axioms truncate
#print axioms sat_signed
#print axioms exact_nibble
end Stage50.Fix
