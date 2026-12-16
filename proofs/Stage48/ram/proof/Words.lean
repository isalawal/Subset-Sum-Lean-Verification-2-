import Submission.ExecutionBridge

/-! Address spaces, tied integer keys and an executable multiply-accumulate. -/
namespace Stage48.RAM
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 1800000

def stride (n b : Nat) := 2^24 * (n+b)^6
def addr (n b bank slot off : Nat) := (bank*2^n + slot) * stride n b + off

private theorem log_cost (j : Nat) (h : 10 ≤ j) : 40 + 6*(j+1) ≤ 2^j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction j with
  | zero => decide
  | succ j ih => rw [← Nat.add_assoc,Nat.pow_succ]; omega

theorem poly_fits (k : Nat) (h : 1024 ≤ k) : 2^40 * k^6 ≤ 2^k := by
  have hn : k ≠ 0 := by omega
  have hj : 10 ≤ k.log2 := by
    by_cases t : k.log2 < 10
    · have hu : k < 1024 := (Nat.log2_lt hn).mp t
      omega
    · omega
  have hm := Nat.le_trans (log_cost k.log2 hj) (Nat.log2_self_le hn)
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_of_lt (Nat.lt_log2_self (n := k))) 6)) ?_
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (k.log2+1)]
  exact Nat.pow_le_pow_right (by decide) hm

theorem arena {n b : Nat} (hn : 1024 ≤ n) :
    2^16 * 2^n * stride n b < 2^wordLength n b := by
  unfold stride
  have he : 2^16 * 2^n * (2^24 * (n+b)^6) = 2^n * (2^40 * (n+b)^6) := by
    rw [show 2^40 = 2^16 * 2^24 by decide]; ac_rfl
  rw [he]
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (poly_fits (n+b) (by omega))) ?_
  rw [← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)

theorem addr_fits {n b bank slot off : Nat} (hn : 1024 ≤ n)
    (hk : bank < 2^16) (hs : slot < 2^n) (ho : off < stride n b) :
    addr n b bank slot off < 2^wordLength n b := by
  have h := Nat.mul_le_mul_right (2^n) (show bank+1 ≤ 2^16 from hk)
  rw [Nat.succ_mul] at h
  have hh := Nat.mul_le_mul_right (stride n b)
    (show bank*2^n+slot+1 ≤ 2^16*2^n by omega)
  rw [Nat.succ_mul] at hh
  have ht := arena (b:=b) hn
  unfold addr
  omega

theorem addr_unique {n b i j x y u v : Nat}
    (hx : x < 2^n) (hy : y < 2^n)
    (hu : u < stride n b) (hv : v < stride n b)
    (he : addr n b i x u = addr n b j y v) : i = j ∧ x = y ∧ u = v := by
  have unpair (c d a e k : Nat) (ha : a < k) (he : e < k)
      (eq : c*k+a=d*k+e) : c=d ∧ a=e := by
    rcases Nat.lt_trichotomy c d with h|rfl|h
    · have hh := Nat.mul_le_mul_right k (show c+1 ≤ d from h)
      rw [Nat.succ_mul] at hh; omega
    · omega
    · have hh := Nat.mul_le_mul_right k (show d+1 ≤ c from h)
      rw [Nat.succ_mul] at hh; omega
  obtain ⟨hk,rfl⟩ := unpair _ _ _ _ _ hu hv he
  obtain ⟨rfl,rfl⟩ := unpair _ _ _ _ _ hx hy hk
  exact ⟨rfl,rfl,rfl⟩

/-- The transformed totals on either side, a target, and generous signed-key
padding fit a word in magnitude. Sign is stored separately. -/
theorem key_room (n b N : Nat) (hn : 2 ≤ n) (hb : 1 ≤ b) (hN : N ≤ 24*n) :
    128*n*(n*N+1)*2^b < 2^wordLength n b := by
  have hn1 : 1 ≤ n := by omega
  have hm := Nat.mul_le_mul_left n hN
  rw [Nat.mul_left_comm n 24] at hm
  have h2 := Nat.mul_le_mul_left n hn1
  rw [Nat.mul_one] at h2
  have hc : n*N+1 ≤ 25*(n*n) := by omega
  have h3 : n^3 ≤ (n+2)^3 := Nat.pow_le_pow_left (by omega) _
  have hl := Nat.lt_log2_self (n := (n+2)^4-1)
  have hf : (n+2)^4 ≤ 2^(Nat.log2 ((n+2)^4-1)+1) := by omega
  have h4 : 4*n^3 ≤ (n+2)^4 := by
    rw [Nat.pow_succ (n+2) 3, Nat.mul_comm _ (n+2)]
    exact Nat.mul_le_mul (by omega) h3
  have hkb : 4*n^3 ≤ 2^(Nat.log2 ((n+2)^4-1)+1) := Nat.le_trans h4 hf
  have hp : 1024 * 2^b ≤ 2^(4*(n+b)) := by
    have hp : 10+b ≤ 4*(n+b) := by omega
    rw [show 1024 = 2^10 by decide,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hp
  have h₁ := Nat.mul_le_mul_right (2^b) (Nat.mul_le_mul_left (128*n) hc)
  have h₂ := Nat.mul_le_mul hp hkb
  rw [← Nat.pow_add] at h₂
  have e : 128*n*(25*(n*n))*2^b = 3200 * (2^b*n^3) := by
    rw [show 3200=128*25 by decide,show n^3=n*n*n by simp [Nat.pow_succ]]; ac_rfl
  have f : 1024 * 2^b * (4*n^3) = 4096 * (2^b*n^3) := by
    rw [show 4096=1024*4 by decide]; ac_rfl
  rw [e] at h₁
  rw [f] at h₂
  have := Nat.mul_pos (Nat.pow_pos (n:=b) (by decide : 0 < 2))
    (Nat.pow_pos (n:=3) (by omega : 0 < n))
  rw [wordLength, Nat.add_assoc (4*(n+b))]
  omega

/-- A limb is below R. Its MAC has the low limb and a single carry. -/
theorem mac_bound {R x y z c : Nat} (hx : x < R) (hy : y < R)
    (hz : z < R) (hc : c < R) : x*y+z+c < R*R := by
  have h1 := Nat.mul_le_mul (show x ≤ R-1 by omega) (show y ≤ R-1 by omega)
  have e := Nat.sub_add_cancel (show 1 ≤ R by omega)
  have h2 : R*R = (R-1)*(R-1)+(R-1)+(R-1)+1 := by
    calc
      R*R = (R-1+1)*(R-1+1) := by rw [e]
      _ = _ := by rw [Nat.succ_mul,Nat.mul_succ]; omega
  omega

theorem radix_room (n b : Nat) : 2^(n+b)*2^(n+b) < 2^wordLength n b := by
  rw [← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by unfold wordLength; omega)

def stepCode : List Instr :=
  [.mul 5 0 1,.add 5 5 2,.add 5 5 3,.rem 2 5 4,.div 3 5 4]

def stepMem {w : Nat} (m : Nat → BitVec w) :=
  let a := m 0*m 1
  let b := a + m 2
  let d := b + m 3
  fun i => if i = 3 then d / m 4 else if i = 2 then d % m 4
    else if i = 5 then d else if i = 5 then b else if i = 5 then a else m i

/-- A straight-line fragment at the head of any continuation. -/
theorem mac_drive {w : Nat} (tail : List Instr) (ρ : Nat → BitVec w) (r : Nat)
    (m : Nat → BitVec w) :
    drive (stepCode ++ tail) ρ 5 ⟨0,r,m⟩ = .running ⟨5,r,stepMem m⟩ := by
  rfl

theorem mac_exec {w : Nat} (tail : List Instr) (ρ : Nat → BitVec w) (r t : Nat)
    (m : Nat → BitVec w) :
    exec (stepCode ++ tail) ρ (5+t) 0 r m =
      exec (stepCode ++ tail) ρ t 5 r (stepMem m) := by
  exact (exec_split _ ρ 5 t ⟨0,r,m⟩).trans (by rw [mac_drive])

/-- Inputs are multiplier, multiplicand, accumulator limb, incoming carry and radix.
Outputs are accumulator limb and carry in cells 2 and 3. -/
theorem mac_ok (n b : Nat) (m : Nat → BitVec (wordLength n b))
    (hr : (m 4).toNat = 2^(n+b))
    (hd : ∀ i < 4, (m i).toNat < 2^(n+b)) :
    let R := 2^(n+b)
    let u := (m 0).toNat*(m 1).toNat+(m 2).toNat+(m 3).toNat
    (stepMem m 2).toNat = u % R ∧ (stepMem m 2).toNat < R ∧
    (stepMem m 3).toNat = u / R ∧ (stepMem m 3).toNat < R ∧
    (stepMem m 2).toNat + R*(stepMem m 3).toNat = u ∧
    ∀ i, i ≠ 2 → i ≠ 3 → i ≠ 5 → stepMem m i = m i := by
  intro R u
  have bound : u < R*R := mac_bound (hd 0 (by decide)) (hd 1 (by decide))
    (hd 2 (by decide)) (hd 3 (by decide))
  have safe : u < 2^wordLength n b := Nat.lt_trans bound (radix_room n b)
  have hp : 0 < R := Nat.pow_pos (by decide)
  have d : (m 0*m 1 + m 2 + m 3).toNat = u := by
    unfold u at *
    rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_mul,
      Nat.mod_eq_of_lt (by omega : (m 0).toNat*(m 1).toNat < 2^wordLength n b),
      Nat.mod_eq_of_lt (by omega : (m 0).toNat*(m 1).toNat+(m 2).toNat < 2^wordLength n b),
      Nat.mod_eq_of_lt safe]
  have lo : (stepMem m 2).toNat = u % R := by
    change ((m 0*m 1 + m 2 + m 3) % m 4).toNat = _
    rw [BitVec.toNat_umod,d,hr]
  have hi : (stepMem m 3).toNat = u / R := by
    change ((m 0*m 1 + m 2 + m 3) / m 4).toNat = _
    rw [BitVec.toNat_udiv,d,hr]
  rw [lo,hi]
  refine ⟨rfl,Nat.mod_lt _ hp,rfl,(Nat.div_lt_iff_lt_mul hp).mpr bound,Nat.mod_add_div u R,?_⟩
  intro i h₂ h₃ h₅
  simp [stepMem,h₂,h₃,h₅]

/-- Low-to-high schoolbook multiplication row, with explicit carry out. -/
def decode (R : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x+R*decode R xs

def row (R x : Nat) : List (Nat × Nat) → Nat → List Nat
  | [], c => [c]
  | (y,z)::xs, c =>
    let d := x*y+z+c
    d%R :: row R x xs (d/R)

theorem row_ok {R x c : Nat} (xs : List (Nat × Nat)) (hx : x < R) (hc : c < R)
    (hs : ∀ v ∈ xs, v.1 < R ∧ v.2 < R) :
    (row R x xs c).length = xs.length+1 ∧
    (∀ u ∈ row R x xs c, u < R) ∧
    decode R (row R x xs c) =
      x*decode R (xs.map Prod.fst) + decode R (xs.map Prod.snd) + c := by
  induction xs generalizing c with
  | nil => simp [row,decode,hc]
  | cons p xs ih =>
    obtain ⟨y,z⟩ := p
    have h := hs (y,z) (by simp)
    have hR : 0 < R := by omega
    have hdc : (x*y+z+c)/R < R :=
      (Nat.div_lt_iff_lt_mul hR).mpr (mac_bound hx h.1 h.2 hc)
    obtain ⟨hl,he,hx'⟩ := ih hdc (fun v hv => hs v (List.mem_cons_of_mem _ hv))
    simp only [row,List.length_cons,hl,List.mem_cons,List.map_cons,decode,hx']
    refine ⟨True.intro,?_,?_⟩
    · rintro u (rfl|h)
      · exact Nat.mod_lt _ hR
      · exact he _ h
    · rw [Nat.mul_add,Nat.mul_add x,Nat.mul_add R, Nat.mul_left_comm R x]
      have t := Nat.mod_add_div (x*y+z+c) R
      omega

#print axioms addr_fits
#print axioms addr_unique
#print axioms key_room
#print axioms radix_room
#print axioms mac_exec
#print axioms mac_ok
#print axioms row_ok
end Stage48.RAM
