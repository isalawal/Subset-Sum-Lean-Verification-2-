import Allocator51

/-! Physical preparation of positive core weights. The input is a contiguous
    array of already isolated and partitioned nonnegative encoded weights.
    The primary prime and signed radix bound are supplied by the caller.
    No prepacked weight words or dictionary descriptors are assumed.
    The isolation, permutation, choice of radix bound, and sampler law are
    separate obligations; this file does not assert their correctness. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage48.Watchdog (patch patchState)
open Stage51.Enum
open Stage50.Dictionary (store)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m : Mem w}

/-- The affine signed packing uses one bias per subset, not per element. -/
def packedIncrement (R q c : Nat) := c + (c % q)*R
def packedWord (R q c : BitVec w) := c + (c % q)*R

theorem packedWord_exact {R q c : BitVec w}
    (room : packedIncrement R.toNat q.toNat c.toNat < 2^w) :
    (packedWord R q c).toNat = packedIncrement R.toNat q.toNat c.toNat := by
  unfold packedIncrement at room ⊢
  rw [packedWord,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_umod,
    Nat.mod_eq_of_lt (show c.toNat % q.toNat * R.toNat < 2^w by omega),
    Nat.mod_eq_of_lt room]

theorem prep_rem {s : Config w} {j pc r i a b : Nat} {ρ : Mem w}
    (h : Traced P ρ s j ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .rem i a b) (ok : Stage49.Lock.bad i = false)
    (ha : a ≠ 8) (hb : b ≠ 8) :
    Traced P ρ s (j+1) ⟨pc+1,r,wr m i (m a % m b)⟩ := by
  have hi : i ≠ 8 := by intro he; subst i; contradiction
  apply h.join
  apply Stage49.Recovery.traced
  · rw [tick,e]; rfl
  · rw [e]; simp [Stage49.Lock.allowed,Stage49.Lock.blocked,Stage49.Lock.addrOK,ok]
  · intro B; rw [e]; rfl
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B b = m b := by simp [patch,hb]
    rw [tick,e]; simp only [patchState,hu,hv,← Stage49.Recovery.move _ _ _ _ hi]; rfl

def packLoop (p : Nat) : List Instr :=
  [.load 65 60,.rem 66 65 62,.mul 66 66 63,.add 65 65 66,
   .store 61 65,.add 60 60 82,.add 61 61 82,.blt 60 64 p]

def PackAt (P : List Instr) (p : Nat) : Prop :=
  ∀ i, i < 8 → P.getD (p+i) .reject = (packLoop p).getD i .reject

theorem placed_pack (pre tail : List Instr) :
    PackAt (pre ++ (packLoop pre.length ++ tail)) pre.length := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (show i < (packLoop pre.length).length from hi)]

def PackFrame (m u : Mem w) (O K : Nat) : Prop :=
  ∀ i, i ≠ 60 → i ≠ 61 → i ≠ 65 → i ≠ 66 →
    (i < O ∨ O+K ≤ i) → u i = m i

structure PackInv (m : Mem w) (I O K j : Nat) (R q : BitVec w)
    (f : Nat → BitVec w) : Prop where
  lo : 128 ≤ I
  disj : I+K ≤ O
  fence : (m 127).toNat ≤ O
  room : O+K < 2^w
  src : (m 60).toNat = I+j
  dst : (m 61).toNat = O+j
  modulus : m 62 = q
  radix : m 63 = R
  finish : (m 64).toNat = I+K
  one : (m 82).toNat = 1
  input : ∀ i, i < K → m (I+i) = f i
  done : ∀ i, i < j → i < K → m (O+i) = packedWord R q (f i)

theorem pack_iter {I O K j : Nat} {R q : BitVec w} {f : Nat → BitVec w}
    (h : PackInv m I O K j R q f) (hj : j < K)
    (e : PackAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ 8 ⟨if j+1 < K then p else p+8,r,u⟩ ∧
      PackInv u I O K (j+1) R q f ∧ PackFrame m u O K := by
  have hlo := h.lo
  have hd := h.disj
  have hr := h.room
  have hg := h.fence
  have hi60 : (m 60).toNat ≠ 8 := by rw [h.src]; omega
  have t0 := beginTrace P ρ p r m
  have t1 := load (i:=65) (a:=60) t0 (e 0 (by decide)) rfl (by decide) hi60
  have t2 := prep_rem (i:=66) (a:=65) (b:=62) t1 (e 1 (by decide)) rfl (by decide) (by decide)
  have t3 := mul (i:=66) (a:=66) (b:=63) t2 (e 2 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=65) (a:=65) (b:=66) t3 (e 3 (by decide)) rfl (by decide) (by decide)
  let v1 : Mem w := wr m 65 (m (m 60).toNat)
  let v2 : Mem w := wr v1 66 (v1 65 % v1 62)
  let v3 : Mem w := wr v2 66 (v2 66 * v2 63)
  let v4 : Mem w := wr v3 65 (v3 65 + v3 66)
  have f4 (i : Nat) (a : i ≠ 65) (b : i ≠ 66) : v4 i = m i := by
    simp [v4,v3,v2,v1,wr,a,b]
  have ans : v4 65 = packedWord R q (f j) := by
    simp [v4,v3,v2,v1,wr,h.src,h.input j hj,h.modulus,h.radix,packedWord]
  have dest : (v4 61).toNat = O+j := by rw [f4 61 (by decide) (by decide)]; exact h.dst
  have fence4 : (v4 127).toNat = (m 127).toNat := by rw [f4 127 (by decide) (by decide)]
  have t4' : Traced P ρ ⟨p,r,m⟩ 4 ⟨p+4,r,v4⟩ := t4
  have t5 := store (a:=61) (b:=65) t4' (e 4 (by decide)) (by decide) (by decide)
    (by rw [dest,fence4]; omega) (by rw [dest]; omega)
  let v5 : Mem w := wr v4 (O+j) (v4 65)
  have t5' : Traced P ρ ⟨p,r,m⟩ 5 ⟨p+5,r,v5⟩ := by
    rw [dest] at t5
    exact t5
  let v6 : Mem w := wr v5 60 (v5 60 + v5 82)
  let u : Mem w := wr v6 61 (v6 61 + v6 82)
  have t6 : Traced P ρ ⟨p,r,m⟩ 6 ⟨p+6,r,v6⟩ :=
    add (i:=60) (a:=60) (b:=82) t5' (e 5 (by decide)) rfl (by decide) (by decide)
  have t7 : Traced P ρ ⟨p,r,m⟩ 7 ⟨p+7,r,u⟩ :=
    add (i:=61) (a:=61) (b:=82) t6 (e 6 (by decide)) rfl (by decide) (by decide)
  have t8 := branch (a:=60) (b:=64) (i:=p) t7 (e 7 (by decide)) (by decide) (by decide)
  have frame (i : Nat) (a : i ≠ 60) (b : i ≠ 61) (c : i ≠ 65) (d : i ≠ 66)
      (e' : i ≠ O+j) : u i = m i := by
    simp [u,v6,v5,wr,a,b,e',f4 i c d]
  have n60 : (60:Nat) ≠ O+j := by omega
  have n61 : (61:Nat) ≠ O+j := by omega
  have n82 : (82:Nat) ≠ O+j := by omega
  have src' : (u 60).toNat = I+j+1 := by
    have hc : u 60 = m 60 + m 82 := by
      simp [u,v6,v5,wr,n60,n82,f4 60 (by decide) (by decide),f4 82 (by decide) (by decide)]
    rw [hc,BitVec.toNat_add,h.src,h.one,Nat.mod_eq_of_lt (by omega)]
  have dst' : (u 61).toNat = O+j+1 := by
    have hc : u 61 = m 61 + m 82 := by
      simp [u,v6,v5,wr,n61,n82,f4 61 (by decide) (by decide),f4 82 (by decide) (by decide)]
    rw [hc,BitVec.toNat_add,h.dst,h.one,Nat.mod_eq_of_lt (by omega)]
  have fin : u 64 = m 64 := frame 64 (by decide) (by decide) (by decide) (by decide) (by omega)
  have cond : u 60 < u 64 ↔ j+1 < K := by
    rw [BitVec.lt_def,src',fin,h.finish]; omega
  have destWord : u (O+j) = packedWord R q (f j) := by
    simp [u,v6,v5,wr,show O+j ≠ 60 by omega,show O+j ≠ 61 by omega,ans]
  refine ⟨u,?_,?_,?_⟩
  · have eq : (if u 60 < u 64 then p else p+7+1) = (if j+1 < K then p else p+8) := by
      by_cases hc : j+1 < K
      · rw [ite_eq_left (cond.mpr hc),ite_eq_left hc]
      · rw [ite_eq_right (mt cond.mp hc),ite_eq_right hc]
    rw [eq] at t8
    exact t8
  · refine ⟨h.lo,h.disj,?_,h.room,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [frame 127 (by decide) (by decide) (by decide) (by decide) (by omega)]; exact h.fence
    · simpa [Nat.add_assoc] using src'
    · simpa [Nat.add_assoc] using dst'
    · rw [frame 62 (by decide) (by decide) (by decide) (by decide) (by omega)]; exact h.modulus
    · rw [frame 63 (by decide) (by decide) (by decide) (by decide) (by omega)]; exact h.radix
    · rw [fin]; exact h.finish
    · rw [frame 82 (by decide) (by decide) (by decide) (by decide) n82]; exact h.one
    · intro i hi
      rw [frame (I+i) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact h.input i hi
    · intro i hi hk
      by_cases he : i = j
      · subst i; exact destWord
      · rw [frame (O+i) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact h.done i (by omega) hk
  · intro i a b c d he
    exact frame i a b c d (by omega)

theorem pack_all {I O K j : Nat} {R q : BitVec w} {f : Nat → BitVec w}
    (h : PackInv m I O K j R q f) (hj : j < K)
    (e : PackAt P p) (ρ : Mem w) (r : Nat) :
    ∃ u, Traced P ρ ⟨p,r,m⟩ (8*(K-j)) ⟨p+8,r,u⟩ ∧
      PackInv u I O K K R q f ∧ PackFrame m u O K := by
  suffices main : ∀ d j (m : Mem w), K-j = d → PackInv m I O K j R q f → j < K →
      ∃ u, Traced P ρ ⟨p,r,m⟩ (8*d) ⟨p+8,r,u⟩ ∧
        PackInv u I O K K R q f ∧ PackFrame m u O K from main (K-j) j m rfl h hj
  intro d
  induction d with
  | zero => intro j m hd _ hj; omega
  | succ d ih =>
    intro j m hd h hj
    obtain ⟨u,t,inv,fr⟩ := pack_iter h hj e ρ r
    by_cases hn : j+1 < K
    · rw [ite_eq_left hn] at t
      obtain ⟨z,tz,invz,frz⟩ := ih (j+1) u (by omega) inv hn
      refine ⟨z,?_,invz,fun i a b c d' h' => (frz i a b c d' h').trans (fr i a b c d' h')⟩
      have ht := t.join tz
      rwa [show 8+8*d = 8*(d+1) by omega] at ht
    · rw [ite_eq_right hn] at t
      have he : j+1 = K := by omega
      have hd0 : d = 0 := by omega
      subst hd0
      rw [he] at inv
      exact ⟨u,by simpa using t,inv,fr⟩

#print axioms packedWord_exact
#print axioms prep_rem
#print axioms placed_pack
#print axioms pack_iter
#print axioms pack_all
end Stage51.Composition
