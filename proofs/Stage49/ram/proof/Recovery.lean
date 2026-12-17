import Transfer
import Support

/-! A finite suffix-query driver, starting directly in the locked source
    image. Query blocks execute in the same program and share its physical
    memory and cursor. The condition on the queries is a successful trace
    condition, with no promises about other replies or halting behaviour. -/
namespace Stage49.Recovery
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Lock
open Stage48
open Stage48.Watchdog (patch patchState patchOutcome)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

abbrev Mem (w : Nat) := Nat → BitVec w
variable {w n r pc j k i : Nat} {s : Config w} {P : List Instr} {ρ m : Mem w}

def init : List Instr :=
  [.one 26, .sub 25 26 26, .sub 20 127 126, .sub 20 20 26,
   .sub 21 127 26, .load 22 21, .sub 23 26 26, .one 24]

def more : List Instr :=
  [.load 28 20, .sub 29 26 27, .mul 28 28 29, .sub 22 22 28,
   .mul 29 29 24, .add 23 23 29, .add 24 24 24, .add 20 20 26,
   .blt 20 21 8, .add 2 23 25, .accept]

def code (Q : List Instr) := (init ++ Q) ++ more
def ret (Q : List Instr) := (init ++ Q).length
def loc (Q : List Instr) (length : Nat) := if length = 0 then ret Q + 9 else 8

theorem fetched (Q : List Instr) (i : Nat) :
    (code Q).getD (ret Q+i) .reject = more.getD i .reject := by
  simp only [code,ret,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem traced {s' : Config w} (e : tick P ρ ⟨pc,r,m⟩ = .running s')
    (ok : allowed m (P.getD pc .reject) = true)
    (ok' : ∀ B, allowed (patch m B) (P.getD pc .reject) = allowed m (P.getD pc .reject))
    (ep : ∀ B, tick P ρ ⟨pc,r,patch m B⟩ = .running (patchState s' B)) :
    Traced P ρ ⟨pc,r,m⟩ 1 s' := by
  refine ⟨by simp only [Steps,drive,e],?_⟩
  intro a ha y hy B
  have he : a=0 := by omega
  subst a
  have he : (⟨pc,r,m⟩ : Config w) = y := Outcome.running.inj hy
  subst y
  refine ⟨(ok' B).trans ok,?_⟩
  rw [e]
  exact ep B

def wr (m : Mem w) (i : Nat) (v : BitVec w) : Mem w := fun a => if a=i then v else m a

theorem move (m : Mem w) (i B : Nat) (v : BitVec w) (hi : i ≠ 8) :
    wr (patch m B) i v = patch (wr m i v) B := by
  funext a
  unfold wr patch
  by_cases he : a=i
  · subst a; simp [hi]
  · simp [he]

theorem one (h : Traced P ρ s j ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .one i) (ok : bad i = false) :
    Traced P ρ s (j+1) ⟨pc+1,r,wr m i 1⟩ := by
  have hi : i ≠ 8 := by intro he; subst i; contradiction
  apply h.join
  apply traced
  · rw [tick,e]; rfl
  · rw [e]; simp [allowed,blocked,addrOK,ok]
  · intro B; rw [e]; rfl
  · intro B; rw [tick,e]; simp only [patchState,← move _ _ _ _ hi]; rfl
variable {a b : Nat}

theorem sub (h : Traced P ρ s j ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .sub i a b) (ok : bad i = false)
    (ha : a ≠ 8) (hb : b ≠ 8) :
    Traced P ρ s (j+1) ⟨pc+1,r,wr m i (m a - m b)⟩ := by
  have hi : i ≠ 8 := by intro he; subst i; contradiction
  apply h.join
  apply traced
  · rw [tick,e]; rfl
  · rw [e]; simp [allowed,blocked,addrOK,ok]
  · intro B; rw [e]; rfl
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B b = m b := by simp [patch,hb]
    rw [tick,e]; simp only [patchState,hu,hv,← move _ _ _ _ hi]; rfl

theorem mul (h : Traced P ρ s j ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .mul i a b) (ok : bad i = false)
    (ha : a ≠ 8) (hb : b ≠ 8) :
    Traced P ρ s (j+1) ⟨pc+1,r,wr m i (m a * m b)⟩ := by
  have hi : i ≠ 8 := by intro he; subst i; contradiction
  apply h.join
  apply traced
  · rw [tick,e]; rfl
  · rw [e]; simp [allowed,blocked,addrOK,ok]
  · intro B; rw [e]; rfl
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B b = m b := by simp [patch,hb]
    rw [tick,e]; simp only [patchState,hu,hv,← move _ _ _ _ hi]; rfl

theorem add (h : Traced P ρ s j ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .add i a b) (ok : bad i = false)
    (ha : a ≠ 8) (hb : b ≠ 8) :
    Traced P ρ s (j+1) ⟨pc+1,r,wr m i (m a + m b)⟩ := by
  have hi : i ≠ 8 := by intro he; subst i; contradiction
  apply h.join
  apply traced
  · rw [tick,e]; rfl
  · rw [e]; simp [allowed,blocked,addrOK,ok]
  · intro B; rw [e]; rfl
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B b = m b := by simp [patch,hb]
    rw [tick,e]; simp only [patchState,hu,hv,← move _ _ _ _ hi]; rfl

theorem load (h : Traced P ρ s j ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .load i a) (ok : bad i = false)
    (ha : a ≠ 8) (hb : (m a).toNat ≠ 8) :
    Traced P ρ s (j+1) ⟨pc+1,r,wr m i (m (m a).toNat)⟩ := by
  have hi : i ≠ 8 := by intro he; subst i; contradiction
  apply h.join
  apply traced
  · rw [tick,e]; rfl
  · rw [e]; simp [allowed,blocked,addrOK,ok]
  · intro B; rw [e]; rfl
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B (m a).toNat = m (m a).toNat := by simp [patch,hb]
    rw [tick,e]; simp only [patchState,hu,hv,← move _ _ _ _ hi]; rfl

theorem branch (h : Traced P ρ s j ⟨pc,r,m⟩)
    (e : P.getD pc .reject = .blt a b i) (ha : a ≠ 8) (hb : b ≠ 8) :
    Traced P ρ s (j+1) ⟨if m a < m b then i else pc+1,r,m⟩ := by
  apply h.join
  apply traced
  · rw [tick,e]
  · rw [e]; rfl
  · intro B; rw [e]; rfl
  · intro B
    have hu : patch m B a = m a := by simp [patch,ha]
    have hv : patch m B b = m b := by simp [patch,hb]
    simp only [tick,e,hu,hv,patchState]

def Loaded (m : Mem w) (a : Nat) (l : List Nat) :=
  ∀ i v, l[i]? = some v → (m (a+i)).toNat = v

/-- A suffix query. The source code is called on every nonempty remaining
    list, including the final call whose queried suffix is empty. -/
def Oracle (Q : List Instr) (w T D n : Nat) : Prop :=
  ∀ (ρ m : Mem w) (r a t : Nat) (l : List Nat), 128 ≤ a → t ≤ T →
    (m 20).toNat = a → (m 21).toNat = a+1+l.length → (m 22).toNat = t →
    (m 25).toNat = 0 → (m 26).toNat = 1 → Loaded m (a+1) l → l.length ≤ n →
    ∃ j ≤ D, ∃ r' m', Traced (code Q) ρ ⟨8,r,m⟩ j ⟨ret Q,r',m'⟩ ∧
      (m' 27).toNat = (if t ∈ supp l then 1 else 0) ∧
      ∀ i, (20 ≤ i ∧ i ≤ 26) ∨ 128 ≤ i → m' i = m i

theorem beginTrace (P : List Instr) (ρ : Mem w) (pc r : Nat) (m : Mem w) :
    Traced P ρ ⟨pc,r,m⟩ 0 ⟨pc,r,m⟩ := ⟨rfl,by intros; omega⟩

theorem ret_eq (Q : List Instr) : ret Q = 8+Q.length := by
  rw [ret,List.length_append]
  rfl

#print axioms traced
#print axioms one
#print axioms sub
#print axioms add
#print axioms mul
#print axioms load
#print axioms branch
end Stage49.Recovery
