import ResidualEmit51
import Carry50

/-! Protected digit steps of the existing ResidualEmit51 writer.
    No change to the instruction lists. Split arithmetic and memory access
    for manageable elaboration. The whole stream and upstream numerical
    construction are separate obligations. -/
namespace Stage51.Composition
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Recovery Stage49.Lock
open Stage50.Fix (Placed)
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
variable {w p : Nat} {P : List Instr} {m ρ : Mem w}

def residualGather (m : Mem w) : Mem w :=
  wr (wr m 42 (m (m 30).toNat)) 43 (m (m 31).toNat)

def residualSum (m : Mem w) (base : Nat) : BitVec w :=
  m base - m 82 - m 43 + m 42 + m 39

def residualCompute (m : Mem w) : Mem w :=
  let z := residualSum m 38
  wr (wr (wr m 44 z) 45 (z % m 38)) 39 (z / m 38)

def residualTopCompute (m : Mem w) : Mem w :=
  let z := residualSum m 36 + m 37
  wr (wr m 44 z) 45 (z % m 36)

def residualBump (m : Mem w) : Mem w :=
  wr (wr (wr m 30 (m 30+m 82)) 31 (m 31+m 82)) 32 (m 32+m 82)

def residualEffect (m : Mem w) : Mem w :=
  let z := residualCompute (residualGather m)
  residualBump (wr z (m 32).toNat (z 45))

def residualTopEffect (m : Mem w) : Mem w :=
  let z := residualTopCompute (residualGather m)
  residualBump (wr z (m 32).toNat (z 45))

theorem residual_gather_trace (e : ∀ i, i<2 →
    P.getD (p+i) .reject = residualDigit.getD i .reject)
    (r : Nat) (ha : 128≤(m 30).toNat) (hb : 128≤(m 31).toNat) :
    Traced P ρ ⟨p,r,m⟩ 2 ⟨p+2,r,residualGather m⟩ := by
  have t1 := load (i:=42) (a:=30) (beginTrace P ρ p r m)
    (e 0 (by decide)) rfl (by decide) (by omega)
  let v := wr m 42 (m (m 30).toNat)
  have t1' : Traced P ρ ⟨p,r,m⟩ 1 ⟨p+1,r,v⟩ := t1
  have t2 := load (i:=43) (a:=31) t1' (e 1 (by decide)) rfl (by decide)
    (show (m 31).toNat≠8 by omega)
  change Traced P ρ ⟨p,r,m⟩ 2 ⟨p+2,r,wr v 43 (v (m 31).toNat)⟩ at t2
  rw [show v (m 31).toNat=m (m 31).toNat by simp [v,wr,show (m 31).toNat≠42 by omega]] at t2
  exact t2

/-- Intermediate writes to the same scratch cell are overwritten.
    This is equality of the complete memory functions, not merely
    equality at the final arithmetic register. -/
private theorem residual_wr_shadow (m : Mem w) (i : Nat) (a b : BitVec w) :
    wr (wr m i a) i b = wr m i b := by
  funext j
  by_cases h : j=i <;> simp [wr,h]

theorem residual_compute_trace (e : Placed P p residualDigit) (r : Nat) :
    Traced P ρ ⟨p+2,r,m⟩ 6 ⟨p+8,r,residualCompute m⟩ := by
  have t1 := sub (i:=44) (a:=38) (b:=82) (beginTrace P ρ (p+2) r m)
    (e 2 (by decide)) rfl (by decide) (by decide)
  have t2 := sub (i:=44) (a:=44) (b:=43) t1 (e 3 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=44) (a:=44) (b:=42) t2 (e 4 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=44) (a:=44) (b:=39) t3 (e 5 (by decide)) rfl (by decide) (by decide)
  have t5 := prep_rem (i:=45) (a:=44) (b:=38) t4 (e 6 (by decide)) rfl (by decide) (by decide)
  have t6 := prep_div (i:=39) (a:=44) (b:=38) t5 (e 7 (by decide)) rfl (by decide) (by decide)
  simpa [residualCompute,residualSum,residual_wr_shadow,wr,Nat.add_assoc] using t6

theorem residual_top_compute_trace (e : Placed P p residualTop) (r : Nat) :
    Traced P ρ ⟨p+2,r,m⟩ 6 ⟨p+8,r,residualTopCompute m⟩ := by
  have t1 := sub (i:=44) (a:=36) (b:=82) (beginTrace P ρ (p+2) r m)
    (e 2 (by decide)) rfl (by decide) (by decide)
  have t2 := sub (i:=44) (a:=44) (b:=43) t1 (e 3 (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=44) (a:=44) (b:=42) t2 (e 4 (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=44) (a:=44) (b:=39) t3 (e 5 (by decide)) rfl (by decide) (by decide)
  have t5 := add (i:=44) (a:=44) (b:=37) t4 (e 6 (by decide)) rfl (by decide) (by decide)
  have t6 := prep_rem (i:=45) (a:=44) (b:=36) t5 (e 7 (by decide)) rfl (by decide) (by decide)
  simpa [residualTopCompute,residualSum,residual_wr_shadow,wr,Nat.add_assoc] using t6

theorem residual_store_bump (e : ∀ i, 8≤i → i<12 →
    P.getD (p+i) .reject = residualDigit.getD i .reject)
    (r : Nat) (ha : 128≤(m 32).toNat) (hf : (m 127).toNat≤(m 32).toNat) :
    Traced P ρ ⟨p+8,r,m⟩ 4 ⟨p+12,r,residualBump (wr m (m 32).toNat (m 45))⟩ := by
  have t1 := Stage50.Sum.store (a:=32) (b:=45) (beginTrace P ρ (p+8) r m)
    (e 8 (by decide) (by decide)) (by decide) (by decide) hf ha
  have t2 := add (i:=30) (a:=30) (b:=82) t1 (e 9 (by decide) (by decide)) rfl (by decide) (by decide)
  have t3 := add (i:=31) (a:=31) (b:=82) t2 (e 10 (by decide) (by decide)) rfl (by decide) (by decide)
  have t4 := add (i:=32) (a:=32) (b:=82) t3 (e 11 (by decide) (by decide)) rfl (by decide) (by decide)
  exact t4

theorem residual_digit_trace (e : Placed P p residualDigit) (r : Nat)
    (ha : 128≤(m 30).toNat) (hb : 128≤(m 31).toNat)
    (hc : 128≤(m 32).toNat) (hf : (m 127).toNat≤(m 32).toNat) :
    Traced P ρ ⟨p,r,m⟩ 12 ⟨p+12,r,residualEffect m⟩ := by
  have a := residual_gather_trace (ρ:=ρ) (fun i hi => e i (by change i<12; omega)) r ha hb
  let z := residualCompute (residualGather m)
  have b := residual_compute_trace (m:=residualGather m) (ρ:=ρ) e r
  have ptr : z 32=m 32 := by simp [z,residualCompute,residualGather,wr]
  have fence : z 127=m 127 := by simp [z,residualCompute,residualGather,wr]
  have c := residual_store_bump (m:=z) (ρ:=ρ)
    (fun i hi hj => e i (by change i<12; omega)) r
    (by rw [ptr]; exact hc) (by rw [ptr,fence]; exact hf)
  rw [ptr] at c
  exact (a.join b).join c

theorem residual_top_trace (e : Placed P p residualTop) (r : Nat)
    (ha : 128≤(m 30).toNat) (hb : 128≤(m 31).toNat)
    (hc : 128≤(m 32).toNat) (hf : (m 127).toNat≤(m 32).toNat) :
    Traced P ρ ⟨p,r,m⟩ 12 ⟨p+12,r,residualTopEffect m⟩ := by
  have ep : ∀ i, i<2 → P.getD (p+i) .reject = residualDigit.getD i .reject := by
    intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact e 0 (by decide)
    · exact e 1 (by decide)
  have a := residual_gather_trace (ρ:=ρ) ep r ha hb
  let z := residualTopCompute (residualGather m)
  have b := residual_top_compute_trace (m:=residualGather m) (ρ:=ρ) e r
  have ptr : z 32=m 32 := by simp [z,residualTopCompute,residualGather,wr]
  have fence : z 127=m 127 := by simp [z,residualTopCompute,residualGather,wr]
  have es : ∀ i, 8≤i → i<12 → P.getD (p+i) .reject = residualDigit.getD i .reject := by
    intro i hi hj
    rcases (show i=8 ∨ i=9 ∨ i=10 ∨ i=11 by omega) with rfl|rfl|rfl|rfl
    · exact e 8 (by decide)
    · exact e 9 (by decide)
    · exact e 10 (by decide)
    · exact e 11 (by decide)
  have c := residual_store_bump (m:=z) (ρ:=ρ) es r
    (by rw [ptr]; exact hc) (by rw [ptr,fence]; exact hf)
  rw [ptr] at c
  exact (a.join b).join c

/-- Integer carry identity for the complemented subtraction at each
    lower limb. Carry 1 is the initial +1 of radix complement. -/
theorem residual_carry_identity (b x y c : Nat) (hb : 0<b)
    (hx : x<b) (hy : y<b) (hc : c≤1) :
    let z := b-1-y+x+c
    z%b<b ∧ z/b≤1 ∧ z%b+b*(z/b)=z := by
  dsimp only
  have hz : b-1-y+x+c < 2*b := by omega
  refine ⟨Nat.mod_lt _ hb,?_,Nat.mod_add_div _ _⟩
  have h := Nat.div_lt_of_lt_mul (show b-1-y+x+c < b*2 by omega)
  omega

#print axioms residual_gather_trace
#print axioms residual_compute_trace
#print axioms residual_top_compute_trace
#print axioms residual_store_bump
#print axioms residual_digit_trace
#print axioms residual_top_trace
#print axioms residual_carry_identity
end Stage51.Composition
