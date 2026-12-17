import Check50
import Mask50

namespace Stage50.Find
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage48.RAM Stage49.Recovery Stage49.Machine Stage49.Lock
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n w a B : Nat} {x : Instance n}

abbrev Row := List (Nat × Nat)
def table (n : Nat) (m : Mem w) (a : Nat) : List Row → Prop
  | [] => True
  | l :: ls => l.length = n ∧ Mask.Bank m a l ∧ table n m (a+2*n) ls

theorem keep {m u : Mem w} (he : ∀ k, 128 ≤ k → u k = m k)
    (ls : List Row) (ha : 128 ≤ a) (h : table n m a ls) : table n u a ls := by
  induction ls generalizing a with
  | nil => trivial
  | cons l ls ih =>
    rw [table] at h ⊢
    refine ⟨h.1,?_,ih (by omega) h.2.2⟩
    intro i p hi
    rw [he _ (by omega),he _ (by omega)]
    exact h.2.1 i p hi

theorem sealed {m u : Memory x} (f : Check.Frame m u) (hs : Seal x m B) : Seal x u B := by
  have hn := hs.hn
  refine ⟨hn,?_,?_,?_,hs.image.low,hs.image.high,?_,?_⟩
  · simp only [Stage48.Watchdog.Live,f 8 (by decide) (by decide),
      f 9 (by decide) (by decide), f 10 (by decide) (by decide)]
    exact hs.live
  · rw [f 126 (by decide) (by decide),hs.len]
  · rw [f 127 (by decide) (by decide),hs.boundary]
  · intro i hi
    rw [f _ (by omega) (by omega),hs.image.items i hi]
  · rw [f _ (by omega) (by omega),hs.image.goal]

/-- Reg 50 points to the next interleaved real/imaginary row, 56 is the
exclusive endpoint. A wrong candidate continues regardless of its relation
to the other candidates. -/
def code (p : Nat) : List Instr :=
  Mask.code p ++ (Check.block (p+22) ++ [.blt 50 56 p, .reject])
def body (pre : List Instr) := pre ++ code pre.length
theorem length (p : Nat) : (code p).length = 45 := rfl

theorem atCheck (pre : List Instr) : Check.At (body pre) (pre.length+22) := by
  have t := Check.locate (pre ++ Mask.code pre.length) [.blt 50 56 pre.length, .reject]
  simp only [List.length_append,Mask.length,List.append_assoc] at t
  exact t

theorem back (pre : List Instr) : (body pre).getD (pre.length+43) .reject =
    .blt 50 56 pre.length := by
  simp only [body,List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  rfl

def charge (n : Nat) := 18*n+4+(9*n+20)

def Good (x : Instance n) (ls : List Row) :=
  ∃ l ∈ ls, total x (Mask.mask l) n = x.t

/-- No assumption about the results of any rows preceding the isolated row.
In particular, a previous spurious decoded mask may itself be a valid witness. -/
theorem run (pre : List Instr) (ρ m : Memory x) (r a : Nat) (ls : List Row)
    (hs : Seal x m B) (ha : 128 ≤ a)
    (hc : (m 50).toNat = a) (hd : (m 56).toNat = a+2*n*ls.length)
    (ht : table n m a ls) (good : Good x ls) :
    ∃ j ≤ ls.length*charge n, ∃ u,
      Traced (body pre) ρ ⟨pre.length,r,m⟩ j ⟨pre.length+34,r,u⟩ ∧
      total x (u 2).toNat n = x.t := by
  have hn := hs.hn
  induction ls generalizing a m with
  | nil => simp [Good] at good
  | cons l ls ih =>
    rw [table] at ht
    obtain ⟨hl,hbank,ht⟩ := ht
    rw [List.length_cons,Nat.mul_succ] at hd
    rw [List.length_cons,Nat.succ_mul]
    have bound := (m 56).isLt
    let tail := Check.block (pre.length+22) ++ [.blt 50 56 pre.length,.reject]
    obtain ⟨u,t,hu,hu',f⟩ := Mask.run pre tail ρ m r a l
      (by unfold wordLength; omega) (by unfold wordLength; omega)
      (by omega) ha (by omega) hc (by rw [hl,hs.len]) hbank
    change Traced (body pre) ρ ⟨pre.length,r,m⟩ _ _ at t
    rw [hl] at t hu'
    obtain ⟨j,hj,v,fv,hv⟩ := Check.run (atCheck pre) ρ u r (f.seal hs)
    rcases hv with ⟨tr,_,hit⟩ | ⟨tr,miss⟩
    · exact ⟨_,by unfold charge; omega,_,t.join tr,hit⟩
    · rw [hu] at miss
      have rest : Good x ls := by
        obtain ⟨d,hm,hh⟩ := good
        rcases List.mem_cons.mp hm with he | he
        · exact (miss (he ▸ hh)).elim
        · exact ⟨_,he,hh⟩
      have live : 0 < ls.length := by
        obtain ⟨d,hm,_⟩ := rest
        exact List.length_pos_of_mem hm
      have next : (v 50).toNat = a+2*n := by
        rw [fv 50 (by decide) (by decide),hu']
      have endp : (v 56).toNat = a+2*n+2*n*ls.length := by
        rw [fv 56 (by decide) (by decide), f 56 (by decide) (by decide) (by decide) (by decide)]
        omega
      have lt : v 50 < v 56 := by
        have := Nat.mul_pos (show 0 < 2*n by omega) live
        rw [BitVec.lt_def]; omega
      have loop := branch (i:=pre.length) (a:=50) (b:=56) tr (back pre) (by decide) (by decide)
      rw [ite_eq_left lt] at loop
      have heap (k) (hk : 128 ≤ k) : v k = m k := by
        rw [fv k (by omega) (by omega),f.heap k hk]
      obtain ⟨s,hb,z,vz,hz⟩ := ih v _ (sealed fv (f.seal hs)) (by omega) next endp
        (keep heap ls (by omega) ht) rest
      exact ⟨_,by unfold charge at *; omega,_,(t.join loop).join vz,hz⟩

#print axioms keep
#print axioms sealed
#print axioms length
#print axioms atCheck
#print axioms back
#print axioms run
end Stage50.Find
