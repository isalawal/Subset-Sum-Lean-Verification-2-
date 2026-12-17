import Open50
import Endgame50
namespace Stage50.Opening
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Recovery Stage49.Machine Stage49.Lock Stage49.Bounds
open Stage49.RAM (Ready middle)
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
variable {w n : Nat} {x : Instance n}

theorem lift (tail : List Instr) (ρ m : Mem w) (t pc r : Nat) (z : Config w)
    (hn : 2 ≤ n) (ho : (1:BitVec w).toNat = 1)
    (hd : drive first ρ t ⟨pc,r,m⟩ = .running z) (hf : focus n t m pc) :
    Traced (first ++ tail) ρ ⟨pc,r,m⟩ t z := by
  induction t generalizing pc m r with
  | zero =>
    cases Outcome.running.inj hd
    exact beginTrace _ _ _ _ _
  | succ t ih =>
    rw [drive] at hd
    have hp : pc < first.length := by
      apply Classical.byContradiction
      intro bad
      have e : first.getD pc .reject = .reject := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
        rfl
      simp only [tick,e] at hd
      contradiction
    have eq : (first ++ tail).getD pc .reject = first.getD pc .reject := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hp]
    obtain ⟨⟨l,s,u⟩,a,b⟩ := checked (n:=n) (pc:=pc) hp _ ρ m r t eq hn ho hf
    have e := a.1
    simp only [Steps,drive] at e
    have ee : tick first ρ ⟨pc,r,m⟩ = .running ⟨l,s,u⟩ := by
      have hs : tick first ρ ⟨pc,r,m⟩ = tick (first++tail) ρ ⟨pc,r,m⟩ := by
        simp only [tick,eq]
      rw [hs]
      cases h : tick (first ++ tail) ρ ⟨pc,r,m⟩ <;> rw [h] at e
      · exact e
      · contradiction
    rw [ee] at hd
    rw [Nat.add_comm t 1]
    exact a.join (ih u l s hd b)

theorem start (tail : List Instr) (ρ m : Memory x) (hg : guarded n x.bits)
    (hs : Seal x m (ticks n)) (hc : Copied x m) :
    ∃ t N out, t ≤ 57*n+34 ∧ Ready x ρ m 0 N out ∧ Seal x out (ticks n) ∧
      Traced (first++tail) ρ ⟨0,0,m⟩ t ⟨57,n+2*middle n,out⟩ := by
  have hn := hs.hn
  have cp := copy_values x hn hc
  have dest : (m 2).toNat = 129*n+1 := by rw [hc.dest_cell]; omega
  obtain ⟨t,N,out,ht,o,e⟩ := Stage49.RAM.pipeline_drive [] [] 0 x ρ m hn
    ⟨cp.1,cp.2⟩ hc.end_cell dest
  have tr : Traced (first++tail) ρ ⟨0,0,m⟩ t ⟨57,n+2*middle n,out⟩ := by
    apply lift tail ρ m t 0 0 _ hn hc.one
    · simpa only [Stage49.RAM.pipeline,first,List.length_nil,List.nil_append,List.append_nil,
        Nat.zero_add] using e
    · have hw := Mask.cubic hg
      have hl : n ≤ n^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
      have hq := ticks_room n x.bits
      simp +decide [focus,hs.boundary,hc.end_cell,dest]
      omega
  have fr (a : Nat) (ha : 8 ≤ a ∧ a ≤ 10 ∨ a = 126 ∨ a = 127 ∨ 128*n ≤ a ∧ a ≤ 129*n) :
      out a = m a := o.frame a (by unfold Stage49.Ties.Keep Stage49.Ties.dest; omega)
  refine ⟨t,N,out,ht,o,⟨hn,?_,?_,?_,hs.image.low,hs.image.high,?_,?_⟩,tr⟩
  · simp only [Stage48.Watchdog.Live,fr 8 (by omega),fr 9 (by omega),fr 10 (by omega)]
    exact hs.live
  · rw [fr 126 (by omega),hs.len]
  · rw [fr 127 (by omega),hs.boundary]
  · intro i hi
    rw [fr _ (by omega),hs.image.items i hi]
  · rw [fr _ (by omega),hs.image.goal]

#print axioms lift
#print axioms start
end Stage50.Opening
