import Certify
import Horizon

namespace Stage49.Machine
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Link Stage49.Lock Stage49.Bounds
open Stage48.Watchdog (slot Live)
open Stage48.RAM (put Image)
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

def block := 61 + (checkCode.length + 1)
def clockPC := block + (fallback.length + 1)
def header := dispatch (block+36) clockPC
def slowStart := header ++ unit header.length checkCode
def before := slowStart ++ unit slowStart.length fallback
def freeze : List Instr := [.mul 126 4 9, .mul 127 2 9]
def prologue := before ++ timer ++ freeze
def suffixP (P : List Instr) := body prologue (slot prologue P.length) P
def program (P : List Instr) := compile prologue P

theorem hlen : header.length = 61 := dispatch_length _ _
theorem slen : slowStart.length = block := by
  rw [slowStart,List.length_append,size,hlen,block]
theorem blen : before.length = clockPC := by
  rw [before,List.length_append,size,slen,clockPC]
theorem layout (P : List Instr) : program P = before ++ timer ++ freeze ++ suffixP P := rfl

variable {n : Nat} {x : Instance n}
abbrev Memory (x : Instance n) := Nat → BitVec (wordLength n x.bits)
abbrev Copied (x : Instance n) (m : Memory x) :=
  CopyRep m (loadWords _ x.input) n (128*n) (n+2)

theorem route (P : List Instr) (x : Instance n) (hn : 2 ≤ n) (ρ : Memory x) :
    ∃ t m, t ≤ 12*n+41 ∧
      drive (program P) ρ t ⟨0,0,loadWords _ x.input⟩ =
        .running ⟨if guarded n x.bits then before.length else slowStart.length+36,0,m⟩ ∧
      Copied x m := by
  rw [blen,slen,layout,before,slowStart]
  simp only [List.append_assoc]
  exact dispatch_drive _ _ _ x hn ρ

def frozen {w : Nat} (m : Nat → BitVec w) := put (put m 126 (m 4*m 9)) 127 (m 2*m 9)
theorem seal_copy {m : Memory x} (hn : 2 ≤ n) (copy : Copied x m)
    (live : Live m (ticks n)) (len : (m 4).toNat = n) :
    Seal x (frozen m) (ticks n) ∧ Copied x (frozen m) := by
  have frame (a : Nat) (ha : a < 126 ∨ 127 < a) : frozen m a = m a := by
    simp only [frozen,put,ite_eq_right (by omega : a ≠ 127),ite_eq_right (by omega : a ≠ 126)]
  have one (i : Nat) : (m i * m 9).toNat = (m i).toNat := by
    rw [BitVec.toNat_mul,live.2.1,Nat.mul_one,Nat.mod_eq_of_lt (m i).isLt]
  have cp : Copied x (frozen m) := by
    refine ⟨copy.first,copy.last,copy.base,copy.safe,copy.one,copy.end_cell,copy.source_cell,
      copy.dest_cell,?_,by intro i a b; omega⟩
    intro u hu hk
    rw [frame _ (by omega),copy.copied u hu hk]
  obtain ⟨ha,ht⟩ := copy_values x hn cp
  refine ⟨⟨hn,⟨live.1,live.2.1,live.2.2⟩,(one 4).trans len,?_,
      ⟨by omega,Nat.lt_trans (by omega) copy.safe,ha,ht⟩⟩,cp⟩
  change (m 2*m 9).toNat = _
  rw [one,copy.dest_cell]; omega

theorem freeze_trace (P : List Instr) (ρ m : Memory x) :
    drive (program P) ρ 2 ⟨(before ++ timer).length,0,m⟩ =
      .running ⟨slot prologue 0,0,frozen m⟩ := by
  let base := before ++ timer
  have get (k : Nat) (hk : k < 2) :
      (program P).getD (base.length+k) .reject = freeze.getD k .reject := by
    change ((base ++ freeze) ++ suffixP P).getD _ _ = _
    rw [List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,List.getElem?_append_left (show k < freeze.length from hk)]
    rfl
  have g₀ : (program P).getD base.length .reject = .mul 126 4 9 := get 0 (by decide)
  have g₁ : (program P).getD (base.length+1) .reject = .mul 127 2 9 := get 1 (by decide)
  have e : slot prologue 0 = base.length+1+1 := by
    simp only [slot,prologue,List.length_append,Nat.mul_zero,Nat.add_zero,base]
    rfl
  change drive _ _ _ ⟨base.length,0,m⟩ = _
  rw [e]
  simp only [drive,tick,g₀,g₁]
  rfl

theorem enough {P : List Instr} {ρ : Memory x} {k t : Nat} {v : Bool}
    (ht : k ≤ t) (h : run P x ρ k = some v) : run P x ρ t = some v := by
  have hv := exec_more_fuel P ρ k (t-k) ⟨0,0,loadWords _ x.input⟩ v h
  rw [Nat.add_sub_of_le ht] at hv
  exact hv

theorem slow (P : List Instr) (x : Instance n) (hn : 2 ≤ n) (hg : ¬guarded n x.bits)
    (ρ : Memory x) :
    ∃ v : Bool, run (program P) x ρ (exactCost n) = some v ∧ (v = true ↔ x.yes) := by
  obtain ⟨t,m,ht,hr,hc⟩ := route P x hn ρ
  rw [ite_eq_right hg] at hr
  obtain ⟨v,hv,he⟩ := resume x hn ρ slowStart (timer ++ freeze ++ suffixP P) m hc
  refine ⟨v,enough (k := t+fallbackBudget n) (by unfold exactCost; omega) ?_,he⟩
  rw [run,exec_split _ _ _ _ ⟨0,0,loadWords _ x.input⟩,hr]
  simp only [layout,before,place,List.append_assoc] at hv ⊢
  exact hv

theorem entry (P : List Instr) (x : Instance n) (hn : 2 ≤ n)
    (hg : guarded n x.bits) (ρ : Memory x) :
    ∃ t m, t ≤ 12*n+59 ∧
      drive (program P) ρ t ⟨0,0,loadWords _ x.input⟩ =
        .running ⟨slot prologue 0,0,m⟩ ∧
      Seal x m (ticks n) ∧ Copied x m := by
  obtain ⟨t,m,ht,hr,hc⟩ := route P x hn ρ
  rw [ite_eq_left hg] at hr
  obtain ⟨m',htm,cp,live,len,_⟩ := timer_drive before (freeze ++ suffixP P) x hg ρ m hc
  change drive ((before ++ timer) ++ (freeze ++ suffixP P)) _ _ _ = _ at htm
  rw [← List.append_assoc (before ++ timer),←layout] at htm
  refine ⟨t+16+2, frozen m',by omega,?_,seal_copy hn cp live len⟩
  rw [drive_add,drive_add _ _ t,hr]
  simp only [htm]
  exact freeze_trace (x := x) P ρ m'

theorem finish (P : List Instr) (ρ : Memory x) : Exit (program P) x ρ := by
  have e : program P = place header checkCode
      (unit slowStart.length fallback ++ timer ++ freeze ++ suffixP P) := by
    simp only [layout,before,slowStart,place,List.append_assoc]
  rw [e]
  exact exit_place ρ _ _ hlen

theorem fast (P : List Instr) (x : Instance n) (hn : 2 ≤ n)
    (hg : guarded n x.bits) (ρ : Memory x) :
    ∃ m, Seal x m (ticks n) ∧ Copied x m ∧
      run (program P) x ρ (quick n) =
        some (verdict x (search P ρ (ticks n) ⟨0,0,m⟩)) := by
  obtain ⟨t,m,ht,hr,hs,hc⟩ := entry P x hn hg ρ
  refine ⟨m,hs,hc,enough (k := t+(4*ticks n+2+reserve n))
    (by unfold quick ticks reserve; omega) ?_⟩
  rw [run,exec_split _ _ _ _ ⟨0,0,loadWords _ x.input⟩,hr]
  exact checked_exec prologue P ρ (finish P ρ) _ ⟨0,0,m⟩ hs

/-- Holds for every instruction list, including lists that loop, attempt
to overwrite the instance, or submit invalid witnesses. -/
theorem total_sound (P : List Instr) (x : Instance n) (hn : 2 ≤ n) (ρ : Memory x) :
    ∃ v, run (program P) x ρ (horizon n x.bits) = some v ∧
      (v = true → x.yes) ∧ (¬guarded n x.bits → x.yes → v = true) := by
  unfold horizon
  split
  · rename_i h
    obtain ⟨m,_,_,e⟩ := fast P x hn h ρ
    exact ⟨_,e,accepted,fun bad => (bad h).elim⟩
  · rename_i h
    obtain ⟨v,e,iff⟩ := slow P x hn h ρ
    exact ⟨v,e,iff.mp,fun _ => iff.mpr⟩

theorem correct_outside (P : List Instr) (x : Instance n) (hn : 2 ≤ n)
    (hx : ¬x.yes ∨ ¬guarded n x.bits) : Correct (program P) x := by
  classical
  apply correct_of_all_tapes _ _ (horizon n x.bits) (decide x.yes) (by simp)
  intro ρ
  obtain ⟨v,e,hy,hg⟩ := total_sound P x hn ρ
  rw [e]
  have he : v = true ↔ x.yes :=
    ⟨hy,fun hh => hg (hx.resolve_left (by exact fun h => h hh)) hh⟩
  exact congrArg some (Bool.eq_iff_iff.mpr (he.trans decide_eq_true_iff.symm))

theorem every_tape (P : List Instr) (c : Nat) (n : Nat) (x : Instance n)
    (hn : 2 ≤ n) (hb : x.bits ≤ n^c) (ρ : Memory x) :
    (run (program P) x ρ (uniform c n)).isSome := by
  obtain ⟨v,e,_⟩ := total_sound P x hn ρ
  exact Option.isSome_iff_exists.mpr ⟨v,enough (horizon_le hb) e⟩

/-- The time quantifiers in SolvedInTime, including program independence of c. -/
theorem official_time (P : List Instr) (c : Nat) :
    ∃ T : Nat → Nat, BigO T ((76147:Rat)/156250) ∧
      ∀ (n : Nat) (x : Instance n), 2 ≤ n → x.bits ≤ n ^ c →
      ∀ ρ, (run (program P) x ρ (T n)).isSome :=
  ⟨uniform c,official_bigO c,every_tape P c⟩

theorem candidate_time (P : List Instr) (c : Nat) :
    ∃ T : Nat → Nat, BigO T ((487149:Rat)/1000000) ∧
      ∀ (n : Nat) (x : Instance n), 2 ≤ n → x.bits ≤ n ^ c →
      ∀ ρ, (run (program P) x ρ (T n)).isSome :=
  ⟨uniform c,candidate_bigO c,every_tape P c⟩

#print axioms seal_copy
#print axioms slow
#print axioms entry
#print axioms finish
#print axioms fast
#print axioms total_sound
#print axioms correct_outside
#print axioms every_tape
#print axioms official_time
#print axioms candidate_time
end Stage49.Machine
