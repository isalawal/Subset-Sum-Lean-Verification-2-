import WordDP
import Stage49.bounds.proof.Capacity

namespace Stage49.Hybrid
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Machine Stage49.Link Stage49.Lock
open Stage49.Bounds Stage49.Word Stage49.Recovery
open Stage48.Watchdog (slot)
open Stage48.RAM (put)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
variable {n : Nat} {x : Instance n}

/-- At the first excluded position a single bitset is insufficient. -/
theorem overflow :
    16 ∈ Stage48.supp [16] ∧
    ((reach 16 [16] >>> (16#16)) &&& 1).toNat = 0 := by decide +kernel

theorem fits (n b : Nat) (hg : guarded n b) : n*((6*n+6)+9)+9 < ticks n := by
  have hn := hg.1
  have he : n^2 ≤ n^1000 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp : 1 ≤ (n+b+2)^39 := Nat.pow_pos (by omega)
  have h₁ : n^2 ≤ n^1000 * (n+b+2)^39 :=
    Nat.le_trans he (Nat.le_mul_of_pos_right _ hp)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 6 ≤ symmetric n + 1000*Stage48.Bounds.overhead n + 1000)
  have h₃ := Nat.le_trans (Nat.mul_le_mul h₁ h₂) (clock_capacity hg)
  rw [Nat.pow_two,show 2^6=64 by decide] at h₃
  have ha : n ≤ n*n := Nat.le_mul_of_pos_right _ (by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm n 6]
  omega

def selector : List Instr :=
  [.one 3,.sub 4 2 3,.load 5 4,.shl 6 3 5,.blt 6 3 (block+36)]

def small {n : Nat} (x : Instance n) := guarded n x.bits ∧ x.t < wordLength n x.bits
instance (x : Instance n) : Decidable (small x) := by unfold small; infer_instance

def probe {w : Nat} (m : Nat → BitVec w) :=
  let m := put m 3 1
  let m := put m 4 (m 2-m 3)
  let m := put m 5 (m (m 4).toNat)
  put m 6 (m 3 <<< m 5)

theorem split (hn : 2 ≤ n) (ρ : Memory x) (m : Memory x) (cp : Copied x m)
    (tail : List Instr) :
    drive (before ++ selector ++ tail) ρ 5 ⟨before.length,0,m⟩ =
      .running ⟨if x.t < wordLength n x.bits then (before ++ selector).length
          else block+36,0,probe m⟩ ∧ Copied x (probe m) := by
  let w := wordLength n x.bits
  have f (i : Nat) (hi : 7 ≤ i ∨ i ≤ 2) : probe m i = m i := by
    simp only [probe,put,ite_eq_right (show i ≠ 6 by omega),ite_eq_right (show i ≠ 5 by omega),
      ite_eq_right (show i ≠ 4 by omega),ite_eq_right (show i ≠ 3 by omega)]
  have cp' : Copied x (probe m) := by
    refine ⟨cp.first,cp.last,cp.base,cp.safe,cp.one,cp.end_cell,cp.source_cell,cp.dest_cell,?_,
      by intro i hi hl; omega⟩
    intro i hi hl
    rw [f _ (by omega),cp.copied i hi hl]
  have d := cp.dest_cell
  have o := cp.one
  have a : (m 2-1).toNat = 128*n+n := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  have t : (probe m 5).toNat = x.t := by
    change (put (put m 3 1) 4 (m 2-1) (m 2-1).toNat).toNat = x.t
    rw [a,put,ite_eq_right (by omega : 128*n+n ≠ 4),put,ite_eq_right (by omega : 128*n+n ≠ 3)]
    exact (copy_values x hn cp).2
  have bit : (probe m 6).toNat = 2^x.t % 2^w := by
    change ((1#w) <<< (probe m 5).toNat).toNat = _
    rw [BitVec.toNat_shiftLeft,t,show (1#w).toNat = 1 from o,Nat.shiftLeft_eq,Nat.one_mul]
  have test : probe m 6 < probe m 3 ↔ ¬x.t < wordLength n x.bits := by
    rw [BitVec.lt_def,bit,show (probe m 3).toNat = 1 from o]
    change 2^x.t % 2^w < 1 ↔ ¬x.t < w
    by_cases h : x.t < w
    · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
      have := stage_pow_pos x.t; omega
    rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ (by omega : w ≤ x.t))]
    omega
  let Q := before ++ selector ++ tail
  have get (k : Nat) (hk : k < 5) :
      Q.getD (before.length+k) .reject = selector.getD k .reject := by
    rw [show Q = before ++ (selector ++ tail) by simp [Q],
      List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,List.getElem?_append_left (show k < selector.length from hk)]
    rfl
  have g₀ : Q.getD before.length .reject = .one 3 := get 0 (by decide)
  have g₁ : Q.getD (before.length+1) .reject = .sub 4 2 3 := get 1 (by decide)
  have g₂ : Q.getD (before.length+2) .reject = .load 5 4 := get 2 (by decide)
  have g₃ : Q.getD (before.length+3) .reject = .shl 6 3 5 := get 3 (by decide)
  have g₄ : Q.getD (before.length+4) .reject = .blt 6 3 (block+36) := get 4 (by decide)
  have trace : drive Q ρ 5 ⟨before.length,0,m⟩ =
      .running ⟨if probe m 6 < probe m 3 then block+36 else before.length+5,0,probe m⟩ := by
    simp only [drive,tick,g₀,g₁,g₂,g₃,g₄]
    rfl
  refine ⟨?_,cp'⟩
  simp only [test,ite_not] at trace
  rw [List.length_append]
  exact trace

def source := code query
def base := before ++ selector
def pro := base ++ timer ++ freeze
def backend := body pro (slot pro source.length) source
def machine := compile pro source

theorem select_run (x : Instance n) (hn : 2 ≤ n) (ρ : Memory x) :
    ∃ t m, t ≤ 12*n+46 ∧
      drive machine ρ t ⟨0,0,loadWords _ x.input⟩ =
        .running ⟨if small x then base.length else slowStart.length+36,0,m⟩ ∧ Copied x m := by
  let tail := timer ++ freeze ++ backend
  have h : machine = before ++ selector ++ tail := by
    change (base ++ timer ++ freeze ++ backend) = _
    simp only [base,tail,List.append_assoc]
  have first : ∃ t m, t ≤ 12*n+41 ∧
      drive machine ρ t ⟨0,0,loadWords _ x.input⟩ =
        .running ⟨if guarded n x.bits then before.length else slowStart.length+36,0,m⟩ ∧
      Copied x m := by
    rw [h,blen,slen,before,slowStart]
    simp only [List.append_assoc]
    exact dispatch_drive _ _ _ x hn ρ
  obtain ⟨t,m,ht,e,hc⟩ := first
  by_cases hg : guarded n x.bits
  · obtain ⟨g,c⟩ := split hn ρ m hc tail
    rw [←h,←slen] at g
    rw [ite_eq_left hg] at e
    refine ⟨t+5,probe m,by omega,?_,c⟩
    rw [drive_add,e]
    simpa only [small,hg,true_and,base] using g
  · have hs : ¬small x := fun u => hg u.1
    rw [ite_eq_right hg] at e
    refine ⟨t,m,by omega,?_,hc⟩
    rw [ite_eq_right hs]
    exact e

theorem fallback_exact (x : Instance n) (hn : 2 ≤ n) (h : ¬small x) (ρ : Memory x) :
    ∃ v : Bool, run machine x ρ (exactCost n+5) = some v ∧ (v = true ↔ x.yes) := by
  obtain ⟨t,m,ht,hr,hc⟩ := select_run x hn ρ
  rw [ite_eq_right h] at hr
  obtain ⟨v,hv,he⟩ := resume x hn ρ slowStart (selector ++ timer ++ freeze ++ backend) m hc
  refine ⟨v,enough (k := t+fallbackBudget n) (by unfold exactCost; omega) ?_,he⟩
  rw [run,exec_split _ _ _ _ ⟨0,0,loadWords _ x.input⟩,hr]
  have e : machine = before ++ selector ++ timer ++ freeze ++ backend := rfl
  simp only [e,before,place,List.append_assoc] at hv ⊢
  exact hv

theorem probe_run (x : Instance n) (hn : 2 ≤ n) (h : small x) (ρ : Memory x) :
    ∃ m, Seal x m (ticks n) ∧ Copied x m ∧
      run machine x ρ (quick n+5) = some (verdict x (search source ρ (ticks n) ⟨0,0,m⟩)) := by
  obtain ⟨t,m,ht,hr,hc⟩ := select_run x hn ρ
  rw [ite_eq_left h] at hr
  obtain ⟨u,hm,cp,live,len,_⟩ := timer_drive base (freeze ++ backend) x h.1 ρ m hc
  have layout : machine = base ++ timer ++ freeze ++ backend := rfl
  rw [← List.append_assoc (base ++ timer),←layout] at hm
  have hf : drive machine ρ 2 ⟨(base ++ timer).length,0,u⟩ =
      .running ⟨slot pro 0,0,frozen u⟩ := by
    let b := base ++ timer
    have get (k : Nat) (hk : k < 2) :
        machine.getD (b.length+k) .reject = freeze.getD k .reject := by
      change ((b ++ freeze) ++ backend).getD _ _ = _
      rw [List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left,List.getElem?_append_left (show k < freeze.length from hk)]
      rfl
    have g₀ : machine.getD b.length .reject = .mul 126 4 9 := get 0 (by decide)
    have g₁ : machine.getD (b.length+1) .reject = .mul 127 2 9 := get 1 (by decide)
    have e : slot pro 0 = b.length+1+1 := by
      simp only [slot,pro,List.length_append,Nat.mul_zero,Nat.add_zero,b]
      rfl
    change drive _ _ _ ⟨b.length,0,u⟩ = _
    rw [e]
    simp only [drive,tick,g₀,g₁]
    rfl
  have fin : Exit machine x ρ := by
    have g : machine = place header checkCode
        (unit slowStart.length fallback ++ selector ++ timer ++ freeze ++ backend) := by
      simp only [layout,base,before,slowStart,place,List.append_assoc]
    rw [g]
    exact exit_place ρ _ _ hlen
  obtain ⟨hs,hcp⟩ := seal_copy hn cp live len
  refine ⟨frozen u,hs,hcp,enough (k := t+16+2+(4*ticks n+2+reserve n))
    (by unfold quick ticks reserve; omega) ?_⟩
  have g : drive machine ρ (t+16+2) ⟨0,0,loadWords _ x.input⟩ =
      .running ⟨slot pro 0,0,frozen u⟩ := by
    rw [drive_add,drive_add _ _ t,hr]
    simp only [hm]
    exact hf
  rw [run,exec_split _ _ _ _ ⟨0,0,loadWords _ x.input⟩,g]
  exact checked_exec pro source ρ fin _ ⟨0,0,frozen u⟩ hs

def limit (n : Nat) := 4*fallbackBudget n

theorem charges (n : Nat) : quick n+5 ≤ limit n ∧ exactCost n+5 ≤ limit n := by
  have he : 2^(1213*n/2490) ≤ fallbackR n := stage_pow_mono (by omega)
  have h := stage_pow_pos (n-n/2)
  unfold quick limit exactCost fallbackBudget fallbackR at *
  omega

theorem half : BigO limit ((1:Rat)/2) := by
  have d : ((1:Rat)/2).den = 2 := by decide +kernel
  obtain ⟨K,h⟩ := fallback_budget_bigO
  refine ⟨16*K,?_⟩
  intro n hn
  have e := h n hn
  rw [d] at e
  rw [d,limit,Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ e

#print axioms overflow
#print axioms fits
#print axioms split
#print axioms select_run
#print axioms fallback_exact
#print axioms probe_run
#print axioms charges
#print axioms half
end Stage49.Hybrid
