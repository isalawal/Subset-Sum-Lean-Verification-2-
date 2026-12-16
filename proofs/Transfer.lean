import Assemble
import Stage49.bounds.proof.PrefixLaw
import Official

namespace Stage49.Machine
open BigOSpeedrun.SubsetSum SpeedrunDraft Stage49.Link Stage49.Lock Stage49.Bounds
open Stage48.Watchdog (slot patch patchState patchOutcome)
open Stage48.Randomness
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {n w : Nat} {x : Instance n}
abbrev Steps (P : List Instr) (ρ : Nat → BitVec w) (s : Config w) (j : Nat) (z : Config w) :=
  drive P ρ j s = .running z

def Safe (P : List Instr) (ρ : Nat → BitVec w) (s : Config w) : Prop :=
  ∀ B, allowed (patch s.mem B) (P.getD s.pc .reject) = true ∧
    tick P ρ (patchState s B) = patchOutcome B (tick P ρ s)

def Traced (P : List Instr) (ρ : Nat → BitVec w) (s : Config w) (j : Nat) (z : Config w) : Prop :=
  Steps P ρ s j z ∧ ∀ i < j, ∀ y, Steps P ρ s i y → Safe P ρ y

theorem Traced.join {P : List Instr} {ρ : Nat → BitVec w} {s u z : Config w} {j k : Nat}
    (h : Traced P ρ s j u) (g : Traced P ρ u k z) : Traced P ρ s (j+k) z := by
  refine ⟨?_,?_⟩
  · rw [Steps,drive_add,h.1]; exact g.1
  intro i hi y e
  by_cases hl : i < j
  · exact h.2 i hl y e
  rw [Steps,show i = j+(i-j) by omega,drive_add,h.1] at e
  exact g.2 (i-j) (by omega) y e

theorem patch_drop (P : List Instr) (ρ : Nat → BitVec w) (B u : Nat) (s : Config w) :
    search P ρ B (patchState s u) = search P ρ B s := by
  have h : patch (patch s.mem u) = patch s.mem := by
    funext b a
    unfold patch
    split <;> rfl
  cases B with
  | zero => rfl
  | succ B => simp only [search, patchState, h]

theorem Traced.consume {P : List Instr} {ρ : Nat → BitVec w} {s z : Config w} {j : Nat}
    (h : Traced P ρ s j z) (B : Nat) : search P ρ (j+B) s = search P ρ B z := by
  induction j generalizing s with
  | zero =>
    have he : s = z := Outcome.running.inj h.1
    rw [he,Nat.zero_add]
  | succ j ih =>
    have e := h.1
    have ok := h.2 0 (by omega) s rfl (j+B)
    rw [Nat.succ_add,search]
    simp only [ok.1,ite_true]
    have hs : tick P ρ ⟨s.pc,s.r,patch s.mem (j+B)⟩ = patchOutcome (j+B) (tick P ρ s) := ok.2
    rw [hs]
    rw [Steps,drive] at e
    cases ht : tick P ρ s with
    | halted b => rw [ht] at e; contradiction
    | running y =>
      simp only [patchOutcome,patch_drop]
      apply ih
      refine ⟨by simpa only [ht] using e,?_⟩
      intro i hi a ha
      exact h.2 (i+1) (by omega) a (by simpa only [Steps,drive,ht] using ha)

/-- Only successful source traces need to be safe and short. Any other
execution (including a timeout) is already covered by total_sound. -/
def Found (P : List Instr) (x : Instance n) (m ρ : Memory x) : Prop :=
  ∃ j < ticks n, ∃ z, Traced P ρ ⟨0,0,m⟩ j z ∧ P.getD z.pc .reject = .accept ∧
    Stage48.RAM.total x (z.mem 2).toNat n = x.t

theorem found (P : List Instr) (x : Instance n) (m ρ : Memory x) (h : Found P x m ρ) :
    verdict x (search P ρ (ticks n) ⟨0,0,m⟩) = true := by
  obtain ⟨j,hj,z,hz,hp,he⟩ := h
  rw [show ticks n = j+(ticks n-j-1+1) by omega,hz.consume,search]
  simp only [hp,allowed,addrOK,blocked,tick,Bool.not_false,Bool.and_self,ite_true]
  change decide (Stage48.RAM.total x (z.mem 2).toNat n = x.t) = true
  exact decide_eq_true he

/-- The initial state is fixed before choosing a tape. -/
theorem same_entry (P : List Instr) (x : Instance n) (hn : 2 ≤ n) (hg : guarded n x.bits) :
    ∃ m, Seal x m (ticks n) ∧ Copied x m ∧ ∀ ρ,
      run (program P) x ρ (quick n) =
        some (verdict x (search P ρ (ticks n) ⟨0,0,m⟩)) := by
  obtain ⟨t,m,ht,hr,hs,hc⟩ := entry P x hn hg (fun _ => 0)
  refine ⟨m,hs,hc,?_⟩
  intro ρ
  have trace := zero_draw_drive _ _ ρ _ _ _ hr rfl
  apply enough (k := t+(4*ticks n+2+reserve n)) (by unfold quick ticks reserve; omega)
  rw [run,exec_split _ _ _ _ ⟨0,0,loadWords _ x.input⟩,trace]
  exact checked_exec prologue P ρ (finish P ρ) _ ⟨0,0,m⟩ hs

/-- A lower bound using the menu law with modulo bias already charged. -/
def Success (P : List Instr) (x : Instance n) (m : Memory x) : Prop :=
  ∃ (T : Tree) (H M D p : Nat), H ≤ ticks n ∧ M ≤ 2^(2*(n+x.bits)) ∧
    0 < D ∧ 3*D ≤ 4*p ∧ Law (2^wordLength n x.bits) M D true T H p ∧
    ∀ ρ, T.read ρ = true → Found P x m ρ

theorem correct (P : List Instr) (x : Instance n) (hn : 2 ≤ n)
    (hy : guarded n x.bits → x.yes → ∀ m, Seal x m (ticks n) → Copied x m → Success P x m) :
    Correct (program P) x := by
  by_cases h : ¬x.yes ∨ ¬guarded n x.bits
  · exact correct_outside P x hn h
  have hx : x.yes := by exact Classical.byContradiction (fun e => h (.inl e))
  have hg : guarded n x.bits := by exact Classical.byContradiction (fun e => h (.inr e))
  obtain ⟨m,hs,hc,hr⟩ := same_entry P x hn hg
  obtain ⟨T,H,M,D,p,ht,hM,hD,hp,law,hw⟩ := hy hg hx m hs hc
  have hb : H ≤ 2^(n+x.bits) :=
    Nat.le_trans ht (Nat.pow_le_pow_right (by decide) (by omega : 1213*n/2490 ≤ n+x.bits))
  have hq : H ≤ quick n := by unfold ticks at ht; unfold quick; omega
  have hh := law.two_thirds hq hD hp
    (Stage48.Randomness.word_room hn (by unfold Instance.bits; omega) hb hM)
  refine ⟨quick n,fun ρ => by rw [hr]; rfl, .inl ⟨hx,?_⟩⟩
  apply Nat.le_trans hh
  apply Nat.mul_le_mul_left
  rw [hits,official_count,official_count]
  apply total_mono
  intro i _
  split
  · rename_i e
    rw [hr,found _ _ _ _ (hw _ e),ite_eq_left rfl]
    exact Nat.le_refl _
  · exact Nat.zero_le _

#print axioms Traced.join
#print axioms Traced.consume
#print axioms found
#print axioms same_entry
#print axioms correct
end Stage49.Machine
