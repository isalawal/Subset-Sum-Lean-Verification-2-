import Submission.UnconditionalRAM
import Relocate
namespace Stage49.Link
open BigOSpeedrun.SubsetSum SpeedrunDraft
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

/-- Resume at the exact copied-input interface. The internal generation
    derivation below reuses UnconditionalRAM.prefix_from_copy, generalized
    here to arbitrary scratch contents and without the old bootstrap trace. -/
theorem resume_parts {n l r : Nat} (x : Instance n) (hn : 2 ≤ n)
    (hl : n/2 = l) (hr : n-l = r)
    (ρ : Nat → BitVec (wordLength n x.bits))
    (m : Nat → BitVec (wordLength n x.bits))
    (copy : CopyRep m (loadWords _ x.input) n (128*n) (n+2)) :
    ∃ v : Bool, exec fallback ρ (fallbackBudget n) 36 0 m = some v ∧ (v = true ↔ x.yes) := by
  have splitN : l+r = n := by omega
  have small : l ≤ r := by omega
  have cap := stage_pow_mono small
  have pos := stage_pow_pos r
  have room : 256*n+4*2^r < 2^wordLength n x.bits := by
    rw [← hr, ← hl]; exact (word_room x hn).1
  have val := (word_room x hn).2.1
  obtain ⟨weights,target⟩ := copy_values x hn copy
  obtain ⟨m₁,start,f₁,base₁,alt₁,right₁,frame₁⟩ :=
    setup_left ρ hn hl hr room copy.end_cell copy.one target
  have leftArena : Arena (wordLength n x.bits) (128*n) 0 l (256*n) (2^r) (2^x.bits) :=
    ⟨by omega,by omega,cap,by omega,
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : l ≤ n)) val⟩
  have seed₁ := seed_left f₁ base₁ alt₁ pos (by omega) (by omega)
  have input₁ (i : Nat) (hi : i < l) : (m₁ (128*n+(0+i))).toNat = weight x (0+i) := by
    rw [frame₁ _ (by omega), weights _ (by omega)]
  obtain ⟨c,m₂,A,a,hc,gen₁,hA,addrA,ha,dataA,f₂,frame₂⟩ :=
    generate_half ρ false leftArena (weight_bound x) f₁ (prefix_at_58_64 ρ 0 m₁) seed₁ input₁
  have right₂ : (m₂ 8).toNat = 256*n+2*2^r := by
    rw [frame₂ _ (by unfold Outside; omega),right₁]
  obtain ⟨m₃,switch,f₃,left₃,base₃,ptr₃,alt₃,frame₃⟩ :=
    setup_right ρ f₂ addrA right₂ (by omega) (by omega)
  have rightArena :
      Arena (wordLength n x.bits) (128*n) l r (256*n+2*2^r) (2^r) (2^x.bits) :=
    ⟨by omega,by omega,Nat.le_refl _,by omega,
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : r ≤ n)) val⟩
  have seed₃ := seed_right f₃ ptr₃ base₃ alt₃ pos (by omega) (by omega)
  have input₃ (i : Nat) (hi : i < r) : (m₃ (128*n+(l+i))).toNat = weight x (l+i) := by
    rw [frame₃ _ (by omega),frame₂ _ (by unfold Outside; omega),
        frame₁ _ (by omega),weights _ (by omega)]
  obtain ⟨d,m₄,B,b,hd,gen₂,hB,addrB,hb,dataB,f₄,frame₄⟩ :=
    generate_half ρ true rightArena (weight_bound x) f₃ (prefix_at_104_110 ρ 0 m₃) seed₃ input₃
  have left₄ : (m₄ 7).toNat = A := by
    rw [frame₄ _ (by unfold Outside; omega),left₃]
  have data₄ (i : Nat) (hi : i < 2^l) : (m₄ (A+i)).toNat = a i := by
    rw [frame₄ _ (by unfold Outside; omega),frame₃ _ (by omega),dataA i hi]
  have layout := half_layout (t := x.t) hn splitN small room val (weight_bound x) hA hB ha hb
  obtain ⟨m₅,finish,scan⟩ := setup_scan ρ f₄ layout.left_safe layout.right_safe
    (by omega) (by omega) left₄ addrB data₄ dataB
  have steps := drive_join (drive_join (drive_join (drive_join start gen₁) switch) gen₂) finish
  obtain ⟨v,hv,hyes⟩ := scan_ram_full ρ 0 a b (2^l) (2^r) x.t A B layout ha.sorted hb.sorted m₅ scan
  let cost := 22+c+4+d+5+(12*(2^l+2^r)+3)
  have hc : cost ≤ fallbackBudget n := by
    unfold cost fallbackBudget fallbackL fallbackR
    rw [hl,hr]
    omega
  have hr₀ : exec fallback ρ cost 36 0 m = some v := by
    unfold cost
    rw [exec_split _ _ _ _ ⟨36,0,m⟩,steps]
    exact hv
  have hm := exec_more_fuel fallback ρ cost (fallbackBudget n-cost) ⟨36,0,m⟩ v hr₀
  rw [Nat.add_sub_of_le hc] at hm
  exact ⟨v,hm,hyes.trans (half_pair x splitN ha hb).symm⟩

theorem resume {n : Nat} (x : Instance n) (hn : 2 ≤ n)
    (ρ : Nat → BitVec (wordLength n x.bits)) (pre tail : List Instr)
    (m : Nat → BitVec (wordLength n x.bits))
    (copy : CopyRep m (loadWords _ x.input) n (128*n) (n+2)) :
    ∃ v : Bool, exec (place pre fallback tail) ρ (fallbackBudget n) (pre.length+36) 0 m =
      some v ∧ (v = true ↔ x.yes) := by
  have h : loc pre fallback 36 = pre.length+36 := by
    unfold loc
    rw [Nat.min_eq_left (by decide +kernel : 36 ≤ fallback.length)]
  rw [← h,exec_place]
  exact resume_parts x hn rfl rfl ρ m copy

#print axioms resume_parts
#print axioms resume
end Stage49.Link
