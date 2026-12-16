import Submission.GenerateRAM
import Submission.FallbackComposition

namespace SpeedrunDraft
open BigOSpeedrun.SubsetSum
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- The disjoint halves give a single n-term bound, even when both cursors
    point at their largest elements. -/
theorem half_layout {w n l r t A B D : Nat} {a b f : Nat → Nat}
    (hn : 2 ≤ n) (hs : l+r = n) (hl : l ≤ r)
    (hroom : 256*n+4*2^r < 2^w) (hval : n*D < 2^w)
    (hf : ∀ i, f i ≤ D)
    (hA : A = 256*n ∨ A = 256*n+2^r)
    (hB : B = 256*n+2*2^r ∨ B = 256*n+2*2^r+2^r)
    (ha : HalfSums f 0 l a) (hb : HalfSums f l r b) :
    ScanLayout w a b (2^l) (2^r) t A B := by
  have := stage_pow_mono hl
  refine ⟨by omega,by omega,by omega,by omega,Or.inl (by omega),?_⟩
  intro u v hu hv
  have h := Nat.add_le_add (half_bound ha hf u hu) (half_bound hb hf v hv)
  rw [← Nat.add_mul, hs] at h
  exact Nat.lt_of_le_of_lt h hval

/-- All PCs here refer to the original fixed fallback. Each segment uses
    actual drive fuel, so no running configuration is padded. -/
theorem prefix_from_copy {n l r : Nat} (x : Instance n) (hn : 2 ≤ n)
    (hl : n/2 = l) (hr : n-l = r)
    (ρ : Nat → BitVec (wordLength n x.bits))
    (m : Nat → BitVec (wordLength n x.bits))
    (boot : drive fallback ρ (7*n+16) ⟨0,0,loadWords _ x.input⟩ = .running ⟨36,0,m⟩)
    (copy : CopyRep m (loadWords _ x.input) n (128*n) (n+2)) :
    PrefixCertificate x ρ := by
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
  have run := drive_join (drive_join (drive_join (drive_join (drive_join boot start) gen₁)
    switch) gen₂) finish
  unfold PrefixCertificate fallbackL fallbackR
  rw [hl,hr]
  exact ⟨7*n+16+22+c+4+d+5,A,B,a,b,m₅,by omega,run,layout,
    ha.sorted,hb.sorted,scan,half_pair x splitN ha hb⟩

theorem fallback_prefix {n : Nat} (x : Instance n) (hn : 2 ≤ n)
    (ρ : Nat → BitVec (wordLength n x.bits)) : PrefixCertificate x ρ := by
  obtain ⟨m,run,copy⟩ := bootstrap_official x hn ρ
  exact prefix_from_copy x hn rfl rfl ρ m run copy

/-- The named program returns the right verdict at this explicit horizon,
    without even the polynomial input-bit restriction in SolvedInTime. -/
theorem fallback_verdict {n : Nat} (x : Instance n) (hn : 2 ≤ n)
    (ρ : Nat → BitVec (wordLength n x.bits)) :
    ∃ b : Bool, run fallback x ρ (fallbackBudget n) = some b ∧ (b = true ↔ x.yes) :=
  fallback_run_of_prefix x ρ (fallback_prefix x hn ρ)

/-- Deterministic all-tape correctness at the official exponent one half. -/
theorem fallback_solved : SolvedInTime (1/2 : Rat) :=
  fallback_solved_of_prefix (fun _ x hn ρ => fallback_prefix x hn ρ)

#print axioms half_layout
#print axioms prefix_from_copy
#print axioms fallback_prefix
#print axioms fallback_verdict
#print axioms fallback_solved
end SpeedrunDraft
