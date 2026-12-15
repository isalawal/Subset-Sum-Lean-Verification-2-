import SeriesBridge51

/-! Frozen integer block grid and finite table-pattern index. This is
the concrete pattern menu of symmetric.py, before physical caps.
The per-block score hypotheses come from the actual evaluator. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 2000000

def blockUp (v m : Int) : Int := ceil (v+m) (4096*m)
def blockDown (v m : Int) : Int := (v-m)/(4096*m)

theorem blockUp_accuracy (v m : Int) (hm : 0<m) (x : ℝ)
    (h : |(v:ℝ)/(2^40*(m:ℝ))-x|≤1/2^40) :
    x≤(blockUp v m:ℝ)/2^28 ∧
      (blockUp v m:ℝ)/2^28-x<1/200000000 := by
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  obtain ⟨r,s⟩ := ceil_residual (v+m) (4096*m) (by omega)
  have r' : 0≤(blockUp v m:ℝ)*(4096*(m:ℝ))-((v:ℝ)+(m:ℝ)) := by
    unfold blockUp
    exact_mod_cast r
  have s' : (blockUp v m:ℝ)*(4096*(m:ℝ))-((v:ℝ)+(m:ℝ))<4096*(m:ℝ) := by
    unfold blockUp
    exact_mod_cast s
  let a := (v:ℝ)/(2^40*(m:ℝ))
  let b := (blockUp v m:ℝ)/2^28
  have eq : b-a=((blockUp v m:ℝ)*(4096*(m:ℝ))-(v:ℝ))/(2^40*(m:ℝ)) := by
    dsimp [a,b]
    field_simp [mp.ne'] <;> ring
  have lo : 1/2^40≤b-a := by
    rw [eq,le_div_iff₀ (by positivity)]
    ring_nf
    linarith [r']
  have hi : b-a<1/2^40+1/2^28 := by
    rw [eq,div_lt_iff₀ (by positivity)]
    ring_nf
    linarith [s']
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  change x≤b ∧ b-x<_
  constructor
  · change -(1/2^40)≤a-x at h₁
    linarith
  · change a-x≤1/2^40 at h₂
    linarith only [hi,h₂,show (1:ℝ)/2^40+1/2^28+1/2^40<1/200000000 by norm_num]

theorem blockDown_accuracy (v m : Int) (hm : 0<m) (x : ℝ)
    (h : |(v:ℝ)/(2^40*(m:ℝ))-x|≤1/2^40) :
    (blockDown v m:ℝ)/2^28≤x ∧
      x-(blockDown v m:ℝ)/2^28<1/200000000 := by
  have eq : blockDown v m = -blockUp (-v) m := by
    unfold blockDown blockUp ceil
    rw [show v-m= -(-v+m) by ring,neg_neg]
  have hz : |((-v:Int):ℝ)/(2^40*(m:ℝ))-(-x)|≤1/2^40 := by
    push_cast
    rw [show -(v:ℝ)/(2^40*(m:ℝ))-(-x)=-((v:ℝ)/(2^40*(m:ℝ))-x) by ring,abs_neg]
    exact h
  have h' := blockUp_accuracy (-v) m hm (-x) hz
  rw [eq]
  push_cast
  constructor <;> linarith [h'.1,h'.2]

def extent : ℕ := 2^32
abbrev BlockCode := Fin (extent+1) × Fin (2*extent+1) × Fin (2*extent+1)
def ValidBlock := {a : BlockCode // a.2.1.val≤a.1.val+extent ∧ a.2.2.val≤a.1.val+extent}
instance : Fintype ValidBlock := by unfold ValidBlock; infer_instance
instance : Nonempty ValidBlock := ⟨⟨(0,0,0),by norm_num [extent]⟩⟩

/-- Actual lexicographic pattern menu has exactly one code per allowed
D,A,E triple; a/e are stored with an extent bias. -/
def PatternMenu (g : ℕ) := Fin g → ValidBlock
instance (g : ℕ) : Fintype (PatternMenu g) := by unfold PatternMenu; infer_instance

theorem block_code_count : Fintype.card ValidBlock≤2^101 := by
  have h := Fintype.card_le_of_injective (fun a : ValidBlock => a.val) Subtype.val_injective
  apply h.trans
  simp only [BlockCode,Fintype.card_prod,Fintype.card_fin]
  norm_num [extent]

theorem pattern_menu_count (g : ℕ) : Fintype.card (PatternMenu g)≤2^(102*g) := by
  unfold PatternMenu
  rw [Fintype.card_fun,Fintype.card_fin]
  have h := Nat.pow_le_pow_left block_code_count g
  apply h.trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every rounded block with the established envelope and entropy order
belongs to the finite menu, including exact grid endpoints. -/
theorem rounded_code (d a e m : Int) (hm : 0<m) (D A E : ℝ)
    (hD : 0≤D) (hD' : D≤15) (hA : -15≤A) (hE : -15≤E)
    (ha : A≤D) (he : E≤D)
    (hd : |(d:ℝ)/(2^40*(m:ℝ))-D|≤1/2^40)
    (hα : |(a:ℝ)/(2^40*(m:ℝ))-A|≤1/2^40)
    (hε : |(e:ℝ)/(2^40*(m:ℝ))-E|≤1/2^40) :
    0≤blockUp d m ∧ blockUp d m≤(extent:Int) ∧
    -(extent:Int)≤blockDown a m ∧ blockDown a m≤blockUp d m ∧
    -(extent:Int)≤blockDown e m ∧ blockDown e m≤blockUp d m := by
  obtain ⟨d₁,d₂⟩ := blockUp_accuracy d m hm D hd
  obtain ⟨a₁,a₂⟩ := blockDown_accuracy a m hm A hα
  obtain ⟨e₁,e₂⟩ := blockDown_accuracy e m hm E hε
  have du : (blockUp d m:ℝ)≤(extent:ℝ) := by norm_num [extent] at d₁ d₂ ⊢; linarith
  have dl : (0:ℝ)≤(blockUp d m:ℝ) := by norm_num at d₁; linarith
  have al : -(extent:ℝ)≤(blockDown a m:ℝ) := by norm_num [extent] at a₂ ⊢; linarith
  have el : -(extent:ℝ)≤(blockDown e m:ℝ) := by norm_num [extent] at e₂ ⊢; linarith
  have ad : (blockDown a m:ℝ)≤(blockUp d m:ℝ) := by norm_num at a₁ d₁; linarith
  have ed : (blockDown e m:ℝ)≤(blockUp d m:ℝ) := by norm_num at e₁ d₁; linarith
  exact ⟨by exact_mod_cast dl,by exact_mod_cast du,by exact_mod_cast al,by exact_mod_cast ad,
    by exact_mod_cast el,by exact_mod_cast ed⟩

#print axioms blockUp_accuracy
#print axioms blockDown_accuracy
#print axioms block_code_count
#print axioms pattern_menu_count
#print axioms rounded_code
end
end GateB.Numerics
