import Finish
namespace Stage47
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
def oGuess (t i : ℕ) := guess t i 0 10000000000000000000000000000000000
def oCheck (ct c h a b : ℕ) (k : Box) (i : ℕ) :=
  boundPair (elem ct c h 0 k i) (oGuess a i,oGuess b i)
def checkMean (n a : ℕ) := scaleDown (total (oGuess a) n) n
def checkEnd (n a : ℕ) := below (checkMean n a) (ex (mul lambdab ρcb)) &&
                            decide (0 < (checkMean n a).lo)
def Good (n : ℕ) := logMoment n false < rhoC ∧ logMoment n true < rhoC

theorem direct_compare {n ct st c h a b : ℕ} {k : Box}
    (t : Verified n ct st c h 0 k) (hn : 16 < n)
    (ht : AtAll n (oCheck ct c h a b k))
    (ha : checkEnd n a = true) (hb : checkEnd n b = true) : Good n := by
  have e : Case n n 0 := Or.inr ⟨rfl,hn,rfl⟩
  have f (d : Bool) : moment n d = avg n (fun i => realWeight n d (Stage46.node n i)) := by
    rw [moment,mean,if_neg (by omega),grid_eq _ _ (fun i => realWeight n d (Stage46.node n i))
      (fun j => weight_real e.valid d _),Complex.ofReal_re]
  have h₁ : Holds (checkMean n a) (moment n false) := by
    rw [f]; apply scale_ok; apply total_ok
    intro i hi
    have hv := ht i hi
    rw [oCheck,boundPair,Bool.and_eq_true] at hv
    exact (fits_ok (t.node_ok e i hi false) hv.1).2
  have h₂ : Holds (checkMean n b) (moment n true) := by
    rw [f]; apply scale_ok; apply total_ok
    intro i hi
    have hv := ht i hi
    rw [oCheck,boundPair,Bool.and_eq_true] at hv
    exact (fits_ok (t.node_ok e i hi true) hv.2).2
  rw [checkEnd,Bool.and_eq_true,decide_eq_true_eq] at ha hb
  exact ⟨upper_log h₁ ρc_ok ha.1 ha.2,upper_log h₂ ρc_ok hb.1 hb.2⟩

theorem joinChecks {n i k : ℕ} {f : ℕ → Bool}
    (e : allB f i k = true) (q : ∀ j, i+k ≤ j → j < n → f j = true) :
    ∀ j, i ≤ j → j < n → f j = true := by
  intro j h hj
  rcases lt_or_ge j (i+k) with u|u
  · exact allB_ok e j h u
  · exact q j u hj
#print axioms direct_compare
end Stage47
