import Coverage44
namespace Stage49.Checksum
open Stage48.Reduction Stage47 Stage46 SubsetSumTransfer Finset
noncomputable section
set_option maxHeartbeats 3600000
variable {P n : ℕ} [NeZero P]

def high (x : Phase P n) := filterHigh (fieldAt rCoeffs) κ x
def low (P n : ℕ) [NeZero P] : Fin n → Option (Fin P) → ℝ :=
  filterLow (fieldAt sCoeffs) κ

def shape (I : Finset (Fin n)) (y : Fin n → Pattern) : Pattern :=
  ⟨up (avg I fun i => (y i).D),down (avg I fun i => (y i).A),down (avg I fun i => (y i).E)⟩

def mass (I : Finset (Fin n)) (y : Fin n → Pattern)
    (a : ℝ) (H L : Fin n → Option (Fin P) → ℝ) :=
  eventMass (wholeTables (fun _ : Fin n => filterMenu) I.toList)
    (tableWeight (filterBase a) I.toList)
    (blockPass (fun _ : Fin n => filterMenu)
      (fun i t => H i t*lambda₂) (fun i t => L i t*lambda₂) I.toList
      ((a*((shape I y).A*lambda₂)-3*(eps*lambda₂))*I.card)
      ((a*((shape I y).E*lambda₂)-3*(eps*lambda₂))*I.card))

theorem safe_low {v w : ℝ} (e : |v-w/lambda₂| ≤ err) :
    w-eps*lambda₂ ≤ v*lambda₂ := by
  have he := (abs_le.mp e).1
  have h : w/lambda₂ ≤ v+eps := by unfold eps err at *; linarith
  have ht := (div_le_iff₀ lambda_pos).mp h
  linarith

theorem directional (x : Phase P n) (I : Finset (Fin n)) (hc : 0 < (I.card:ℝ))
    (f : Fin n → Fin P → ℝ) (t : Fin n → ℝ)
    (ht : ∀ i, |t i - score (filterK (fieldAt rCoeffs) (fieldAt sCoeffs) (x i)) (f i)/lambda₂| ≤ err) :
    let raw := filterMeanTotal (fieldAt rCoeffs) (fieldAt sCoeffs) x f I.toList
    (I.card:ℝ)*(down (avg I t)*lambda₂) ≤ raw ∧ raw ≤ (I.card:ℝ)*(up (avg I t)*lambda₂) := by
  let z := fun i => score (filterK (fieldAt rCoeffs) (fieldAt sCoeffs) (x i)) (f i)
  let d := avg I (fun i => z i/lambda₂)
  have mul : (I.card:ℝ)*(d*lambda₂) =
      filterMeanTotal (fieldAt rCoeffs) (fieldAt sCoeffs) x f I.toList := by
    rw [filterMeanTotal,sum_map_toList]
    change (I.card:ℝ)*(((∑ i ∈ I, z i/lambda₂)/I.card)*lambda₂) = ∑ i ∈ I, z i
    rw [←sum_div]
    field_simp [lambda_pos.ne',hc.ne'] <;> ring
  have h : |avg I t - d| ≤ err := avg_err I _ _ ht
  dsimp only
  rw [←mul]
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (down_bounds _ _ h).1 lambda_pos.le) hc.le,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (up_bounds _ _ h).1 lambda_pos.le) hc.le⟩

/-- Single row at the designated frequency, with the actual rational rounding
directions. H and L are evaluated in bits, as are the coordinate means. -/
theorem row (x : Phase P n) (I : Finset (Fin n)) (y : Fin n → Pattern)
    (a : ℝ) (H L : Fin n → Option (Fin P) → ℝ)
    (ha : 0 ≤ a) (hb : a ≤ 1)
    (len : 13500000000000000000 ≤ I.card)
    (hD : ∀ i, |(y i).D - (scores (x i)).D| ≤ err)
    (hA : ∀ i, |(y i).A - (scores (x i)).A| ≤ err)
    (hE : ∀ i, |(y i).E - (scores (x i)).E| ≤ err)
    (hH : ∀ i t, |H i t - high x i t/lambda₂| ≤ err)
    (hL : ∀ i t, |L i t - low P n i t/lambda₂| ≤ err) :
    1/(2*unitWeight ((a*(shape I y).D+eps)*I.card)) ≤ mass I y a H L := by
  have hl : (13500000000000000000:ℝ) ≤ I.card := by exact_mod_cast len
  have hc : 0 < (I.card:ℝ) := by linarith
  have he : 0 < eps := by norm_num [eps]
  let R := lambda₂*(37/10)
  have hk : 0 ≤ κ := by norm_num [κ]
  have hp := lambda_pos
  have k : 2*κ*R ≤ 15*lambda₂ := by unfold R κ; linarith
  have hc₂ : 2*(R+R) ≤ 15*lambda₂ := by unfold R; linarith
  have hsize : 6*((I.card:ℝ)*(15*lambda₂)^2) ≤ (eps*lambda₂*I.card)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg hc.le (sq_nonneg lambda₂))
    unfold eps
    linarith only [h]
  have q := concrete_block_acceptance (fieldAt rCoeffs) (fieldAt sCoeffs) x κ a R R (15*lambda₂)
    (eps*lambda₂) ((shape I y).D*lambda₂) ((shape I y).A*lambda₂) ((shape I y).E*lambda₂)
    I.toList (fun i t => H i t*lambda₂) (fun i t => L i t*lambda₂)
    hk ha hb (fun w => field_bound rCoeffs w real_r)
    (fun w => field_bound sCoeffs w (normSreal.trans (by norm_num))) hc₂ k k (mul_pos he hp)
    (by simpa using hc) (by simpa using hsize) (fun i t _ => safe_low (hH i t)) (fun i t _ => safe_low (hL i t))
    (by rw [length_toList]; exact (directional x I hc
      (fun i w => filterF (fieldAt rCoeffs) κ (x i+w)) _ hA).1)
    (by rw [length_toList]; exact (directional x I hc
      (fun _ => filterG (fieldAt sCoeffs) κ) _ hE).1)
    (by rw [length_toList]; exact (directional x I hc
      (fun i => filterK (fieldAt rCoeffs) (fieldAt sCoeffs) (x i)) _ hD).2)
  rw [length_toList] at q
  rw [unitWeight,show lambda₂*((a*(shape I y).D+eps)*I.card) =
    (a*((shape I y).D*lambda₂)+eps*lambda₂)*I.card by ring]
  exact q

theorem failure {p a D l : ℝ} {N : ℕ} (hp : p ≤ 1)
    (h : 1/(2*unitWeight ((a*D+eps)*l)) ≤ p)
    (r : unitWeight ((a*D+4*eps)*l) ≤ N) :
    (1-p)^N ≤ Real.exp (-(unitWeight (3*eps*l)/2)) := by
  have lo (t : ℝ) : 0 < unitWeight t := Real.exp_pos _
  have q : unitWeight (3*eps*l)/2 ≤ (N:ℝ)*p := by
    calc
      _ = unitWeight ((a*D+4*eps)*l)*(1/(2*unitWeight ((a*D+eps)*l))) := by
        rw [show (a*D+4*eps)*l = (3*eps*l)+((a*D+eps)*l) by ring]
        have add (x y : ℝ) : unitWeight (x+y) = unitWeight x * unitWeight y := by
          simp [unitWeight,mul_add,Real.exp_add]
        rw [add]
        generalize hB : unitWeight ((a*D+eps)*l) = b
        have hb : b ≠ 0 := by
          rw [← hB]
          exact (lo _).ne'
        field_simp [hb] <;> ring
      _ ≤ _ := mul_le_mul r h (by have := lo ((a*D+eps)*l); positivity) (by positivity)
  calc
    _ ≤ (Real.exp (-p))^N :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp) (by linarith [Real.add_one_le_exp (-p)]) _
    _ ≤ _ := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith)

#print axioms failure
#print axioms safe_low
#print axioms directional
#print axioms row
end
end Stage49.Checksum
