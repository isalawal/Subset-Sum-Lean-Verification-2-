import PrimitiveWave51

/-! Mathematical product and final rounding interface for the actual
dyadic weighted and alias packet maps. The exact integer recurrence,
not repeated rounded complex multiplication, is used at packet precision. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def decodeAt (s : ℝ) (a : IPair) : ℂ := ⟨(a.1:ℝ)/s,(a.2:ℝ)/s⟩
def addPair (a b : IPair) : IPair := (a.1+b.1,a.2+b.2)
def exactPairProduct : List IPair → IPair
  | [] => (1,0)
  | a::as => mulPair a (exactPairProduct as)

theorem decodeAt_mul (s t : ℝ) (a b : IPair) :
    decodeAt (s*t) (mulPair a b)=decodeAt s a*decodeAt t b := by
  by_cases hs : s=0
  · subst s; apply Complex.ext <;> simp [decodeAt,mulPair,Complex.mul_re,Complex.mul_im]
  by_cases ht : t=0
  · subst t; apply Complex.ext <;> simp [decodeAt,mulPair,Complex.mul_re,Complex.mul_im]
  apply Complex.ext <;> simp [decodeAt,mulPair,Complex.mul_re,Complex.mul_im] <;>
    push_cast <;> field_simp [hs,ht] <;> ring

theorem decodeAt_add (s : ℝ) (a b : IPair) :
    decodeAt s (addPair a b)=decodeAt s a+decodeAt s b := by
  apply Complex.ext <;> simp [decodeAt,addPair,add_div]

theorem decodeAt_product (s : ℝ) (L : List IPair) :
    decodeAt (s^L.length) (exactPairProduct L)=(L.map (decodeAt s)).prod := by
  induction L with
  | nil => apply Complex.ext <;> simp [decodeAt,exactPairProduct]
  | cons a L ih =>
    simp only [List.length_cons,exactPairProduct,List.map_cons,List.prod_cons]
    rw [pow_succ',decodeAt_mul,ih]

theorem complex_product_bounds (L : List (ℂ × ℂ)) (B δ : ℝ)
    (hB : 1≤B) (hδ : 0≤δ)
    (h : ∀ z∈L, ‖z.1‖≤B ∧ ‖z.2‖≤B ∧ ‖z.1-z.2‖≤δ) :
    ‖(L.map Prod.fst).prod‖≤B^L.length ∧
    ‖(L.map Prod.snd).prod‖≤B^L.length ∧
    ‖(L.map Prod.fst).prod-(L.map Prod.snd).prod‖≤(L.length:ℝ)*B^L.length*δ := by
  have bp : 0≤B := by linarith
  induction L with
  | nil => simp [hδ]
  | cons a L ih =>
    obtain ⟨a1,a2,ad⟩ := h a (by simp)
    obtain ⟨b1,b2,bd⟩ := ih (fun z hz=>h z (by simp [hz]))
    let x := (L.map Prod.fst).prod
    let y := (L.map Prod.snd).prod
    change ‖x‖≤_ at b1
    change ‖y‖≤_ at b2
    change ‖x-y‖≤_ at bd
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    refine ⟨?_,?_,?_⟩
    · rw [norm_mul,mul_comm]
      exact mul_le_mul b1 a1 (norm_nonneg _) (pow_nonneg bp _)
    · rw [norm_mul,mul_comm]
      exact mul_le_mul b2 a2 (norm_nonneg _) (pow_nonneg bp _)
    change ‖a.1*x-a.2*y‖≤_
    rw [show a.1*x-a.2*y=(a.1-a.2)*x+a.2*(x-y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have m1 := mul_le_mul ad b1 (norm_nonneg _) hδ
    have m2 := mul_le_mul a2 bd (norm_nonneg _) bp
    have m3 := mul_le_mul_of_nonneg_right hB (mul_nonneg (pow_nonneg bp L.length) hδ)
    nlinarith only [m1,m2,m3]

/-- Target times n factors, each 1+character, with exact multiplication
and a single approximate target character. -/
theorem weighted_product_error (L : List (ℂ × ℂ)) (a b : ℂ) (δ : ℝ)
    (hδ : 0≤δ) (ha : ‖a-b‖≤δ) (hb : ‖b‖=1)
    (h : ∀ z∈L, ‖z.1‖≤3 ∧ ‖z.2‖≤3 ∧ ‖z.1-z.2‖≤δ) :
    ‖a*(L.map Prod.fst).prod-b*(L.map Prod.snd).prod‖≤
      ((L.length:ℝ)+1)*3^L.length*δ := by
  obtain ⟨h1,_,h2⟩ := complex_product_bounds L 3 δ (by norm_num) hδ h
  let x := (L.map Prod.fst).prod
  let y := (L.map Prod.snd).prod
  change ‖x‖≤_ at h1
  change ‖x-y‖≤_ at h2
  change ‖a*x-b*y‖≤_
  rw [show a*x-b*y=(a-b)*x+b*(x-y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,hb,one_mul]
  have m := mul_le_mul ha h1 (norm_nonneg _) hδ
  nlinarith only [m,h2]

/-- Componentwise rounding of a single exact dyadic product, with
general integer numerator and denominator. -/
theorem round_decodeAt (a : IPair) (f d : Int) (hd : 0<d) (Q : ℝ) (hQ : 0<Q) :
    ‖decodeAt Q (scalePair a f d) -
      decodeAt Q a * Complex.ofReal ((f:ℝ)/(d:ℝ))‖≤1/Q := by
  have r := near_real (a.1*f) d hd
  have i := near_real (a.2*f) d hd
  push_cast at r i
  have re : |(decodeAt Q (scalePair a f d)-decodeAt Q a*Complex.ofReal ((f:ℝ)/(d:ℝ))).re|≤1/(2*Q) := by
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    change |(near (a.1*f) d:ℝ)/Q-((a.1:ℝ)/Q*((f:ℝ)/(d:ℝ))-(a.2:ℝ)/Q*0)|≤_
    rw [show (near (a.1*f) d:ℝ)/Q-((a.1:ℝ)/Q*((f:ℝ)/(d:ℝ))-(a.2:ℝ)/Q*0)=
      ((near (a.1*f) d:ℝ)-(a.1:ℝ)*(f:ℝ)/(d:ℝ))/Q by ring,
      abs_div,abs_of_pos hQ]
    exact (div_le_div_of_nonneg_right r hQ.le).trans_eq (by ring)
  have im : |(decodeAt Q (scalePair a f d)-decodeAt Q a*Complex.ofReal ((f:ℝ)/(d:ℝ))).im|≤1/(2*Q) := by
    simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    change |(near (a.2*f) d:ℝ)/Q-((a.1:ℝ)/Q*0+(a.2:ℝ)/Q*((f:ℝ)/(d:ℝ)))|≤_
    rw [show (near (a.2*f) d:ℝ)/Q-((a.1:ℝ)/Q*0+(a.2:ℝ)/Q*((f:ℝ)/(d:ℝ)))=
      ((near (a.2*f) d:ℝ)-(a.2:ℝ)*(f:ℝ)/(d:ℝ))/Q by ring,
      abs_div,abs_of_pos hQ]
    exact (div_le_div_of_nonneg_right i hQ.le).trans_eq (by ring)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add re im).trans_eq (by ring))

/-- Every potential contribution is counted, with multiplicity; zero
payments may appear. No probabilistic independence is needed here. -/
theorem sum_packet_error {I : Type*} [Fintype I] (f g : I→ℂ) (δ : ℝ)
    (h : ∀ i, ‖f i-g i‖≤δ) :
    ‖(∑ i,f i)-(∑ i,g i)‖≤(Fintype.card I:ℝ)*δ := by
  rw [←sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _=>h i)).trans_eq (by simp [mul_comm]))

/-- At q=8n+32 the weighted aggregate error budget is small even at
the worst allowed multiplicity and number of terms. -/
theorem weighted_budget (n : ℕ) :
    (2:ℝ)^(2*n)*((2:ℝ)^(2*n)*((n:ℝ)+1)*3^n/(2:ℝ)^(8*n+32)+1/(2:ℝ)^(8*n+32))≤
      1/(2:ℝ)^(n+32)+1/(2:ℝ)^(6*n+32) := by
  have hn : n+1≤2^n := by induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have nr : (n:ℝ)+1≤(2:ℝ)^n := by exact_mod_cast hn
  have p : (3:ℝ)^n≤(2:ℝ)^(2*n) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h := mul_le_mul nr p (by positivity) (by positivity)
  have b : (2:ℝ)^(2*n)*((2:ℝ)^(2*n)*((n:ℝ)+1)*3^n/(2:ℝ)^(8*n+32))≤1/(2:ℝ)^(n+32) := by
    have e : (2:ℝ)^(2*n)*((2:ℝ)^(2*n)*((n:ℝ)+1)*3^n/(2:ℝ)^(8*n+32))=
      (2:ℝ)^(4*n)*(((n:ℝ)+1)*3^n)/(2:ℝ)^(8*n+32) := by
      rw [show 4*n=2*n+2*n by omega,pow_add]; ring
    rw [e]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity) |>.trans_eq ?_
    rw [←pow_add,←pow_add,show 4*n+(n+2*n)=7*n by omega,
      show 8*n+32=7*n+(n+32) by omega,pow_add]
    field_simp
  rw [mul_add]
  have c : (2:ℝ)^(2*n)*(1/(2:ℝ)^(8*n+32))=1/(2:ℝ)^(6*n+32) := by
    rw [show 8*n+32=2*n+(6*n+32) by omega,pow_add]
    field_simp
  rw [c]
  exact add_le_add b le_rfl

theorem alias_budget (n : ℕ) :
    (2:ℝ)^n*((n:ℝ)*2^n/(2:ℝ)^(8*n+32))+1/(2:ℝ)^(8*n+32)≤
      1/(2:ℝ)^(5*n+32)+1/(2:ℝ)^(8*n+32) := by
  have hn' : n+1≤2^n := by induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hn : n≤2^n := by omega
  have nr : (n:ℝ)≤(2:ℝ)^n := by exact_mod_cast hn
  refine add_le_add ?_ le_rfl
  have h := mul_le_mul_of_nonneg_right nr (by positivity : 0≤(2:ℝ)^n)
  have e : (2:ℝ)^n*((n:ℝ)*2^n/(2:ℝ)^(8*n+32))=(2:ℝ)^n*((n:ℝ)*2^n)/(2:ℝ)^(8*n+32) := by ring
  rw [e]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)).trans_eq ?_
  rw [←pow_add,←pow_add,show n+(n+n)=3*n by omega,
    show 8*n+32=3*n+(5*n+32) by omega,pow_add]
  field_simp

#print axioms decodeAt_mul
#print axioms decodeAt_add
#print axioms decodeAt_product
#print axioms complex_product_bounds
#print axioms weighted_product_error
#print axioms round_decodeAt
#print axioms sum_packet_error
#print axioms weighted_budget
#print axioms alias_budget
end
end GateB.Numerics
