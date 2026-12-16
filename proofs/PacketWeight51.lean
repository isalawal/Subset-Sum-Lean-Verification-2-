import PacketChar51
import PacketError51

/-! Mathematical fixed.py weighted interface. The list L consists of
the actual signed exponents f+k*a. The target exponent is -k*rho.
All integer products are exact until the sole componentwise rounding. -/
namespace GateB.Numerics
open Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def weightedRaw (q : ℕ) (p c : Int) (L : List Int) : IPair :=
  mulPair (charQ q c p) (exactPairProduct (L.map (fun x =>
    addPair (packetScale q,0) (charQ q x p))))

def weightedPacket (q : ℕ) (p c : Int) (L : List Int) (factor d : Int) : IPair :=
  scalePair (weightedRaw q p c L) factor (d*(packetScale q)^L.length)

def weightedIdeal (p c : Int) (L : List Int) (factor d : Int) : ℂ :=
  unitChar c p * (L.map (fun x => 1+unitChar x p)).prod *
    Complex.ofReal ((factor:ℝ)/(d:ℝ))

private theorem scale_real (q : ℕ) : (packetScale q:ℝ)=(2:ℝ)^q := by
  unfold packetScale
  push_cast
  rfl

private theorem decode_scale_one (q : ℕ) :
    decodeAt ((2:ℝ)^q) (packetScale q,0)=1 := by
  apply Complex.ext <;> simp [decodeAt,scale_real,show (2:ℝ)^q≠0 by positivity]

theorem weightedRaw_decode (q : ℕ) (p c : Int) (L : List Int) :
    decodeAt ((2:ℝ)^(q*(L.length+1))) (weightedRaw q p c L)=
      decodeQ q (charQ q c p) *
      (L.map (fun x=>1+decodeQ q (charQ q x p))).prod := by
  unfold weightedRaw
  rw [pow_mul,pow_succ',decodeAt_mul]
  have e : (L.map (fun x=>addPair (packetScale q,0) (charQ q x p))).length=L.length := by simp
  rw [←e,decodeAt_product,List.map_map]
  congr 1
  congr 1
  apply List.map_congr_left
  intro x _
  change decodeAt ((2:ℝ)^q) (addPair (packetScale q,0) (charQ q x p))=_
  rw [decodeAt_add,decode_scale_one]
  rfl

theorem weightedRaw_error (q : ℕ) (hq : 160≤q) (p c : Int) (hp : 0<p) (L : List Int) :
    ‖decodeAt ((2:ℝ)^(q*(L.length+1))) (weightedRaw q p c L)-
      unitChar c p*(L.map (fun x=>1+unitChar x p)).prod‖ ≤
      ((L.length:ℝ)+1)*3^L.length/(2:ℝ)^q := by
  rw [weightedRaw_decode]
  let pairs := L.map (fun x => (1+decodeQ q (charQ q x p),1+unitChar x p))
  have e : ∀ z∈pairs, ‖z.1‖≤3 ∧ ‖z.2‖≤3 ∧ ‖z.1-z.2‖≤1/(2:ℝ)^q := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    have hc := charQ_accuracy q hq x p hp
    have hn := unitChar_norm x p
    have hδ : 1/(2:ℝ)^q≤1 := by
      apply div_le_one (by positivity) |>.mpr
      exact one_le_pow₀ (by norm_num)
    have h : ‖decodeQ q (charQ q x p)‖≤2 := by
      have ht := norm_add_le (decodeQ q (charQ q x p)-unitChar x p) (unitChar x p)
      rw [sub_add_cancel] at ht
      linarith
    constructor
    · exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    constructor
    · exact (norm_add_le _ _).trans (by rw [norm_one,hn]; norm_num)
    · simpa only [add_sub_add_left_eq_sub] using hc
  have h := weighted_product_error pairs (decodeQ q (charQ q c p)) (unitChar c p)
      (1/(2:ℝ)^q) (by positivity) (charQ_accuracy q hq c p hp) (unitChar_norm c p) e
  simpa [pairs,List.map_map,div_eq_mul_inv,Function.comp_def] using h

/-- The exact denominator in weighted is d*2^(len*q). The error bound
includes the sole nearest rounding; factor/d need not be integral. -/
theorem weightedPacket_accuracy (q : ℕ) (hq : 160≤q) (p c : Int) (hp : 0<p)
    (L : List Int) (factor d : Int) (hd : 0<d) :
    ‖decodeQ q (weightedPacket q p c L factor d)-weightedIdeal p c L factor d‖≤
      |(factor:ℝ)/(d:ℝ)| * ((L.length:ℝ)+1)*3^L.length/(2:ℝ)^q+1/(2:ℝ)^q := by
  let Q := (2:ℝ)^q
  let raw := weightedRaw q p c L
  let exact := unitChar c p*(L.map (fun x=>1+unitChar x p)).prod
  let approx := decodeAt ((2:ℝ)^(q*(L.length+1))) raw
  let w := Complex.ofReal ((factor:ℝ)/(d:ℝ))
  have Qp : 0<Q := by positivity
  have dp : 0<d*(packetScale q)^L.length := by unfold packetScale; positivity
  have rr := round_decodeAt raw factor (d*(packetScale q)^L.length) dp Q Qp
  have e : decodeAt Q raw * Complex.ofReal ((factor:ℝ)/((d*(packetScale q)^L.length:Int):ℝ)) =
      approx*w := by
    have eqQ : (2:ℝ)^(q*(L.length+1))=Q*Q^L.length := by
      rw [pow_mul,pow_succ']
    have eqD : ((d*(packetScale q)^L.length:Int):ℝ)=(d:ℝ)*Q^L.length := by
      push_cast
      rw [scale_real]
    dsimp only [approx,w]
    rw [eqQ,eqD]
    apply Complex.ext <;>
      simp only [decodeAt,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] <;>
      field_simp [show (d:ℝ)≠0 by exact_mod_cast hd.ne',Qp.ne'] <;> ring
  rw [e] at rr
  have he := weightedRaw_error q hq p c hp L
  change ‖approx-exact‖≤_ at he
  have h : ‖approx*w-exact*w‖≤
      |(factor:ℝ)/(d:ℝ)| * ((L.length:ℝ)+1)*3^L.length/(2:ℝ)^q := by
    rw [←sub_mul,norm_mul]
    have hw : ‖w‖=|(factor:ℝ)/(d:ℝ)| := by simp [w,abs_div]
    rw [hw]
    refine (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans_eq ?_
    ring
  change ‖decodeAt Q (scalePair raw factor (d*(packetScale q)^L.length))-exact*w‖≤_
  rw [show decodeAt Q (scalePair raw factor (d*(packetScale q)^L.length))-exact*w=
    (decodeAt Q (scalePair raw factor (d*(packetScale q)^L.length))-approx*w)+(approx*w-exact*w) by ring]
  exact (norm_add_le _ _).trans ((add_le_add rr h).trans_eq (by ring))

#print axioms weightedRaw_decode
#print axioms weightedRaw_error
#print axioms weightedPacket_accuracy
end
end GateB.Numerics
