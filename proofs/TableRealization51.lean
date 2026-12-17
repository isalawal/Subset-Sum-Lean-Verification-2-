import TableBudget51
import AliasPacket51
import PacketWeight51
import Coupled50
import Circle
import Assembly51

/-! Candidate concrete historical Grid. The score and row-count ingredients
are the existing certified numerical modules. The full seed is a proof-only
finite alphabet; the executable consumes the separate activation/residue
slots, not a random draw of the alphabet's index. -/
namespace GateB.Numerics
open scoped Fin.NatCast Fin.CommRing
open Stage46 Stage47 Stage48.Reduction Stage49.Checksum Stage49.Sampling Stage50.Shared
open SubsetSumTransfer Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {P n g : ℕ} [NeZero P]

private theorem angle_eq (z : Fin P) : realAngle z.val P=angleAt z := by
  rw [residue_angle]
  rfl

private theorem score_identification (z : Fin P) :
    fullScores P z.val 0 0=(Stage48.Reduction.scores z).D ∧
    fullScores P z.val 0 1=(Stage48.Reduction.scores z).A ∧
    fullScores P z.val 0 2=(Stage48.Reduction.scores z).E := by
  have hh (w : Fin P) : filterF (fieldAt rCoeffs) κ (z+w)=
      marginal P rCoeffs (angleAt z+angleAt w) := by
    rw [filterF,filter_marginal]
    unfold Stage47.marginal
    rw [Stage47.shifted] <;> rfl
  have hd := score_bits z _ _ (filter_density z)
  have ha := score_bits z _ (fun w=>marginal P rCoeffs (angleAt z+w)) hh
  have he := score_bits z (filterG (fieldAt sCoeffs) κ) (Stage47.marginal P sCoeffs) (filter_marginal sCoeffs)
  refine ⟨?_,?_,?_⟩
  · simpa [fullScores,realScoresAt,angle_eq,Stage48.Reduction.scores,lrScore] using hd.symm
  · simpa [fullScores,realScoresAt,angle_eq,Stage48.Reduction.scores,highScore] using ha.symm
  · simpa [fullScores,realScoresAt,angle_eq,Stage48.Reduction.scores,lowScore] using he.symm

def tiltInt (z : Fin P) (i : Fin 5) := circleTestScores P z.val 0 i

def tiltActual (z : Fin P) : Pattern :=
  ⟨(tiltInt z 0:ℝ)/2^40,(tiltInt z 1:ℝ)/2^40,(tiltInt z 2:ℝ)/2^40⟩

theorem actual_grid_eval (z : Fin P) :
    |(tiltActual z).D-(Stage48.Reduction.scores z).D|≤err ∧
    |(tiltActual z).A-(Stage48.Reduction.scores z).A|≤err ∧
    |(tiltActual z).E-(Stage48.Reduction.scores z).E|≤err := by
  obtain ⟨hd,ha,he⟩ := score_identification z
  have h := five_actual_scores P (NeZero.pos P) z.val 0
  exact ⟨by simpa [tiltActual,tiltInt,err,hd] using (h 0).le,
    by simpa [tiltActual,tiltInt,err,ha] using (h 1).le,
    by simpa [tiltActual,tiltInt,err,he] using (h 2).le⟩

/-- The same H,L functions used in Labels.accepted. No approximation
hypothesis is passed into Realizes. -/
def actualHigh (x : Phase P n) (i : Fin n) : Option (Fin P)→ℝ
  | none => 0
  | some w => (testActual P false (x i+w):ℝ)/2^40

def actualLow (i : Fin n) : Option (Fin P)→ℝ
  | none => 0
  | some w => (testActual P true w:ℝ)/2^40

private theorem actual_high_accuracy (x : Phase P n) (i : Fin n) (t : Option (Fin P)) :
    |actualHigh x i t-high x i t/lambda₂|≤err := by
  cases t with
  | none => simp [actualHigh,high,filterHigh,starLog,err] <;> positivity
  | some w =>
    have h := testActual_accuracy P (NeZero.pos P) false (x i+w)
    change |(testActual P false (x i+w):ℝ)/2^40-
      Real.log (filterF (fieldAt rCoeffs) κ (x i+w))/lambda₂|≤err
    rw [filterF,filter_marginal]
    simpa [testIdeal,angle_eq,lg,err] using h

private theorem actual_low_accuracy (i : Fin n) (t : Option (Fin P)) :
    |actualLow i t-low P n i t/lambda₂|≤err := by
  cases t with
  | none => simp [actualLow,low,filterLow,starLog,err] <;> positivity
  | some w =>
    have h := testActual_accuracy P (NeZero.pos P) true w
    change |(testActual P true w:ℝ)/2^40-
      Real.log (filterG (fieldAt sCoeffs) κ w)/lambda₂|≤err
    rw [filterG,filter_marginal]
    simpa [testIdeal,angle_eq,lg,err] using h

private theorem field_bound_actual (a : List Int) (ha : coeffSize a≤364000000) (z : Fin P) :
    |fieldAt a z|≤lambda₂*(37/10) := by
  have h := waveExact_bound a (unitChar z.val P) (unitChar_norm _ _) ha
  rw [unitChar_eq_phaseRoot,wave_trig,angle_eq] at h
  rw [fieldAt,abs_mul,abs_of_pos lambda_pos]
  exact mul_le_mul_of_nonneg_left (h.trans (by norm_num)) lambda_pos.le

private theorem score_log_bound (w f : Fin P→ℝ) (hw : ∀ i,0≤w i)
    (hm : circleMean w=1) (C : ℝ) (h : ∀ i,|Real.log (f i)|≤C) :
    |Stage46.score w f|≤C := by
  have hp (i : Fin P) : w i*(-C)≤w i*Real.log (f i) ∧
      w i*Real.log (f i)≤w i*C :=
    ⟨mul_le_mul_of_nonneg_left (abs_le.mp (h i)).1 (hw i),
      mul_le_mul_of_nonneg_left (abs_le.mp (h i)).2 (hw i)⟩
  have l := Stage48.Entropy.avg_le (fun i=>(hp i).1)
  have u := Stage48.Entropy.avg_le (fun i=>(hp i).2)
  unfold Stage46.score
  unfold circleMean at l u hm ⊢
  rw [←sum_mul,mul_div_right_comm,hm,one_mul] at l u
  exact abs_le.mpr ⟨l,u⟩

private theorem score_range (z : Fin P) :
    0≤(Stage48.Reduction.scores z).D ∧ (Stage48.Reduction.scores z).D≤15 ∧
    -15≤(Stage48.Reduction.scores z).A ∧ -15≤(Stage48.Reduction.scores z).E ∧
    (Stage48.Reduction.scores z).A≤(Stage48.Reduction.scores z).D ∧
    (Stage48.Reduction.scores z).E≤(Stage48.Reduction.scores z).D := by
  let f := fieldAt (P:=P) rCoeffs
  let s := fieldAt (P:=P) sCoeffs
  let w := filterK f s z
  have hf : ∀ i, |f i|≤lambda₂*(37/10) := by
    intro i
    apply field_bound_actual
    simpa [rFrozen_eq] using frozen_coeff_sizes.1
  have hs : ∀ i, |s i|≤lambda₂*(37/10) := by
    intro i
    apply field_bound_actual
    simpa [sFrozen_eq] using frozen_coeff_sizes.2
  have hw : ∀ i, 0≤w i := fun i=>(exp_density_positive _ _).le
  have hm : circleMean w=1 := exp_density_mean _
  have hk (i : Fin P) : |f (z+i)+s i|≤lambda₂*(74/10) := by
    refine (abs_add_le _ _).trans ?_
    linarith only [hf (z+i),hs i]
  have hκ : 0≤κ := by norm_num [κ]
  have hr (i : Fin P) : |κ*f i|≤κ*(lambda₂*(37/10)) := by
    rw [abs_mul,abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left (hf i) hκ
  have ht (i : Fin P) : |κ*s i|≤κ*(lambda₂*(37/10)) := by
    rw [abs_mul,abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left (hs i) hκ
  have hd := score_log_bound w w hw hm (2*(lambda₂*(74/10)))
    (fun i=>exp_density_log_bound _ _ hk i)
  have ha := score_log_bound w (fun i=>filterF f κ (z+i)) hw hm
    (2*(κ*(lambda₂*(37/10)))) (fun i=>exp_density_log_bound _ _ hr (z+i))
  have he := score_log_bound w (filterG s κ) hw hm
    (2*(κ*(lambda₂*(37/10)))) (fun i=>exp_density_log_bound _ _ ht i)
  have ord := ordered z
  refine ⟨ord.1,?_,?_,?_,ord.2.1,ord.2.2⟩
  · change Stage46.score w w/lambda₂≤15
    apply (div_le_iff₀ lambda_pos).mpr
    linarith only [(abs_le.mp hd).2,lambda_pos]
  · change -15≤Stage46.score w (fun i=>filterF f κ (z+i))/lambda₂
    apply (le_div_iff₀ lambda_pos).mpr
    norm_num [κ] at ha ⊢
    linarith only [(abs_le.mp ha).1,lambda_pos]
  · change -15≤Stage46.score w (filterG s κ)/lambda₂
    apply (le_div_iff₀ lambda_pos).mpr
    norm_num [κ] at he ⊢
    linarith only [(abs_le.mp he).1,lambda_pos]

private def rawBlock (block : Fin n→Fin g) (x : Phase P n) (b : Fin g) (i : Fin 5) : Int :=
  ∑ j∈fibres block b,tiltInt (x j) i

private theorem block_average (block : Fin n→Fin g) (x : Phase P n) (b : Fin g) (i : Fin 5) :
    Stage48.Reduction.avg (fibres block b) (fun j=>(tiltInt (x j) i:ℝ)/2^40)=
      (rawBlock block x b i:ℝ)/(2^40*(blockSize block b:ℝ)) := by
  unfold Stage48.Reduction.avg rawBlock blockSize fibres
  push_cast
  rw [←sum_div,div_div]

/-- Exact integer rounding, not merely a one-sided tolerance. -/
private theorem up_integer (z m : Int) (hm : 0<m) :
    Stage48.Reduction.up ((z:ℝ)/(2^40*(m:ℝ)))=(blockUp z m:ℝ)/2^28 := by
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  obtain ⟨hl,hu⟩ := ceil_residual (z+m) (4096*m) (by omega)
  have l : (0:ℝ)≤(blockUp z m:ℝ)*(4096*(m:ℝ))-((z:ℝ)+(m:ℝ)) := by
    unfold blockUp
    exact_mod_cast hl
  have u : (blockUp z m:ℝ)*(4096*(m:ℝ))-((z:ℝ)+(m:ℝ))<4096*(m:ℝ) := by
    unfold blockUp
    exact_mod_cast hu
  have e : ((z:ℝ)/(2^40*(m:ℝ))+err)*2^28=((z:ℝ)+(m:ℝ))/(4096*(m:ℝ)) := by
    unfold err
    field_simp [mp.ne'] <;> ring
  unfold Stage48.Reduction.up
  rw [e]
  have h : ⌈((z:ℝ)+(m:ℝ))/(4096*(m:ℝ))⌉=blockUp z m := by
    apply Int.ceil_eq_iff.mpr
    constructor
    · apply (lt_div_iff₀ (by positivity)).mpr
      linarith only [u]
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith only [l]
  rw [h]

private theorem down_integer (z m : Int) (hm : 0<m) :
    down ((z:ℝ)/(2^40*(m:ℝ)))=(blockDown z m:ℝ)/2^28 := by
  have e : blockDown z m = -blockUp (-z) m := by
    unfold blockDown blockUp ceil
    rw [show z-m= -(-z+m) by ring,neg_neg]
  unfold down
  rw [←neg_div,←Int.cast_neg,up_integer (-z) m hm,e,Int.cast_neg,neg_div]

private theorem actual_block_code (block : Fin n→Fin g) (x : Phase P n) (b : Fin g)
    (hb : 0<blockSize block b) :
    let d := blockUp (rawBlock block x b 0) (blockSize block b)
    let a := blockDown (rawBlock block x b 1) (blockSize block b)
    let e := blockDown (rawBlock block x b 2) (blockSize block b)
    0≤d ∧ d≤(extent:Int) ∧ -(extent:Int)≤a ∧ a≤d ∧ -(extent:Int)≤e ∧ e≤d := by
  let I := fibres block b
  let D := Stage48.Reduction.avg I (fun i=>(Stage48.Reduction.scores (x i)).D)
  let A := Stage48.Reduction.avg I (fun i=>(Stage48.Reduction.scores (x i)).A)
  let E := Stage48.Reduction.avg I (fun i=>(Stage48.Reduction.scores (x i)).E)
  have hI : 0<(I.card:ℝ) := by exact_mod_cast hb
  have mono (f h : Fin n→ℝ) (hh : ∀ i,f i≤h i) : Stage48.Reduction.avg I f≤Stage48.Reduction.avg I h :=
    div_le_div_of_nonneg_right (sum_le_sum (fun i _=>hh i)) hI.le
  have con (t : ℝ) : Stage48.Reduction.avg I (fun _=>t)=t := by
    unfold Stage48.Reduction.avg
    rw [sum_const,nsmul_eq_mul,mul_div_right_comm,div_self hI.ne',one_mul]
  have hD : 0≤D := by
    rw [←con 0]
    exact mono _ _ (fun i=>(score_range (x i)).1)
  have hD' : D≤15 := by
    rw [←con 15]
    exact mono _ _ (fun i=>(score_range (x i)).2.1)
  have hA : -15≤A := by
    rw [←con (-15)]
    exact mono _ _ (fun i=>(score_range (x i)).2.2.1)
  have hE : -15≤E := by
    rw [←con (-15)]
    exact mono _ _ (fun i=>(score_range (x i)).2.2.2.1)
  have hAD : A≤D := mono _ _ (fun i=>(score_range (x i)).2.2.2.2.1)
  have hED : E≤D := mono _ _ (fun i=>(score_range (x i)).2.2.2.2.2)
  have hd := avg_err I (fun i=>(Stage48.Reduction.scores (x i)).D)
    (fun i=>(tiltActual (x i)).D) (fun i=>(actual_grid_eval (x i)).1)
  have ha := avg_err I (fun i=>(Stage48.Reduction.scores (x i)).A)
    (fun i=>(tiltActual (x i)).A) (fun i=>(actual_grid_eval (x i)).2.1)
  have he := avg_err I (fun i=>(Stage48.Reduction.scores (x i)).E)
    (fun i=>(tiltActual (x i)).E) (fun i=>(actual_grid_eval (x i)).2.2)
  change |Stage48.Reduction.avg (fibres block b) (fun i=>(tiltInt (x i) 0:ℝ)/2^40)-D|≤err at hd
  change |Stage48.Reduction.avg (fibres block b) (fun i=>(tiltInt (x i) 1:ℝ)/2^40)-A|≤err at ha
  change |Stage48.Reduction.avg (fibres block b) (fun i=>(tiltInt (x i) 2:ℝ)/2^40)-E|≤err at he
  rw [block_average] at hd ha he
  push_cast
  exact rounded_code _ _ _ _ (by exact_mod_cast hb) D A E hD hD' hA hE hAD hED hd ha he

/-- Concrete code produced by the three integer sums, with the frozen
bias in the A and E fields. -/
def roundedMenu (block : Fin n→Fin g) (hb : ∀ b,0<blockSize block b)
    (x : Phase P n) : PatternMenu g := fun b=> by
  let d := blockUp (rawBlock block x b 0) (blockSize block b)
  let a := blockDown (rawBlock block x b 1) (blockSize block b)
  let e := blockDown (rawBlock block x b 2) (blockSize block b)
  have h := actual_block_code block x b (hb b)
  change 0≤d ∧ d≤(extent:Int) ∧ -(extent:Int)≤a ∧ a≤d ∧ -(extent:Int)≤e ∧ e≤d at h
  refine ⟨(⟨d.toNat,by omega⟩,⟨(a+extent).toNat,by omega⟩,⟨(e+extent).toNat,by omega⟩),?_⟩
  change (a+extent).toNat≤d.toNat+extent ∧ (e+extent).toNat≤d.toNat+extent
  omega

private theorem roundedMenu_fields (block : Fin n→Fin g) (hb : ∀ b,0<blockSize block b)
    (x : Phase P n) (b : Fin g) :
    let p := roundedMenu block hb x
    blockD p b=blockUp (rawBlock block x b 0) (blockSize block b) ∧
    blockScore p false b=blockDown (rawBlock block x b 1) (blockSize block b) ∧
    blockScore p true b=blockDown (rawBlock block x b 2) (blockSize block b) := by
  have h := actual_block_code block x b (hb b)
  let d := blockUp (rawBlock block x b 0) (blockSize block b)
  let a := blockDown (rawBlock block x b 1) (blockSize block b)
  let e := blockDown (rawBlock block x b 2) (blockSize block b)
  change 0≤d ∧ d≤(extent:Int) ∧ -(extent:Int)≤a ∧ a≤d ∧ -(extent:Int)≤e ∧ e≤d at h
  change (d.toNat:Int)=d ∧ ((a+extent).toNat:Int)-extent=a ∧ ((e+extent).toNat:Int)-extent=e
  omega

private theorem rounded_shape (block : Fin n→Fin g) (hb : ∀ b,0<blockSize block b)
    (x : Phase P n) (b : Fin g) :
    let pat := roundedMenu block hb x
    shape (fibres block b) (fun i=>tiltActual (x i))=
      ⟨(blockD pat b:ℝ)/2^28,(blockScore pat false b:ℝ)/2^28,(blockScore pat true b:ℝ)/2^28⟩ := by
  obtain ⟨hd,ha,he⟩ := roundedMenu_fields block hb x b
  unfold shape
  congr 1
  · change Stage48.Reduction.up (Stage48.Reduction.avg (fibres block b) (fun i=>(tiltInt (x i) 0:ℝ)/2^40))=_
    rw [block_average,hd]
    simpa only [Int.cast_natCast] using (up_integer (rawBlock block x b 0) (blockSize block b : Int) (by exact_mod_cast hb b))
  · change down (Stage48.Reduction.avg (fibres block b) (fun i=>(tiltInt (x i) 1:ℝ)/2^40))=_
    rw [block_average,ha]
    simpa only [Int.cast_natCast] using (down_integer (rawBlock block x b 1) (blockSize block b : Int) (by exact_mod_cast hb b))
  · change down (Stage48.Reduction.avg (fibres block b) (fun i=>(tiltInt (x i) 2:ℝ)/2^40))=_
    rw [block_average,he]
    simpa only [Int.cast_natCast] using (down_integer (rawBlock block x b 2) (blockSize block b : Int) (by exact_mod_cast hb b))

/-- The historical Pattern is the weighted mean of the concrete code,
not an injective code for the entire block tuple. -/
def aggregatePattern (block : Fin n→Fin g) (pat : PatternMenu g) : Pattern :=
  ⟨(totalD block pat:ℝ)/(2^28*(n:ℝ)),(totalA block pat:ℝ)/(2^28*(n:ℝ)),
    (totalE block pat:ℝ)/(2^28*(n:ℝ))⟩

private theorem aggregate_assignment (block : Fin n→Fin g) (hb : ∀ b,0<blockSize block b)
    (x : Phase P n) :
    aggregatePattern block (roundedMenu block hb x)=pattern block (fun i=>tiltActual (x i)) := by
  let p := roundedMenu block hb x
  have h (b : Fin g) := rounded_shape block hb x b
  have sumBlock (F : Fin g→ℝ) : (∑ i : Fin n,F (block i))=∑ b,(blockSize block b:ℝ)*F b := by
    rw [←sum_fiberwise univ block (fun i=>F (block i))]
    apply sum_congr rfl
    intro b _
    have e : ∑ i∈fibres block b,F (block i)=∑ _i∈fibres block b,F b := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    rw [show (univ.filter (fun i=>block i=b))=fibres block b by rfl,e,sum_const,nsmul_eq_mul]
    rfl
  have hD (b : Fin g) : Stage48.Reduction.up (Stage48.Reduction.avg (fibres block b) (fun i=>(tiltActual (x i)).D))=
      (blockD p b:ℝ)/2^28 := congrArg Pattern.D (h b)
  have hA (b : Fin g) : down (Stage48.Reduction.avg (fibres block b) (fun i=>(tiltActual (x i)).A))=
      (blockScore p false b:ℝ)/2^28 := congrArg Pattern.A (h b)
  have hE (b : Fin g) : down (Stage48.Reduction.avg (fibres block b) (fun i=>(tiltActual (x i)).E))=
      (blockScore p true b:ℝ)/2^28 := congrArg Pattern.E (h b)
  have finish (v : Fin g→Int) : (∑ i : Fin n,(v (block i):ℝ)/2^28)/(n:ℝ)=
      ((∑ b,(blockSize block b:Int)*v b:Int):ℝ)/(2^28*(n:ℝ)) := by
    rw [sumBlock (fun b => (v b:ℝ)/2^28)]
    push_cast
    simp_rw [←mul_div_assoc]
    rw [←sum_div,div_div]
  unfold aggregatePattern pattern
  simp_rw [hD,hA,hE]
  congr 1
  · exact (finish (blockD p)).symm
  · exact (finish (blockScore p false)).symm
  · exact (finish (blockScore p true)).symm

private theorem aggregate_rate (hn : 0<n) (block : Fin n→Fin g) (pat : PatternMenu g) :
    Stage48.Retune.rate true (aggregatePattern block pat)=rawRate block pat := by
  let d := (totalD block pat:ℝ)
  let a := (totalA block pat:ℝ)
  let e := (totalE block pat:ℝ)
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have hW : (aggregatePattern block pat).W=(2*d-a-e)/(2^28*(n:ℝ)) := by
    unfold aggregatePattern Pattern.W
    dsimp [d,a,e]
    ring
  have cmp : Stage48.Retune.pivot true < (aggregatePattern block pat).W ↔
      (4585300000:Int)*2^28*n<10000000000*(2*totalD block pat-totalA block pat-totalE block pat) := by
    rw [hW]
    unfold Stage48.Retune.pivot Stage48.Retune.time Stage48.Retune.size
    simp only [if_true]
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<2^28*(n:ℝ))]
    constructor
    · intro h
      have hh : (4585300000:ℝ)*2^28*(n:ℝ)<10000000000*(2*d-a-e) := by linarith only [h]
      dsimp [d,a,e] at hh
      exact_mod_cast hh
    · intro h
      have hh : (4585300000:ℝ)*2^28*(n:ℝ)<10000000000*(2*d-a-e) := by
        dsimp [d,a,e]
        exact_mod_cast h
      linarith only [hh]
  unfold Stage48.Retune.rate rawRate rawActivation
  dsimp only
  by_cases h : Stage48.Retune.pivot true < (aggregatePattern block pat).W
  · rw [if_pos h,if_neg (not_le.mpr (cmp.mp h)),hW]
    push_cast
    unfold Stage48.Retune.pivot Stage48.Retune.time Stage48.Retune.size
    simp only [if_true]
    have hne : 2*d-a-e≠0 := by
      intro hz
      have hh : (4585300000:ℝ)*2^28*(n:ℝ)<10000000000*(2*d-a-e) := by
        dsimp [d,a,e]
        exact_mod_cast (cmp.mp h)
      rw [hz,mul_zero] at hh
      linarith only [hh,show 0<(4585300000:ℝ)*2^28*(n:ℝ) by positivity]
    change (2*(487148/1000000:ℝ)-515766/1000000)/((2*d-a-e)/(2^28*(n:ℝ)))=_
    dsimp [d,a,e] at hne ⊢
    have hn' : (totalD block pat:ℝ)*2-(totalA block pat:ℝ)-(totalE block pat:ℝ)≠0 := by
      convert hne using 1 <;> ring
    field_simp [hne,hn',npos.ne'] <;> ring
  · rw [if_neg h,if_pos (le_of_not_gt (fun hh=>h (cmp.mpr hh)))]
    norm_num

private theorem ceil_match_normalizer (hn : 0<n) (block : Fin n→Fin g) (pat : PatternMenu g) :
    Stage48.Retune.ceiling true (aggregatePattern block pat) n=
      bitsWeight ((515766/1000000:ℝ)*n-
        rawRate block pat*((totalA block pat:ℝ)+(totalE block pat:ℝ)-(totalD block pat:ℝ))/2^28+
        18*(n:ℝ)/100000000) := by
  unfold Stage48.Retune.ceiling
  rw [aggregate_rate hn]
  unfold Stage48.Retune.size Pattern.U aggregatePattern unitWeight bitsWeight lambda₂ eps
  simp only [if_true]
  congr 1
  have nz : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [nz] <;> ring

private theorem rows_positive (block : Fin n→Fin g) (pat : PatternMenu g) (b : Fin g) :
    0<exactRows block pat b := by unfold exactRows <;> positivity

/-- Extend one row choice to the other blocks by a harmless fixed row.
Only the chosen block is evaluated; the padding never enters its sum. -/
private def rowAt {R : Fin g→ℕ} (hR : ∀ b,0<R b) (b : Fin g) (r : Fin (R b)) : RowTuple R :=
  fun j=>if e : j=b then e.symm ▸ r else ⟨0,hR j⟩

private theorem rowAt_self {R : Fin g→ℕ} (hR : ∀ b,0<R b) (b : Fin g) (r : Fin (R b)) :
    rowAt hR b r b=r := by simp [rowAt]

private def blockPassing {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B digit : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g) (lo : Bool)
    (seed : WholeSeed P D R block) (row : RowTuple R) (b : Fin g) : Prop :=
  let z := ∑ i∈fibres block b,slotActual a B digit c lo seed row i
  z*10000000000*D*2^28≥(2^40:Int)*blockSize block b*
    (10000000000*a*blockScore pat lo b-300*D*2^28)

private def bankPass {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hR : ∀ b,0<R b) (a B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (lo : Bool) (seed : WholeSeed P D R block) : Pass g :=
  fun digit b => (range (R b)).filter (fun r =>
    ∃ hr : r<R b, blockPassing a B digit c pat lo seed (rowAt hR b ⟨r,hr⟩) b)

private theorem bankPass_mem {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hR : ∀ b,0<R b) (a B digit : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (lo : Bool) (seed : WholeSeed P D R block) (row : RowTuple R) (b : Fin g) :
    (row b).val∈bankPass hR a B c pat lo seed digit b ↔
      blockPassing a B digit c pat lo seed row b := by
  have es : (∑ i∈fibres block b,slotActual a B digit c lo seed (rowAt hR b (row b)) i)=
      ∑ i∈fibres block b,slotActual a B digit c lo seed row i := by
    apply sum_congr rfl
    intro i hi
    have eq : block i=b := (mem_filter.mp hi).2
    have hr : rowAt hR b (row b) (block i)=row (block i) := by rw [eq,rowAt_self]
    unfold slotActual tokenAt
    rw [hr]
  have eq : blockPassing a B digit c pat lo seed (rowAt hR b (row b)) b=
      blockPassing a B digit c pat lo seed row b := by unfold blockPassing; rw [es]
  simp only [bankPass,mem_filter,mem_range]
  constructor
  · rintro ⟨_,hr,hp⟩
    exact eq.mp hp
  · intro hp
    exact ⟨(row b).isLt,(row b).isLt,eq.mpr hp⟩

private theorem bankPass_lt {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hR : ∀ b,0<R b) (a B digit : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (lo : Bool) (seed : WholeSeed P D R block) (b : Fin g) {r : ℕ}
    (hr : r∈bankPass hR a B c pat lo seed digit b) : r<R b :=
  mem_range.mp (mem_filter.mp hr).1

private theorem passing_iff_pi {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hR : ∀ b,0<R b) (a B digit : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (lo : Bool) (seed : WholeSeed P D R block) (row : RowTuple R) :
    (fun b=>(row b).val)∈Fintype.piFinset (bankPass hR a B c pat lo seed digit) ↔
      passing a B digit c pat lo seed row := by
  rw [Fintype.mem_piFinset]
  simp_rw [bankPass_mem]
  rfl

private theorem emitted_card {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hR : ∀ b,0<R b) (a N B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (lo : Bool) (seed : WholeSeed P D R block) :
    emitted N (bankPass hR a B c pat lo seed)=
      ∑ v : Fin N×RowTuple R, if passing a B v.1.val c pat lo seed v.2 then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  unfold emitted
  rw [←Fin.sum_univ_eq_sum_range (n:=N) (fun d=>∏ b,(bankPass hR a B c pat lo seed d b).card)]
  apply sum_congr rfl
  intro d _
  rw [←Fintype.card_piFinset]
  let S : Finset (RowTuple R) := univ.filter (passing a B d.val c pat lo seed)
  have eq : S.card=∑ row : RowTuple R, if passing a B d.val c pat lo seed row then 1 else 0 := by
    rw [Finset.card_eq_sum_ones]
    simp only [S,Finset.sum_filter]
  rw [←eq]
  symm
  apply card_bij (fun row _ => fun b=>(row b).val)
  · intro row hr
    exact (passing_iff_pi hR a B d.val c pat lo seed row).mpr (mem_filter.mp hr).2
  · intro r _ s _ h
    funext b
    exact Fin.ext (congrFun h b)
  · intro v hv
    have hmem := Fintype.mem_piFinset.mp hv
    let row : RowTuple R := fun b=>⟨v b,bankPass_lt hR a B d.val c pat lo seed b (hmem b)⟩
    exact ⟨row,mem_filter.mpr ⟨mem_univ _,(passing_iff_pi hR a B d.val c pat lo seed row).mp hv⟩,rfl⟩

private theorem joined_card {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hR : ∀ b,0<R b) (a H B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (seed : WholeSeed P D R block) :
    (joined P H B (bankPass hR a B c pat false seed) (bankPass hR a B c pat true seed)).indices.card=
      matchCount a H B c pat seed := by
  let S : Finset (Fin H×Fin B×RowTuple R) := univ.filter (fun v=>
    passing a B v.1.val c pat false seed v.2.2 ∧ passing a B v.2.1.val c pat true seed v.2.2)
  have eq : S.card=matchCount a H B c pat seed := by
    rw [Finset.card_eq_sum_ones]
    simp only [S,matchCount,Finset.sum_filter]
  rw [←eq]
  symm
  apply card_bij (fun v _ => ((v.1.val,v.2.1.val),fun b=>(v.2.2 b).val))
  · intro v hv
    have h := (mem_filter.mp hv).2
    have hh := Fintype.mem_piFinset.mp ((passing_iff_pi hR a B v.1.val c pat false seed v.2.2).mpr h.1)
    have hl := Fintype.mem_piFinset.mp ((passing_iff_pi hR a B v.2.1.val c pat true seed v.2.2).mpr h.2)
    apply (mem_joined _ _ _ _ _ _).mpr
    exact ⟨⟨v.1.isLt,v.2.1.isLt⟩,Fintype.mem_piFinset.mpr (fun b=>mem_inter.mpr ⟨hh b,hl b⟩)⟩
  · intro v _ w _ e
    apply Prod.ext
    · exact Fin.ext (congrArg (fun z : MatchIndex g=>z.1.1) e)
    · apply Prod.ext
      · exact Fin.ext (congrArg (fun z : MatchIndex g=>z.1.2) e)
      · funext b
        exact Fin.ext (congrArg (fun z : MatchIndex g=>z.2 b) e)
  · intro v hv
    obtain ⟨hd,ht⟩ := (mem_joined _ _ _ _ _ _).mp hv
    have hm (b : Fin g) := mem_inter.mp (Fintype.mem_piFinset.mp ht b)
    let row : RowTuple R := fun b=>⟨v.2 b,bankPass_lt hR a B v.1.1 c pat false seed b (hm b).1⟩
    let z : Fin H×Fin B×RowTuple R := (⟨v.1.1,hd.1⟩,⟨v.1.2,hd.2⟩,row)
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · exact ⟨(passing_iff_pi hR a B v.1.1 c pat false seed row).mp
        (Fintype.mem_piFinset.mpr (fun b=>(hm b).1)),
        (passing_iff_pi hR a B v.1.2 c pat true seed row).mp
        (Fintype.mem_piFinset.mpr (fun b=>(hm b).2))⟩
    · cases v; rfl

/-- All patterns' complete banks. Every inactive slot still has its
second (residue) coordinate. No valid-frequency restriction. -/
abbrev PatternBank (P : ℕ) (block : Fin n→Fin g) (pat : PatternMenu g) :=
  ∀ i : Fin n, Fin (exactRows block pat (block i)) → TableToken (activationDen block pat) P

abbrev FullBank (P : ℕ) {J : ℕ} (block : Fin n→Fin g) (menu : Fin J≃PatternMenu g) :=
  ∀ j : Fin J, PatternBank P block (menu j)

private def bankEnumeration {J : ℕ} (block : Fin n→Fin g) (menu : Fin J≃PatternMenu g) :
    Fin (Fintype.card (FullBank P block menu))≃FullBank P block menu := (Fintype.equivFin _).symm

private def combineSeed (block : Fin n→Fin g) (pat : PatternMenu g)
    (x : Phase P n) (bank : PatternBank P block pat) :
    WholeSeed P (activationDen block pat) (exactRows block pat) block :=
  fun i=>(x i,bank i)

private def seedEquiv (block : Fin n→Fin g) (pat : PatternMenu g) :
    (Phase P n×PatternBank P block pat)≃
      WholeSeed P (activationDen block pat) (exactRows block pat) block where
  toFun z := combineSeed block pat z.1 z.2
  invFun z := (fun i=>(z i).1,fun i=>(z i).2)
  left_inv z := by cases z; rfl
  right_inv z := by funext i; exact Prod.eta _

/-- Actual Grid constructor. The menu equivalence names the integer
codes in the fixed enumeration order. Its aggregate real Pattern
need not be injective. All fields use the same bank and phase. -/
def actualGrid {J : ℕ} (block : Fin n→Fin g) (hb : ∀ b,0<blockSize block b)
    (menu : Fin J≃PatternMenu g) (c : Fin n→ℕ) :
    Grid P g (Fintype.card (FullBank P block menu)) c (fun j=>aggregatePattern block (menu j)) where
  H j := exactHeight P (digitWidth block (menu j))
  B j := digitWidth block (menu j)
  block := block
  hi u x j := bankPass (rows_positive block (menu j)) (activationNum block (menu j))
    (digitWidth block (menu j)) (fun i=>(c i:Fin P)) (menu j) false
    (combineSeed block (menu j) x (bankEnumeration block menu u j))
  lo u x j := bankPass (rows_positive block (menu j)) (activationNum block (menu j))
    (digitWidth block (menu j)) (fun i=>(c i:Fin P)) (menu j) true
    (combineSeed block (menu j) x (bankEnumeration block menu u j))
  f x k := menu.symm (roundedMenu block hb (vector c x k))
  t x k i := tiltActual (vector c x k i)
  hb j := by unfold digitWidth <;> positivity
  hp j := (height_bounds P (digitWidth block (menu j)) (by unfold digitWidth; positivity)).1
  assign x k := by simp only [Equiv.apply_symm_apply]; exact aggregate_assignment block hb (vector c x k)
  eval x k i := actual_grid_eval (vector c x k i)

private theorem fullBank_nonempty {J : ℕ} (hn : 0<n) (block : Fin n→Fin g)
    (menu : Fin J≃PatternMenu g) : Nonempty (FullBank P block menu) :=
  ⟨fun j i r => (⟨0,(activation_natural hn block (menu j)).1⟩,⟨0,NeZero.pos P⟩)⟩

private theorem bank_read {J : ℕ} (hn : 0<n) (block : Fin n→Fin g)
    (menu : Fin J≃PatternMenu g) (j : Fin J) (f : PatternBank P block (menu j)→ℝ) :
    finiteMean (fun z : FullBank P block menu=>f (z j))=finiteMean f := by
  let e := Equiv.piSplitAt j (fun i : Fin J=>PatternBank P block (menu i))
  letI : ∀ i : {i : Fin J // i≠j}, Nonempty (PatternBank P block (menu i.val)) :=
    fun i=>⟨fun k r=>(⟨0,(activation_natural hn block (menu i.val)).1⟩,⟨0,NeZero.pos P⟩)⟩
  have h := finiteMean_equiv e (fun z : PatternBank P block (menu j) ×
      (∀ i : {i : Fin J // i≠j},PatternBank P block (menu i.val))=>f z.1)
  change finiteMean (fun z : FullBank P block menu=>f (z j))=_ at h
  rw [h,finiteMean_pair]
  simp only [finiteMean_const]

private theorem grid_pair_mean {J : ℕ} (hn : 0<n) (block : Fin n→Fin g)
    (menu : Fin J≃PatternMenu g) (j : Fin J)
    (f : WholeSeed P (activationDen block (menu j)) (exactRows block (menu j)) block→ℝ) :
    finiteMean (fun u : Fin (Fintype.card (FullBank P block menu))=>finiteMean (fun x : Phase P n=>
      f (combineSeed block (menu j) x (bankEnumeration block menu u j))))=finiteMean f := by
  have e := finiteMean_equiv (bankEnumeration (P:=P) block menu)
    (fun bank : FullBank P block menu=>finiteMean (fun x : Phase P n=>f (combineSeed block (menu j) x (bank j))))
  rw [e,finiteMean_swap]
  have h (x : Phase P n) := bank_read hn block menu j (fun bank => f (combineSeed block (menu j) x bank))
  simp_rw [h]
  exact (finiteMean_pair (fun v : Phase P n × PatternBank P block (menu j) =>
    f (combineSeed block (menu j) v.1 v.2))).symm.trans
    (finiteMean_equiv (seedEquiv block (menu j)) f)

private theorem mean_three_div {G : Type*} [Fintype G] (f g h : G→ℝ) (C L : ℝ) :
    finiteMean (fun z=>f z/C+g z/C+h z/L)=finiteMean f/C+finiteMean g/C+finiteMean h/L := by
  unfold finiteMean
  simp only [sum_add_distrib,←sum_div,add_div]
  ring

/-- The precise counts field of the historical Tables contract, for the
actual Grid. This still needs kernel verification at the pinned toolchain. -/
theorem actual_grid_counts {J : ℕ} (hn : 0<n)
    (hp : (P:ℝ)≤bitsWeight ((515766/1000000:ℝ)*n+1))
    (block : Fin n→Fin g) (hb : ∀ b,0<blockSize block b)
    (menu : Fin J≃PatternMenu g) (c : Fin n→ℕ) (j : Fin J) :
    let U := Fintype.card (FullBank P block menu)
    letI : NeZero U := ⟨by
      letI := fullBank_nonempty (P:=P) hn block menu
      exact Fintype.card_ne_zero⟩
    (Grid.pairLaw P n U).ev (fun z=>(actualGrid block hb menu c).load j z.1 z.2)≤3*Grid.ratio n g := by
  dsimp only
  let U := Fintype.card (FullBank P block menu)
  letI : Nonempty (FullBank P block menu) := fullBank_nonempty (P:=P) hn block menu
  letI : NeZero U := ⟨Fintype.card_ne_zero⟩
  let pat := menu j
  let R := exactRows block pat
  let D := activationDen block pat
  let a := activationNum block pat
  let B := digitWidth block pat
  let H := exactHeight P B
  let C := Stage50.Shared.cap n
  let L := Stage48.Retune.ceiling true (aggregatePattern block pat) n
  let v := fun i : Fin n=>(c i:Fin P)
  let f := fun seed : WholeSeed P D R block=> (highCount a H B v pat seed:ℝ)/C+
    (lowCount a B v pat seed:ℝ)/C+(matchCount a H B v pat seed:ℝ)/L
  have point (u : Fin U) (x : Phase P n) : (actualGrid block hb menu c).load j u x=
      f (combineSeed block pat x (bankEnumeration block menu u j)) := by
    unfold Grid.load actualGrid
    dsimp only
    rw [emitted_card,emitted_card,joined_card]
    rfl
  have eIntegral :
      (Grid.pairLaw P n U).ev (fun z => (actualGrid block hb menu c).load j z.1 z.2) =
        finiteMean (fun u : Fin U => finiteMean (fun x : Phase P n =>
          (actualGrid block hb menu c).load j u x)) :=
    Grid.integral (P:=P) (n:=n) (U:=U)
      (fun u x => (actualGrid block hb menu c).load j u x)
  refine eIntegral.le.trans ?_
  simp only [point]
  rw [grid_pair_mean hn block menu j f]
  unfold f
  rw [mean_three_div]
  obtain ⟨hH,hB,hM⟩ := actual_normalized_counts hn hp block pat v
  have eC : C=bitsWeight ((487148/1000000:ℝ)*n+20*(n:ℝ)/100000000) := by
    unfold C Stage50.Shared.cap Stage48.Retune.time unitWeight bitsWeight lambda₂ eps
    simp only [if_true]
    congr 1
    ring
  have eL := ceil_match_normalizer hn block pat
  change L=_ at eL
  rw [eC,eL]
  have eK : Grid.ratio n g=bitsWeight (-6*(n:ℝ)/100000000+g+3) := rfl
  rw [eK]
  linarith only [hH,hB,hM]


-- The full bank is only reindexed below. Inactive residue coordinates and
-- all other blocks and patterns remain in its uniform law.
private def BlockBank (P : ℕ) (block : Fin n→Fin g) (pat : PatternMenu g) (b : Fin g) :=
  Fin (exactRows block pat b) → (↑(fibres block b) → TableToken (activationDen block pat) P)

private instance blockBankFintype (block : Fin n→Fin g) (pat : PatternMenu g) (b : Fin g) :
    Fintype (BlockBank P block pat b) := by unfold BlockBank; infer_instance

private def blocksEquiv (block : Fin n→Fin g) (pat : PatternMenu g) :
    PatternBank P block pat ≃ (∀ b,BlockBank P block pat b) where
  toFun z b r i := z i.val (cast (congrArg (fun b=>Fin (exactRows block pat b))
    ((mem_filter.mp i.property).2).symm) r)
  invFun z i r := z (block i) r ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  left_inv z := by funext i r; rfl
  right_inv z := by
    funext b r i
    obtain ⟨i,hi⟩ := i
    have e : block i=b := (mem_filter.mp hi).2
    subst b
    rfl

private theorem block_read (hn : 0<n) (block : Fin n→Fin g) (pat : PatternMenu g)
    (b : Fin g) (f : BlockBank P block pat b→ℝ) :
    finiteMean (fun z : PatternBank P block pat=>f (blocksEquiv block pat z b))=finiteMean f := by
  rw [finiteMean_equiv (blocksEquiv (P:=P) block pat) (fun z : ∀ b, BlockBank P block pat b => f (z b))]
  let e := Equiv.piSplitAt b (fun i : Fin g=>BlockBank P block pat i)
  letI : ∀ i : {i : Fin g // i≠b}, Nonempty (BlockBank P block pat i.val) :=
    fun i=>⟨fun _ _=>(⟨0,(activation_natural hn block pat).1⟩,⟨0,NeZero.pos P⟩)⟩
  have h := finiteMean_equiv e (fun z : BlockBank P block pat b ×
    (∀ i : {i : Fin g // i≠b},BlockBank P block pat i.val)=>f z.1)
  change finiteMean (fun z : ∀ i,BlockBank P block pat i=>f (z b))=_ at h
  rw [h,finiteMean_pair]
  simp only [finiteMean_const]

private def listIndex (I : Finset (Fin n)) : Fin I.toList.length ≃ ↑I :=
  Equiv.ofBijective (fun j=>⟨I.toList.get j,mem_toList.mp (List.get_mem _ _)⟩) (by
    constructor
    · intro i j h
      exact (Finset.nodup_toList I).get_inj_iff.mp (congrArg Subtype.val h)
    · intro i
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (mem_toList.mpr i.property)
      exact ⟨⟨j,hj⟩,Subtype.ext he⟩)

private def projectToken {D : ℕ} (a : ℕ) (z : Fin P) (t : TableToken D P) : Option (Fin P) :=
  if t.1.val<a then some (z-t.2) else none

private theorem projectToken_mean {D : ℕ} (a : ℕ) (hd : 0<D) (z : Fin P)
    (f : Option (Fin P)→ℝ) :
    finiteMean (fun t : TableToken D P=>f (projectToken a z t))=(Labels.token a hd z).ev f := by
  rw [finiteMean_pair]
  unfold Labels.token
  simp only [Law.bind,Law.certain,Stage50.Shared.mean]
  unfold finiteMean circleMean projectToken Law.uniform
  simp only [Fintype.card_fin,card_range]
  rw [Fin.sum_univ_eq_sum_range (n:=D) (fun j=>
    (∑ y : Fin P,f (if j<a then some (z-y) else none))/(P:ℝ))]

private def projectedRecord {D : ℕ} (a : ℕ) (z : Phase P n) (I : List (Fin n))
    (t : Fin I.length→TableToken D P) : Labels.Record P :=
  List.ofFn (fun j=>projectToken a (z (I.get j)) (t j))

private theorem projectedRecord_mean {D : ℕ} (a : ℕ) (hd : 0<D) (z : Phase P n)
    (I : List (Fin n)) (f : Labels.Record P→ℝ) :
    finiteMean (fun t : Fin I.length→TableToken D P=>f (projectedRecord a z I t))=
      (Labels.row a hd z I).ev f := by
  letI : Nonempty (TableToken D P) := ⟨(⟨0,hd⟩,⟨0,NeZero.pos P⟩)⟩
  induction I generalizing f with
  | nil =>
    have e : ∀ t : Fin ([] : List (Fin n)).length→TableToken D P,
        projectedRecord a z [] t=[] := by intro t; simp [projectedRecord]
    simp only [e,Labels.row,Law.certain]
    exact finiteMean_const _
  | cons i I ih =>
    let e := Fin.consEquiv (n:=I.length) (fun _=>TableToken D P)
    change finiteMean (fun t : Fin (I.length+1) → TableToken D P => f (projectedRecord a z (i::I) t)) = _
    rw [←finiteMean_equiv e (fun t : Fin (I.length+1) → TableToken D P => f (projectedRecord a z (i::I) t)),finiteMean_pair]
    have e' (t : TableToken D P) (v : Fin I.length→TableToken D P) :
        projectedRecord a z (i::I) (e (t,v))=projectToken a (z i) t::projectedRecord a z I v := by
      simp [projectedRecord,List.ofFn_succ,e,Fin.consEquiv,Fin.cons_zero,Fin.cons_succ]
    simp_rw [e']
    have h (t : TableToken D P) := ih (fun v => f (projectToken a (z i) t :: v))
    simp_rw [h]
    rw [projectToken_mean a hd (z i)
      (fun w => (Labels.row a hd z I).ev (fun v => f (w::v)))] <;> rfl

private theorem projectedBank_mean {D : ℕ} (a : ℕ) (hd : 0<D) (z : Phase P n)
    (I : List (Fin n)) (N : ℕ) (f : List (Labels.Record P)→ℝ) :
    finiteMean (fun t : Fin N→(Fin I.length→TableToken D P)=>
      f (List.ofFn (fun j=>projectedRecord a z I (t j))))=
      (Labels.bank (Labels.row a hd z I) N).ev f := by
  induction N generalizing f with
  | zero => simp only [List.ofFn_zero,Labels.bank,Law.certain]; exact finiteMean_const _
  | succ N ih =>
    let e := Fin.consEquiv (n:=N) (fun _=>Fin I.length→TableToken D P)
    rw [←finiteMean_equiv e (fun t=>f (List.ofFn (fun j=>projectedRecord a z I (t j)))),finiteMean_pair]
    have e' (t : Fin I.length→TableToken D P) (v : Fin N→(Fin I.length→TableToken D P)) :
        List.ofFn (fun j=>projectedRecord a z I ((e (t,v)) j))=
        projectedRecord a z I t::List.ofFn (fun j=>projectedRecord a z I (v j)) := by
      simp [List.ofFn_succ,e,Fin.consEquiv,Fin.cons_zero,Fin.cons_succ]
    simp_rw [e']
    have h (t : Fin I.length → TableToken D P) := ih (fun v => f (projectedRecord a z I t :: v))
    simp_rw [h]
    rw [projectedRecord_mean a hd z I
      (fun w => (Labels.bank (Labels.row a hd z I) N).ev (fun v => f (w::v)))] <;> rfl

private theorem projectedRecord_mem {D : ℕ} (a : ℕ) (z : Phase P n)
    (I : List (Fin n)) (t : Fin I.length→TableToken D P) :
    projectedRecord a z I t∈wholeTables (fun _ : Fin n=>filterMenu) I := by
  induction I with
  | nil => simp [projectedRecord,wholeTables]
  | cons i I ih =>
    rw [show projectedRecord a z (i::I) t=projectToken a (z i) (t 0)::
      projectedRecord a z I (fun j=>t j.succ) by simp [projectedRecord,List.ofFn_succ]]
    apply (mem_whole_cons _ _ _ _ _).mpr
    refine ⟨?_,ih _⟩
    unfold projectToken filterMenu
    split <;> simp
    exact ⟨z i - (t 0).2,rfl⟩

private theorem projectedRecord_score {D : ℕ} (a : ℕ) (z : Phase P n)
    (I : List (Fin n)) (t : Fin I.length→TableToken D P) (f : Fin n→Option (Fin P)→ℝ) :
    tableScore f I (projectedRecord a z I t)=
      ∑ j : Fin I.length,f (I.get j) (projectToken a (z (I.get j)) (t j)) := by
  induction I with
  | nil => simp [projectedRecord,tableScore]
  | cons i I ih =>
    rw [show projectedRecord a z (i::I) t=projectToken a (z i) (t 0)::
      projectedRecord a z I (fun j=>t j.succ) by simp [projectedRecord,List.ofFn_succ]]
    rw [tableScore]
    change _ = ∑ j : Fin (I.length+1), f ((i::I).get j) (projectToken a (z ((i::I).get j)) (t j))
    rw [Fin.sum_univ_succ,ih]
    rfl

-- Fixed phase and frequency. Exact digit decomposition makes the SAME
-- translated label determine the low test and the high test.
private theorem projected_pass {D : ℕ} {R : Fin g→ℕ} {block : Fin n→Fin g}
    (hd : 0<D) (a B : ℕ) (hbB : 0<B) (c : Fin n→ℕ) (x : Phase P n)
    (k : Fin P) (pat : PatternMenu g) (b : Fin g)
    (seed : WholeSeed P D R block) (hx : ∀ i,(seed i).1=x i)
    (row : RowTuple R) (hs : shape (fibres block b) (fun i=>tiltActual (vector c x k i))=
      ⟨(blockD pat b:ℝ)/2^28,(blockScore pat false b:ℝ)/2^28,(blockScore pat true b:ℝ)/2^28⟩) :
    let z : Phase P n := fun i=>-(residueNat P (k.val%B))*(c i:Fin P)
    let I := fibres block b
    let t := fun j : Fin I.toList.length=>tokenAt seed row (I.toList.get j)
    projectedRecord a z I.toList t∈Labels.accepted I (fun i=>tiltActual (vector c x k i))
      ((a:ℝ)/D) (actualHigh (vector c x k)) actualLow ↔
      blockPassing a B (k.val/B) (fun i=>(c i:Fin P)) pat false seed row b ∧
      blockPassing a B (k.val%B) (fun i=>(c i:Fin P)) pat true seed row b := by
  dsimp only
  let z : Phase P n := fun i=>-(residueNat P (k.val%B))*(c i:Fin P)
  let I := fibres block b
  let t := fun j : Fin I.toList.length=>tokenAt seed row (I.toList.get j)
  have castRes (v : ℕ) : residueNat P v=(v:Fin P) := by apply Fin.ext; simp [residueNat,Fin.val_natCast]
  have decomp : (residueNat P (k.val/B*B))+(residueNat P (k.val%B))=k := by
    rw [castRes,castRes,←Nat.cast_add,Nat.mul_comm (k.val/B) B,Nat.div_add_mod]
    apply Fin.ext
    simp [Fin.val_natCast,Nat.mod_eq_of_lt k.isLt]
  have one (lo : Bool) (i : Fin n) :
      (if lo then actualLow i (projectToken a (z i) (tokenAt seed row i))
       else actualHigh (vector c x k) i (projectToken a (z i) (tokenAt seed row i)))=
      (slotActual a B (if lo then k.val%B else k.val/B) (fun i=>(c i:Fin P)) lo seed row i:ℝ)/2^40 := by
    have ee : vector c x k i + (z i - (tokenAt seed row i).2) =
        residueAt false B (k.val/B) (c i:Fin P) (phaseAt seed i) (tokenAt seed row i).2 := by
      simp only [vector,z,residueAt,phaseAt,hx]
      calc
        _ = x i + (k - residueNat P (k.val%B))*(c i:Fin P) - (tokenAt seed row i).2 := by ring
        _ = _ := by
          have hsub : k - residueNat P (k.val%B) = residueNat P (k.val/B*B) := by
            apply sub_eq_iff_eq_add.mpr
            exact decomp.symm
          rw [hsub]
          simp only [Bool.false_eq_true,if_false]
    cases lo
    · by_cases h : (tokenAt seed row i).1.val<a
      · simp only [Bool.false_eq_true,if_false,projectToken,h,if_true,actualHigh,slotActual,ee]
      · simp [projectToken,slotActual,h,actualHigh]
    · by_cases h : (tokenAt seed row i).1.val<a <;>
        simp [projectToken,slotActual,h,actualLow,residueAt,z]
  have sums (lo : Bool) : tableScore (fun i t=>
      (if lo then actualLow i t else actualHigh (vector c x k) i t)*lambda₂)
      I.toList (projectedRecord a z I.toList t)=
      ((∑ i∈I,slotActual a B (if lo then k.val%B else k.val/B)
        (fun i=>(c i:Fin P)) lo seed row i:Int):ℝ)/2^40*lambda₂ := by
    rw [projectedRecord_score]
    simp only [t,one]
    rw [←Finset.sum_mul,←sum_div,←Int.cast_sum]
    congr 3
    rw [←Finset.sum_attach I,←Finset.univ_eq_attach]
    exact Fintype.sum_equiv (listIndex I) _ _ (fun _=>rfl)
  unfold Labels.accepted blockPass
  rw [mem_filter,hs]
  refine and_iff_right (projectedRecord_mem a z I.toList t) |>.trans ?_
  have h := sums false
  have l := sums true
  simp only [Bool.false_eq_true,if_false,if_true] at h l
  rw [h,l]
  unfold blockPassing
  rw [pass_integer_iff _ _ _ _ _ hd,pass_integer_iff _ _ _ _ _ hd]
  have e (q v : ℝ) : ((a:ℝ)/D*(q*lambda₂)-3*(eps*lambda₂))*(I.card:ℝ)≤v*lambda₂ ↔
      (I.card:ℝ)*((a:ℝ)/D*q-3/100000000)≤v := by
    unfold eps
    rw [show ((a:ℝ)/D*(q*lambda₂)-3*(1/100000000*lambda₂))*(I.card:ℝ)=
      ((I.card:ℝ)*((a:ℝ)/D*q-3/100000000))*lambda₂ by ring,
      mul_comm ((I.card:ℝ)*((a:ℝ)/D*q-3/100000000)) lambda₂,mul_comm v lambda₂,
      mul_le_mul_iff_right₀ lambda_pos]
  rw [e,e]
  rfl

/-- Exact designated-row law of the concrete grid, with the full seed
projection rather than an assumed independence or coverage event. -/
theorem actual_realizes {J l : ℕ} (hn : 0<n)
    (block : Fin n→Fin g) (hb : ∀ b,0<blockSize block b)
    (hlen : ∀ b,13500000000000000000≤blockSize block b) (hl : ∀ b,l≤blockSize block b)
    (menu : Fin J≃PatternMenu g) (c : Fin n→ℕ) (x : Phase P n) (k : Fin P) (b : Fin g) :
    Realizes (actualGrid block hb menu c) l x k b := by
  let j := menu.symm (roundedMenu block hb (vector c x k))
  let pat := menu j
  let D := activationDen block pat
  let a := activationNum block pat
  let N := exactRows block pat b
  let B := digitWidth block pat
  let z : Phase P n := fun i=>-(residueNat P (k.val%B))*(c i:Fin P)
  let I := fibres block b
  let y := fun i=>tiltActual (vector c x k i)
  have hact := activation_natural hn block pat
  have hd : 0<D := hact.1
  have he : pat=roundedMenu block hb (vector c x k) := menu.apply_symm_apply _
  have hs : shape I y=⟨(blockD pat b:ℝ)/2^28,(blockScore pat false b:ℝ)/2^28,
      (blockScore pat true b:ℝ)/2^28⟩ := by rw [he]; exact rounded_shape block hb (vector c x k) b
  have hrow : unitWeight (((a:ℝ)/D*(shape I y).D+4*eps)*I.card)≤N := by
    rw [hs,hact.2.2]
    convert (exactRows_bounds hn block pat b).1 using 1 <;> dsimp [I,blockSize,fibres,eps,bitsWeight,unitWeight,lambda₂] <;> ring
  refine ⟨a,D,N,hd,z,actualHigh (vector c x k),actualLow,hact.2.1,hlen b,hl b,
    actual_high_accuracy _,actual_low_accuracy,hrow,?_⟩
  let E := Labels.accepted I y ((a:ℝ)/D) (actualHigh (vector c x k)) actualLow
  let F := fun rows : BlockBank P block pat b=>Law.indicator (Labels.empty E
    (List.ofFn (fun r=>projectedRecord a z I.toList (fun i=>rows r (listIndex I i)))))
  have hbB : 0<B := by dsimp [B]; unfold digitWidth; positivity
  have pt (u : Fin (Fintype.card (FullBank P block menu))) :
      Law.indicator ((actualGrid block hb menu c).uncovered k b u x)=
        F (blocksEquiv block pat (bankEnumeration block menu u j) b) := by
    let seed := combineSeed block pat x (bankEnumeration block menu u j)
    have ev (r : Fin N) :
        projectedRecord a z I.toList (fun i=>blocksEquiv block pat
          (bankEnumeration block menu u j) b r (listIndex I i))∈E ↔
        r.val∈shared (bankPass (rows_positive block pat) a B (fun i=>(c i:Fin P)) pat false seed)
          (bankPass (rows_positive block pat) a B (fun i=>(c i:Fin P)) pat true seed) (digits B k) b := by
      let row := rowAt (rows_positive block pat) b r
      have eqt : (fun i : Fin I.toList.length=>blocksEquiv block pat
          (bankEnumeration block menu u j) b r (listIndex I i))=
          fun i=>tokenAt seed row (I.toList.get i) := by
        funext i
        have h : block (I.toList.get i)=b := (mem_filter.mp (listIndex I i).property).2
        change (bankEnumeration block menu u j) (I.toList.get i) _ =
          (bankEnumeration block menu u j) (I.toList.get i) (row (block (I.toList.get i)))
        have same (j b' : Fin g) (hj : j=b') (r' : Fin (exactRows block pat b')) :
            cast (congrArg (fun b => Fin (exactRows block pat b)) hj.symm) r' =
              rowAt (rows_positive block pat) b' r' j := by
          subst b'
          simp [rowAt]
        exact congrArg ((bankEnumeration block menu u j) (I.toList.get i)) (same _ _ h r)
      rw [eqt]
      change _ ↔ r.val∈shared _ _ _ _
      rw [show r.val=(row b).val by simp [row,rowAt_self],shared,mem_inter]
      rw [bankPass_mem,bankPass_mem]
      exact projected_pass hd a B hbB c x k pat b seed (fun _=>rfl) row hs
    unfold F
    apply congrArg Law.indicator
    apply propext
    change (¬(shared (bankPass _ a B (fun i=>(c i:Fin P)) pat false seed)
      (bankPass _ a B (fun i=>(c i:Fin P)) pat true seed) (digits B k) b).Nonempty) ↔
      Labels.empty E _
    constructor
    · intro h rec hr he'
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
      have hi' : i<N := by simpa using hi
      let r : Fin N := ⟨i,hi'⟩
      have hm' : (List.ofFn (fun r : Fin N => projectedRecord a z I.toList (fun i =>
          blocksEquiv block pat (bankEnumeration block menu u j) b r (listIndex I i))))[i]'hi ∈ E := by
        rw [eq]
        exact he'
      have hm := (ev r).mp (by simpa [r] using hm')
      exact h ⟨_,hm⟩
    · intro h hne
      obtain ⟨v,hv⟩ := hne
      have hv' : v<N := bankPass_lt _ _ _ _ _ _ _ _ _ (mem_inter.mp hv).1
      let r : Fin N := ⟨v,hv'⟩
      apply h _ (List.mem_ofFn.mpr ⟨r,rfl⟩)
      exact (ev r).mpr hv
  change finiteMean (fun u : Fin (Fintype.card (FullBank P block menu))=>
      Law.indicator ((actualGrid block hb menu c).uncovered k b u x))=_
  simp_rw [pt]
  rw [finiteMean_equiv (bankEnumeration (P:=P) block menu)
    (fun bank : FullBank P block menu => F (blocksEquiv block pat (bank j) b))]
  rw [bank_read hn block menu j (fun bank => F (blocksEquiv block pat bank b)),
    block_read hn block pat b F]
  let e : BlockBank P block pat b ≃ (Fin N→(Fin I.toList.length→TableToken D P)) :=
    { toFun := fun v r i=>v r (listIndex I i)
      invFun := fun v r i=>v r ((listIndex I).symm i)
      left_inv := by intro v; funext r i; simp
      right_inv := by intro v; funext r i; simp }
  change finiteMean (fun v : BlockBank P block pat b=>Law.indicator (Labels.empty E
    (List.ofFn (fun r=>projectedRecord a z I.toList (e v r)))))=_
  rw [finiteMean_equiv e (fun v : Fin N → Fin I.toList.length → TableToken D P =>
    Law.indicator (Labels.empty E (List.ofFn (fun r => projectedRecord a z I.toList (v r)))))]
  exact projectedBank_mean a hd z I.toList N (fun rows=>Law.indicator (Labels.empty E rows))

-- Setup takes the actual physical timeout callback, not a fictitious constant.
def actualSetup {J m k T : ℕ} (hn : 0<n)
    (block : Fin n→Fin g) (hb : ∀ b,0<blockSize block b)
    (menu : Fin J≃PatternMenu g) (c : Fin n→ℕ) (A : Stage49.Physical.Mask)
    (timeout : Fin (Fintype.card (FullBank P block menu))→Phase P n→
      Stage49.Physical.Bank T (n+1) (n^12*Stage49.Frozen.rounds (Stage49.Physical.instanceOf c P m k A))→Prop) :
    Setup P g c m k A T where
  J := J
  U := Fintype.card (FullBank P block menu)
  s := fun j=>aggregatePattern block (menu j)
  grid := actualGrid block hb menu c
  hJ := by
    have e : J=Fintype.card (PatternMenu g) := (Fintype.card_fin J).symm.trans (Fintype.card_congr menu)
    rw [e]
    letI : Nonempty (PatternMenu g) := ⟨fun _=>Classical.choice inferInstance⟩
    exact Fintype.card_pos
  hU := by
    letI := fullBank_nonempty (P:=P) hn block menu
    exact Fintype.card_pos
  timeout := timeout


-- The historical Inputs family uses the same concrete grid for every
-- encoded instance, with the actual timeout callback supplied by the
-- physical refinement. Timeout does not enter any table expectation.
def actualInputs {B m k : ℕ} (hn : 2^256≤n) (c : Fin n→ℕ)
    (timeout : ∀ (u : Ties n B) (A : Stage49.Physical.Mask) (p : ℕ) [NeZero p],
      Fin (Fintype.card (FullBank p (frozenBlock (by omega : 0<n)) (frozenMenu n)))→Phase p n→
      Stage49.Physical.Bank (radix n B) (n+1)
        (n^12*Stage49.Frozen.rounds (Stage49.Physical.instanceOf (encode c u) p m k A))→Prop) :
    Inputs c B m k (frozenG n) := fun u A p _=>actualSetup (by omega : 0<n)
      (frozenBlock (by omega : 0<n)) (frozenBlock_pos hn) (frozenMenu n) (encode c u) A (timeout u A p)

/-- The historical Tables proposition now uses the actual frozen
partition and lexicographic menu, with no geometric or score premise.
Timeout is physical callback DATA and does not enter Tables. -/
theorem actual_tables {B m k : ℕ} (hn : 2^256≤n) (c : Fin n→ℕ)
    (timeout : ∀ (u : Ties n B) (A : Stage49.Physical.Mask) (p : ℕ) [NeZero p],
      Fin (Fintype.card (FullBank p (frozenBlock (by omega : 0<n)) (frozenMenu n)))→Phase p n→
      Stage49.Physical.Bank (radix n B) (n+1)
        (n^12*Stage49.Frozen.rounds (Stage49.Physical.instanceOf (encode c u) p m k A))→Prop)
    (u : Ties n B) (A : Stage49.Physical.Mask) :
    Stage50.Coupled.Tables (actualInputs hn c timeout) u A (frozenL n) := by
  constructor
  · intro p _ _
    exact frozenJ_bound n
  · intro p _ _ x k b
    exact actual_realizes (by omega : 0<n) (frozenBlock (by omega : 0<n)) (frozenBlock_pos hn)
      (frozenBlock_large hn) (fun b=>(frozenBlock_bounds hn b).1) (frozenMenu n) (encode c u) x k b
  · intro p _ hp
    dsimp only [actualInputs,actualSetup]
    intro j
    have hi := (Stage48.mem_high.mp hp).2.2
    have hlog : (Stage49.Frozen.hlog n:ℝ)≤(515766/1000000:ℝ)*n := by
      have h : Stage49.Frozen.hlog n*1000000≤515766*n := by
        unfold Stage49.Frozen.hlog
        exact Nat.div_mul_le_self _ _
      have h' : (Stage49.Frozen.hlog n:ℝ)*1000000≤515766*(n:ℝ) := by exact_mod_cast h
      linarith only [h']
    have hp' : (p:ℝ)≤bitsWeight ((515766/1000000:ℝ)*n+1) := by
      calc
        _ ≤ (2:ℝ)^(Stage49.Frozen.hlog n+1) := by
          rw [pow_succ,mul_comm]
          exact_mod_cast hi
        _ = unitWeight ((Stage49.Frozen.hlog n:ℝ)+1) := by
          rw [←Nat.cast_succ,unitWeight,exp_bits]
        _ ≤ _ := by
          unfold bitsWeight unitWeight lambda₂
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (by linarith only [hlog]) (Real.log_nonneg (by norm_num))
    exact actual_grid_counts (by omega : 0<n) hp' (frozenBlock (by omega : 0<n))
      (frozenBlock_pos hn) (frozenMenu n) (encode c u) j

/-- Table loss integrand in the historical seed/rank experiment. The
Assembly51 callback must transport this same ordered finite law. -/
def actualTableLoss {J T : ℕ} (block : Fin n→Fin g) (hb : ∀ b,0<blockSize block b)
    (menu : Fin J≃PatternMenu g) (c : Fin n→ℕ) (rho : Fin T→Fin P)
    (x : Phase P n) : ℝ :=
  let R := actualGrid (P:=P) block hb menu c
  circleMean (fun u =>
    Law.indicator (¬Honest c x (fun j=>aggregatePattern block (menu j)) (trials (R.plans u) x)) +
    (joint (fun j=>aggregatePattern block (menu j)) (trials (R.plans u) x) rho
      (2^Stage49.Frozen.digits n)).ev (fun v=>Law.indicator
        (deviations (fun j=>aggregatePattern block (menu j)) (trials (R.plans u) x) rho v)))

-- Exact bound consumed by the tableMean field, after the physical
-- history's phase/rank law is identified with this integrand.
theorem actual_table_mean {J T l : ℕ} (hn : 2^256≤n)
    (hp : P∈Stage48.highPrimes (2^Stage49.Frozen.hlog n))
    (block : Fin n→Fin g) (hb : ∀ b,0<blockSize block b)
    (hlen : ∀ b,13500000000000000000≤blockSize block b) (hl : ∀ b,l≤blockSize block b)
    (menu : Fin J≃PatternMenu g) (c : Fin n→ℕ) (rho : Fin T→Fin P) :
    circleMean (actualTableLoss block hb menu c rho)≤
      256*(T:ℝ)*(J:ℝ)^3*tailBound n + (P:ℝ)*g*Real.exp (-unitWeight (3*(l:ℝ)/100000000)/2)+
        3*J*unitWeight (-6*(n:ℝ)/100000000+g+3) := by
  have hn' : 0<n := by omega
  let R := actualGrid (P:=P) block hb menu c
  let U := Fintype.card (FullBank P block menu)
  let s := fun j=>aggregatePattern block (menu j)
  letI := fullBank_nonempty (P:=P) hn' block menu
  have hU : 0<U := Fintype.card_pos
  letI : NeZero U := ⟨hU.ne'⟩
  have hJ : 0<J := by
    have e : J=Fintype.card (PatternMenu g) := (Fintype.card_fin J).symm.trans (Fintype.card_congr menu)
    rw [e]
    letI : Nonempty (PatternMenu g) := ⟨fun _=>Classical.choice inferInstance⟩
    exact Fintype.card_pos
  have hi := (Stage48.mem_high.mp hp).2.2
  have hlog : (Stage49.Frozen.hlog n:ℝ)≤(515766/1000000:ℝ)*n := by
    have h : Stage49.Frozen.hlog n*1000000≤515766*n := by
      unfold Stage49.Frozen.hlog
      exact Nat.div_mul_le_self _ _
    have h' : (Stage49.Frozen.hlog n:ℝ)*1000000≤515766*(n:ℝ) := by exact_mod_cast h
    linarith only [h']
  have hP : (P:ℝ)≤bitsWeight ((515766/1000000:ℝ)*n+1) := by
    calc
      _ ≤ (2:ℝ)^(Stage49.Frozen.hlog n+1) := by rw [pow_succ,mul_comm]; exact_mod_cast hi
      _ = unitWeight ((Stage49.Frozen.hlog n:ℝ)+1) := by rw [←Nat.cast_succ,unitWeight,exp_bits]
      _ ≤ _ := by
        unfold bitsWeight unitWeight lambda₂
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hlog]) (Real.log_nonneg (by norm_num)))
  have ht := Grid.aggregate R hn' (fun j=>actual_grid_counts hn' hP block hb menu c j)
    (fun x k b=>marginal R x k b (actual_realizes hn' block hb hlen hl menu c x k b))
  have hp' := Stage49.Frozen.primary hn hp
  have he := integrated s R.plans rho hJ hU hp'.1 hp'.2.2 (Stage49.Frozen.samples n)
  unfold actualTableLoss
  have splitMean {V W : Type*} [Fintype V] [Fintype W] (f h : V→W→ℝ) :
      circleMean (fun x=>circleMean (fun u=>f x u+h x u))=
      circleMean (fun x=>circleMean (f x))+circleMean (fun x=>circleMean (h x)) := by
    unfold circleMean
    simp only [sum_add_distrib,add_div]
  let f := fun (x : Phase P n) (u : Fin U) =>
    Law.indicator (¬Honest c x s (trials (R.plans u) x))
  let h := fun (x : Phase P n) (u : Fin U) =>
    (joint s (trials (R.plans u) x) rho (2^Stage49.Frozen.digits n)).ev
      (fun v => Law.indicator (deviations s (trials (R.plans u) x) rho v))
  change circleMean (fun x => circleMean (fun u => f x u + h x u)) ≤ _
  have eSplit : circleMean (fun x => circleMean (fun u => f x u + h x u)) =
      circleMean (fun u => circleMean (fun x => f x u)) +
      circleMean (fun u => circleMean (fun x => h x u)) := by
    calc
      _ = circleMean (fun x => circleMean (f x)) +
          circleMean (fun x => circleMean (h x)) := splitMean f h
      _ = _ := congrArg₂ (fun a b : ℝ => a + b)
        (Stage50.Shared.swap f) (Stage50.Shared.swap h)
  refine eSplit.le.trans ?_
  change dishonest c s R.plans + _ ≤ _
  linarith only [ht,he]


/-! Instantiate the numerical fields of the EXISTING Assembly51
PhysicalInstance.  In particular the integrand is defined here on the
actual tied weights and transformed targets.  It is not a hypothesis
about an arbitrary RowInputs.tableLoss callback.  The physical ordered
continuation must use this integrand (its tape transport is Agent 3's
remaining obligation). -/
open Stage51.Probability Stage51.Probability.RowTransport

def actualFrozenGrid {P n : ℕ} [NeZero P] (hn : 2^256≤n) (c : Fin n→ℕ) :=
  actualGrid (P:=P) (frozenBlock (by omega : 0<n)) (frozenBlock_pos hn) (frozenMenu n) c

/-- The designated block of the actual frozen partition, for every
phase and frequency, with no free partition, lengths, or menu. -/
theorem actual_frozen_realizes {P n : ℕ} [NeZero P] (hn : 2^256≤n) (c : Fin n→ℕ)
    (x : Phase P n) (k : Fin P) (b : Fin (frozenG n)) :
    Realizes (actualFrozenGrid hn c) (frozenL n) x k b := by
  exact actual_realizes (by omega : 0<n) (frozenBlock (by omega : 0<n))
    (frozenBlock_pos hn) (frozenBlock_large hn) (fun b=>(frozenBlock_bounds hn b).1)
    (frozenMenu n) c x k b

private theorem actualTableLoss_nonneg {P n g J T : ℕ} [NeZero P]
    (block : Fin n→Fin g) (hb : ∀ b,0<blockSize block b)
    (menu : Fin J≃PatternMenu g) (c : Fin n→ℕ) (rho : Fin T→Fin P) (x : Phase P n) :
    0≤actualTableLoss block hb menu c rho x := by
  unfold actualTableLoss circleMean
  dsimp only
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro u _
  apply add_nonneg (Law.indicator_nonneg _)
  let law := joint (fun j=>aggregatePattern block (menu j))
    (trials ((actualGrid block hb menu c).plans u) x) rho (2^Stage49.Frozen.digits n)
  calc
    0 = law.ev (fun _=>0) := (law.const 0).symm
    _ ≤ _ := law.mono (fun _=>Law.indicator_nonneg _)

-- This is the actual function assigned to RowInputs.tableLoss.  The
-- split history is irrelevant to checksum tables after ties are fixed.
-- Outside the guarded route, zero is used only to totalize this function.
def physicalTableLoss {n : ℕ} (x : BigOSpeedrun.SubsetSum.Instance n)
    (u : List ℕ) (_a : List Bool) (P : ℕ) (phase : List ℕ) : ℝ :=
  if hn : 2^256≤n then
    if hp : 0<P then
      letI : NeZero P := ⟨hp.ne'⟩
      actualTableLoss (frozenBlock (by omega : 0<n)) (frozenBlock_pos hn) (frozenMenu n)
        (ConcretePrefix.tied x u)
        (fun j : Fin (Stage49.Randomness.targets n)=>
          ((Stage49.Randomness.targets n*x.t+j.val:ℕ):Fin P))
        (fun i=>residueNat P (phase.getD i.val 0))
    else 0
  else 0

/-- Exactly the tableNonneg field, for the concrete tableLoss function. -/
theorem physicalTableNonneg {n : ℕ} (x : BigOSpeedrun.SubsetSum.Instance n)
    (u : List ℕ) (a : List Bool) (P : ℕ) (phase : List ℕ) :
    0≤physicalTableLoss x u a P phase := by
  unfold physicalTableLoss
  split
  · split
    · rename_i hp
      letI : NeZero P := ⟨hp.ne'⟩
      exact actualTableLoss_nonneg _ _ _ _ _ _
    · exact le_rfl
  · exact le_rfl

private theorem phaseValues_inverse {P n : ℕ} [NeZero P] (v : Phase P n) :
    (fun i : Fin n=>residueNat P ((phaseValues v).getD i.val 0))=v := by
  funext i
  apply Fin.ext
  have e : (phaseValues v).getD i.val 0=(v i).val := by
    rw [phaseValues,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
    simp [i.isLt]
  change (phaseValues v).getD i.val 0 % P=(v i).val
  rw [e,Nat.mod_eq_of_lt (v i).isLt]

/-- Exactly the numerical tableMean field for the actual tied instance,
with J,g,l fixed by the concrete menu and floor-boundary partition.
The tie/cut/alias-good hypotheses of LocalEvidence.tableMean are not
needed: the expectation is unconditional. -/
theorem physicalTableMean {n : ℕ} (x : BigOSpeedrun.SubsetSum.Instance n)
    (hn : 2^256≤n) (u : List ℕ) (a : List Bool) (P : ℕ)
    (hp : P∈Stage48.highPrimes (2^Stage49.Randomness.primary n)) :
    phaseMean P n (physicalTableLoss x u a P)≤
      tableAllowance n P (frozenJ n) (frozenG n) (frozenL n) := by
  have hP : 0<P := (Stage48.mem_high.mp hp).1.pos
  letI : NeZero P := ⟨hP.ne'⟩
  let f := actualTableLoss (P:=P) (frozenBlock (by omega : 0<n)) (frozenBlock_pos hn)
    (frozenMenu n) (ConcretePrefix.tied x u)
    (fun j : Fin (Stage49.Randomness.targets n)=>
      ((Stage49.Randomness.targets n*x.t+j.val:ℕ):Fin P))
  have he (v : Phase P n) : physicalTableLoss x u a P (phaseValues v)=f v := by
    simp only [physicalTableLoss,dif_pos hn,dif_pos hP]
    rw [phaseValues_inverse]
  rw [phase_cube hP]
  simp_rw [he]
  have hm : ((∑ v : Phase P n, f v)/(P:ℝ)^n)=circleMean f := by
    unfold circleMean
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  rw [hm]
  have hP' : P∈Stage48.highPrimes (2^Stage49.Frozen.hlog n) := hp
  have h := actual_table_mean hn hP' (frozenBlock (by omega : 0<n)) (frozenBlock_pos hn)
    (frozenBlock_large hn) (fun b=>(frozenBlock_bounds hn b).1) (frozenMenu n)
    (ConcretePrefix.tied x u)
    (fun j : Fin (Stage49.Randomness.targets n)=>
      ((Stage49.Randomness.targets n*x.t+j.val:ℕ):Fin P))
  change circleMean f≤_ at h
  simpa only [tableAllowance,tailBound,Stage51.Probability.LossBudget.unitWeight,
    Stage51.Probability.LossBudget.lambda₂,unitWeight,lambda₂] using h

#print axioms actual_frozen_realizes
#print axioms physicalTableNonneg
#print axioms physicalTableMean


/-! Actual ordered label history and rank menu of CandidateSpec.  These
are numerical callbacks, not a new probability law.  The canonical
representative of a sentinel retains its inactive status; all inactive
residues are still present in the product law proved by Realizes. -/
private def physicalLabelCount {n : ℕ} (hn : 2^256≤n) (pat : PatternMenu (frozenG n)) : ℕ :=
  ∑ b,blockSize (frozenBlock (by omega : 0<n)) b*exactRows (frozenBlock (by omega : 0<n)) pat b

private def physicalLabelIndex {n : ℕ} (hn : 2^256≤n) (pat : PatternMenu (frozenG n))
    (i : Fin n) (r : Fin (exactRows (frozenBlock (by omega : 0<n)) pat
      (frozenBlock (by omega : 0<n) i))) : ℕ :=
  let block := frozenBlock (by omega : 0<n)
  let b := block i
  (∑ j : Fin (frozenG n), if j.val<b.val then blockSize block j*exactRows block pat j else 0) +
    r.val*blockSize block b + (i.val-b.val*n/frozenG n)


/-! Exact block-major, row-major, coordinate-major label address.
No enumeration of this proof-only finite type enters the RAM budget. -/
private abbrev PhysicalSlot {n : ℕ} (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n)) :=
  Σ i : Fin n, Fin (exactRows (frozenBlock (by omega : 0<n)) pat
    (frozenBlock (by omega : 0<n) i))

private def labelPrefix {g : ℕ} (size : Fin g→ℕ) (b : Fin g) :=
  ∑ j : Fin g, if j.val < b.val then size j else 0

private theorem labelPrefix_sep {g : ℕ} (size : Fin g→ℕ)
    (b c : Fin g) (h : b.val < c.val) :
    labelPrefix size b+size b≤labelPrefix size c := by
  calc
    _ = ∑ j : Fin g, ((if j.val < b.val then size j else 0)+
        (if j=b then size j else 0)) := by
      rw [sum_add_distrib]
      simp [labelPrefix]
    _ ≤ _ := by
      unfold labelPrefix
      apply sum_le_sum
      intro j _
      by_cases e : j=b
      · subst j
        simp [h]
      · by_cases hj : j.val < b.val
        · simp [hj,e,lt_trans hj h]
        · simp [hj,e]

private theorem labelPrefix_end {g : ℕ} (size : Fin g→ℕ) (b : Fin g) :
    labelPrefix size b+size b≤∑ j,size j := by
  calc
    _ = ∑ j : Fin g, ((if j.val < b.val then size j else 0)+
        (if j=b then size j else 0)) := by
      rw [sum_add_distrib]
      simp [labelPrefix]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      by_cases e : j=b
      · subst j
        simp
      · by_cases hj : j.val < b.val <;> simp [hj,e]

private theorem labelOffset_lt {n : ℕ} (hn : 2^256≤n) (i : Fin n) :
    let block := frozenBlock (by omega : 0<n)
    let b := block i
    (b.val * n / frozenG n ≤ i.val) ∧
      i.val-b.val*n/frozenG n < blockSize block b := by
  dsimp only
  let block := frozenBlock (by omega : 0<n)
  let b := block i
  have hm := (frozenBlock_mem (by omega : 0<n) i b).mp rfl
  have hc := frozenBlock_card (by omega : 0<n) b
  change (b.val * n / frozenG n ≤ i.val) ∧
    i.val-b.val*n/frozenG n < blockSize block b
  change blockSize block b=(b.val+1)*n/frozenG n-b.val*n/frozenG n at hc
  rw [hc]
  omega

private theorem physicalLabelInterval {n : ℕ} (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n)) (v : PhysicalSlot hn pat) :
    let block := frozenBlock (by omega : 0<n)
    let size := fun b=>blockSize block b*exactRows block pat b
    labelPrefix size (block v.1)≤physicalLabelIndex hn pat v.1 v.2 ∧
    physicalLabelIndex hn pat v.1 v.2 <
      labelPrefix size (block v.1)+size (block v.1) := by
  dsimp only
  let block := frozenBlock (by omega : 0<n)
  let b := block v.1
  let m := blockSize block b
  let R := exactRows block pat b
  let size := fun b=>blockSize block b*exactRows block pat b
  let off := v.1.val-b.val*n/frozenG n
  have ho : off < m := (labelOffset_lt hn v.1).2
  have hr : v.2.val < R := v.2.isLt
  have h : v.2.val*m+off < m*R := by
    calc
      _ < v.2.val*m+m := Nat.add_lt_add_left ho _
      _ = (v.2.val+1)*m := by rw [Nat.add_mul,one_mul]
      _ ≤ R*m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hr)
      _ = _ := Nat.mul_comm _ _
  change labelPrefix size b≤labelPrefix size b+v.2.val*m+off ∧
    labelPrefix size b+v.2.val*m+off < labelPrefix size b+m*R
  omega

private theorem physicalLabelIndex_lt {n : ℕ} (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n)) (v : PhysicalSlot hn pat) :
    physicalLabelIndex hn pat v.1 v.2 < physicalLabelCount hn pat := by
  have h := physicalLabelInterval hn pat v
  exact h.2.trans_le (labelPrefix_end _ _)

private theorem physicalLabelIndex_inj {n : ℕ} (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n)) :
    Function.Injective (fun v : PhysicalSlot hn pat=>physicalLabelIndex hn pat v.1 v.2) := by
  intro v w he
  rcases v with ⟨i,ri⟩
  rcases w with ⟨j,rj⟩
  let block := frozenBlock (by omega : 0<n)
  let size := fun b=>blockSize block b*exactRows block pat b
  have hi := physicalLabelInterval hn pat ⟨i,ri⟩
  have hj := physicalLabelInterval hn pat ⟨j,rj⟩
  have hb : block i=block j := by
    by_contra h
    have hne : (block i).val≠(block j).val := fun e=>h (Fin.ext e)
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hsep := labelPrefix_sep size (block i) (block j) hlt
      change labelPrefix size (block i)≤physicalLabelIndex hn pat i ri ∧
        physicalLabelIndex hn pat i ri < labelPrefix size (block i)+size (block i) at hi
      change labelPrefix size (block j)≤physicalLabelIndex hn pat j rj ∧
        physicalLabelIndex hn pat j rj < labelPrefix size (block j)+size (block j) at hj
      change physicalLabelIndex hn pat i ri=physicalLabelIndex hn pat j rj at he
      omega
    · have hsep := labelPrefix_sep size (block j) (block i) hgt
      change labelPrefix size (block i)≤physicalLabelIndex hn pat i ri ∧
        physicalLabelIndex hn pat i ri < labelPrefix size (block i)+size (block i) at hi
      change labelPrefix size (block j)≤physicalLabelIndex hn pat j rj ∧
        physicalLabelIndex hn pat j rj < labelPrefix size (block j)+size (block j) at hj
      change physicalLabelIndex hn pat i ri=physicalLabelIndex hn pat j rj at he
      omega
  let m := blockSize block (block i)
  let lo := (block i).val*n/frozenG n
  have hlo : lo ≤ i.val := (labelOffset_lt hn i).1
  have hio : i.val-lo < m := (labelOffset_lt hn i).2
  have hjlo : lo ≤ j.val := by
    have h := (labelOffset_lt hn j).1
    change ((block j).val * n / frozenG n ≤ j.val) at h
    rw [←hb] at h
    exact h
  have hjo : j.val-lo < m := by
    have h := (labelOffset_lt hn j).2
    change j.val-(block j).val*n/frozenG n < blockSize block (block j) at h
    rw [←hb] at h
    exact h
  change labelPrefix size (block i)+ri.val*blockSize block (block i)+
    (i.val-(block i).val*n/frozenG n)=
    labelPrefix size (block j)+rj.val*blockSize block (block j)+
    (j.val-(block j).val*n/frozenG n) at he
  rw [show labelPrefix size (block j)=labelPrefix size (block i) by rw [hb],
    show blockSize block (block j)=blockSize block (block i) by rw [hb],
    show (block j).val*n/frozenG n=(block i).val*n/frozenG n by rw [hb]] at he
  change labelPrefix size (block i)+ri.val*m+(i.val-lo)=
    labelPrefix size (block i)+rj.val*m+(j.val-lo) at he
  have er : ri.val=rj.val := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt|hgt
    · have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at h
      omega
    · have h := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_mul] at h
      omega
  rw [er] at he
  have eij : i=j := Fin.ext (by omega)
  subst j
  have e : ri=rj := Fin.ext er
  subst rj
  rfl

private theorem physicalSlot_card {n : ℕ} (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n)) :
    Fintype.card (PhysicalSlot hn pat)=physicalLabelCount hn pat := by
  let block := frozenBlock (by omega : 0<n)
  let R := exactRows block pat
  change Fintype.card (Σ i : Fin n,Fin (R (block i)))=∑ b,blockSize block b*R b
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [←sum_fiberwise (univ : Finset (Fin n)) block (fun i=>R (block i))]
  apply sum_congr rfl
  intro b _
  have e : ∑ i∈univ.filter (fun i=>block i=b),R (block i)=
      ∑ i∈univ.filter (fun i=>block i=b),R b := by
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [e,sum_const,nsmul_eq_mul] <;> rfl

private def physicalSlotEquiv {n : ℕ} (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n)) :
    PhysicalSlot hn pat ≃ Fin (physicalLabelCount hn pat) :=
  Equiv.ofBijective (fun v=>⟨physicalLabelIndex hn pat v.1 v.2,physicalLabelIndex_lt hn pat v⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun v w h=>physicalLabelIndex_inj hn pat (congrArg Fin.val h),
        by rw [Fintype.card_fin,physicalSlot_card]⟩)

/-- Exact reindexing into the tape order; no quotient by equal labels. -/
private def physicalSlotBankEquiv {P n : ℕ} (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n)) :
    PatternBank P (frozenBlock (by omega : 0<n)) pat ≃
      (Fin (physicalLabelCount hn pat)→TableToken (activationDen (frozenBlock (by omega : 0<n)) pat) P) where
  toFun bank j := let v := (physicalSlotEquiv hn pat).symm j; bank v.1 v.2
  invFun bank i r := bank (physicalSlotEquiv hn pat ⟨i,r⟩)
  left_inv bank := by
    funext i r
    dsimp only
    rw [(physicalSlotEquiv hn pat).symm_apply_apply]
  right_inv bank := by
    funext j
    simp

private def encodePhysicalToken {P D : ℕ} (a : ℕ) (t : TableToken D P) : ℕ :=
  if t.1.val < a then t.2.val else P

/-- This is the actual list of label values produced by the two draws
at each slot, in the physical order. The unused residue draw still
exists in the raw bank even when the encoded label is P. -/
def physicalLabelHistory {P n : ℕ} (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n))
    (bank : PatternBank P (frozenBlock (by omega : 0<n)) pat) : List ℕ :=
  List.ofFn (fun j=>encodePhysicalToken (activationNum (frozenBlock (by omega : 0<n)) pat)
    (physicalSlotBankEquiv hn pat bank j))

theorem physicalLabelHistory_length {P n : ℕ} (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n))
    (bank : PatternBank P (frozenBlock (by omega : 0<n)) pat) :
    (physicalLabelHistory hn pat bank).length=physicalLabelCount hn pat := by
  simp [physicalLabelHistory]

theorem physicalLabelHistory_get {P n : ℕ} (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n))
    (bank : PatternBank P (frozenBlock (by omega : 0<n)) pat)
    (i : Fin n) (r : Fin (exactRows (frozenBlock (by omega : 0<n)) pat
      (frozenBlock (by omega : 0<n) i))) :
    (physicalLabelHistory hn pat bank).getD (physicalLabelIndex hn pat i r) P =
      encodePhysicalToken (activationNum (frozenBlock (by omega : 0<n)) pat) (bank i r) := by
  let j := physicalSlotEquiv hn pat ⟨i,r⟩
  change (physicalLabelHistory hn pat bank).getD j.val P=_
  rw [physicalLabelHistory,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp only [j.isLt,dif_pos,Option.getD_some]
  change encodePhysicalToken _ (physicalSlotBankEquiv hn pat bank j)=_
  change encodePhysicalToken _ (let v := (physicalSlotEquiv hn pat).symm j; bank v.1 v.2)=_
  dsimp only [j]
  rw [(physicalSlotEquiv hn pat).symm_apply_apply]

/-- Reindex the entire finite law, retaining inactive residues. -/
theorem physicalLabelHistory_mean {P n : ℕ} (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n)) (f : List ℕ→ℝ) :
    finiteMean (fun bank : PatternBank P (frozenBlock (by omega : 0<n)) pat=>
      f (physicalLabelHistory hn pat bank)) =
    finiteMean (fun bank : Fin (physicalLabelCount hn pat)→
      TableToken (activationDen (frozenBlock (by omega : 0<n)) pat) P=>
      f (List.ofFn (fun j=>encodePhysicalToken
        (activationNum (frozenBlock (by omega : 0<n)) pat) (bank j)))) := by
  unfold physicalLabelHistory
  exact finiteMean_equiv (physicalSlotBankEquiv (P:=P) hn pat) (fun bank => f (List.ofFn (fun j => encodePhysicalToken (activationNum (frozenBlock (by omega : 0<n)) pat) (bank j))))

#print axioms physicalLabelHistory_length
#print axioms physicalLabelHistory_get
#print axioms physicalLabelHistory_mean

private def physicalPatternBank {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n)) (labels : List ℕ) :
    PatternBank P (frozenBlock (by omega : 0<n)) pat := by
  let block := frozenBlock (by omega : 0<n)
  have hD := (activation_natural (by omega : 0<n) block pat).1
  exact fun i r =>
    let y := labels.getD (physicalLabelIndex hn pat i r) P
    (⟨if y<P then 0 else min (activationNum block pat) (activationDen block pat-1),by
      split
      · exact hD
      · change min (activationNum block pat) (activationDen block pat-1) < activationDen block pat
        have h := min_le_right (activationNum block pat) (activationDen block pat-1)
        omega⟩,residueNat P (if y<P then y else 0))


/-- The representative used for physical counts is score-equivalent to
the original token at every reachable label history. This avoids the
false claim that an arbitrary sentinel is attainable when a=D. -/
theorem physicalPatternBank_slot {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (pat : PatternMenu (frozenG n))
    (bank : PatternBank P (frozenBlock (by omega : 0<n)) pat)
    (i : Fin n) (r : Fin (exactRows (frozenBlock (by omega : 0<n)) pat
      (frozenBlock (by omega : 0<n) i))) (z : Fin P) :
    projectToken (activationNum (frozenBlock (by omega : 0<n)) pat) z
      (physicalPatternBank hn pat (physicalLabelHistory hn pat bank) i r)=
    projectToken (activationNum (frozenBlock (by omega : 0<n)) pat) z (bank i r) := by
  let block := frozenBlock (by omega : 0<n)
  let a := activationNum block pat
  let D := activationDen block pat
  let t := bank i r
  have ht : t.1.val < D := t.1.isLt
  have hD : 0<D := (activation_natural (by omega : 0<n) block pat).1
  have h := physicalLabelHistory_get hn pat bank i r
  change (physicalLabelHistory hn pat bank).getD (physicalLabelIndex hn pat i r) P=
    encodePhysicalToken a t at h
  unfold physicalPatternBank projectToken
  dsimp only
  change (if (if (physicalLabelHistory hn pat bank).getD (physicalLabelIndex hn pat i r) P < P
      then 0 else min a (D-1)) < a then
      some (z - residueNat P (if (physicalLabelHistory hn pat bank).getD (physicalLabelIndex hn pat i r) P < P
        then (physicalLabelHistory hn pat bank).getD (physicalLabelIndex hn pat i r) P else 0))
      else none) = (if t.1.val < a then some (z-t.2) else none)
  rw [h]
  by_cases ha : t.1.val < a
  · have ha0 : 0<a := by omega
    have hy := t.2.isLt
    have he : residueNat P t.2.val=t.2 := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hy
    simp [encodePhysicalToken,projectToken,ha,ha0,hy,he]
  · have ham : a≤D-1 := by omega
    simp [encodePhysicalToken,projectToken,ha,min_eq_left ham]

#print axioms physicalPatternBank_slot

-- This is the frozen integer direct test, not a new real comparison.
private def physicalDirect {n : ℕ} (hn : 2^256≤n) (pat : PatternMenu (frozenG n)) : Bool :=
  let block := frozenBlock (by omega : 0<n)
  let nd := rawActivation block pat
  decide (286180000*nd.2*2^28*(n:Int)≤
    10000000000*nd.1*(totalA block pat+totalE block pat-totalD block pat))

private def physicalPatternCounts {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n)) (labels : List ℕ) : ℕ×ℕ×ℕ :=
  let block := frozenBlock (by omega : 0<n)
  let seed := combineSeed block pat x (physicalPatternBank hn pat labels)
  let a := activationNum block pat
  let B := digitWidth block pat
  let H := exactHeight P B
  let v := fun i=>(c i:Fin P)
  (highCount a H B v pat seed,lowCount a B v pat seed,matchCount a H B v pat seed)

def physicalPatternSpec {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n)) : PatternSpec where
  odds := List.replicate (physicalLabelCount hn pat)
    ⟨activationNum (frozenBlock (by omega : 0<n)) pat,
     activationDen (frozenBlock (by omega : 0<n)) pat⟩
  samples := 2^Stage49.Randomness.digits n
  matchMenu labels :=
    let counts := physicalPatternCounts hn c x pat labels
    let direct := physicalDirect hn pat
    let C := frozenEntryCap n
    if C<counts.1 ∨ C<counts.2.1 ∨ (direct=true ∧ C<counts.2.2) then none
    else some (counts.2.2,direct)

-- The returned list is precisely the lexicographically ordered menu.
-- Alias-bank failure is handled by the enclosing CandidateSpec.patterns,
-- before this numerical list is consumed.  Empty menus remain some(0,_).
def physicalPatternSpecs {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) : List PatternSpec :=
  (frozenPatterns (frozenG n)).map (physicalPatternSpec hn c x)

private theorem matchCount_le_product {P D n g : ℕ} [NeZero P]
    {R : Fin g→ℕ} {block : Fin n→Fin g} (a H B : ℕ) (c : Fin n→Fin P)
    (pat : PatternMenu g) (seed : WholeSeed P D R block) :
    matchCount a H B c pat seed≤highCount a H B c pat seed*lowCount a B c pat seed := by
  let X : Finset (Fin H×RowTuple R) := univ.filter (fun v=>passing a B v.1.val c pat false seed v.2)
  let Y : Finset (Fin B×RowTuple R) := univ.filter (fun v=>passing a B v.1.val c pat true seed v.2)
  let Z : Finset (Fin H×Fin B×RowTuple R) := univ.filter (fun v=>
    passing a B v.1.val c pat false seed v.2.2 ∧ passing a B v.2.1.val c pat true seed v.2.2)
  have hX : X.card=highCount a H B c pat seed := by
    rw [Finset.card_eq_sum_ones]
    simp only [X,highCount,Finset.sum_filter]
  have hY : Y.card=lowCount a B c pat seed := by
    rw [Finset.card_eq_sum_ones]
    simp only [Y,lowCount,Finset.sum_filter]
  have hZ : Z.card=matchCount a H B c pat seed := by
    rw [Finset.card_eq_sum_ones]
    simp only [Z,matchCount,Finset.sum_filter]
  rw [←hX,←hY,←hZ,←Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun v : Fin H×Fin B×RowTuple R=>((v.1,v.2.2),(v.2.1,v.2.2)))
  · intro v hv
    have h := (mem_filter.mp hv).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.1⟩,mem_filter.mpr ⟨mem_univ _,h.2⟩⟩
  · intro v _ w _ e
    exact Prod.ext (congrArg (fun z : (Fin H×RowTuple R)×(Fin B×RowTuple R)=>z.1.1) e)
      (Prod.ext (congrArg (fun z : (Fin H×RowTuple R)×(Fin B×RowTuple R)=>z.2.1) e)
        (congrArg (fun z : (Fin H×RowTuple R)×(Fin B×RowTuple R)=>z.1.2) e))

/-- A returned rank menu already passed the actual integer emission
and direct guards.  This bound follows from those guards, rather than
being supplied as an extra assumption about a favorable history. -/
theorem physicalRankMenu_bound {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n))
    (labels : List ℕ) (d : ℕ) (direct : Bool)
    (h : (physicalPatternSpec hn c x pat).matchMenu labels=some (d,direct)) :
    d≤2^n ∧ (direct=true→d≤frozenEntryCap n) := by
  let block := frozenBlock (by omega : 0<n)
  let counts := physicalPatternCounts hn c x pat labels
  let C := frozenEntryCap n
  change (if C<counts.1 ∨ C<counts.2.1 ∨ (physicalDirect hn pat=true ∧ C<counts.2.2)
    then none else some (counts.2.2,physicalDirect hn pat))=some (d,direct) at h
  split at h
  · contradiction
  · rename_i hg
    have he := Option.some.inj h
    have hd : counts.2.2=d := congrArg Prod.fst he
    have hdir : physicalDirect hn pat=direct := congrArg Prod.snd he
    have hhi : counts.1≤C := le_of_not_gt (fun e=>hg (Or.inl e))
    have hlo : counts.2.1≤C := le_of_not_gt (fun e=>hg (Or.inr (Or.inl e)))
    have hc : counts.2.2≤counts.1*counts.2.1 := by
      exact matchCount_le_product _ _ _ _ _ _
    refine ⟨?_,?_⟩
    · rw [←hd]
      exact (hc.trans (Nat.mul_le_mul hhi hlo)).trans (frozenContribution_bound n hn).2
    · intro htrue
      rw [←hd]
      exact le_of_not_gt (fun e=>hg (Or.inr (Or.inr ⟨hdir.trans htrue,e⟩)))

/-- Numerical part of the existing MenuBounds.tables, on the actual
ordered pattern list. The disjunction for d=0 is precisely the
zero-menu interface correction in the controlling handoff.  No rank
is sampled in that case; rejection is NOT substituted for continuation. -/
theorem physicalPatternMenus_bound {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (w bits : ℕ) :
    (physicalPatternSpecs hn c x).length≤frozenJ n ∧
    ∀ p∈physicalPatternSpecs hn c x,
      p.odds.length≤n*frozenZ n ∧ p.samples≤2^Stage49.Randomness.digits n ∧
      (∀ o∈p.odds,0<o.den ∧ 2^w%o.den≤2^(2*(n+bits))) ∧
      (∀ xs d direct,p.matchMenu xs=some (d,direct)→d=0 ∨ 2^w%d≤2^(2*(n+bits))) := by
  constructor
  · simp [physicalPatternSpecs,frozenJ]
  · intro p hp
    obtain ⟨pat,_,rfl⟩ := List.mem_map.mp hp
    refine ⟨?_,le_rfl,?_,?_⟩
    · simpa [physicalPatternSpec,physicalLabelCount] using frozenLabelSlots_bound hn pat
    · intro o ho
      change o∈List.replicate (physicalLabelCount hn pat)
        ⟨activationNum (frozenBlock (by omega : 0<n)) pat,
          activationDen (frozenBlock (by omega : 0<n)) pat⟩ at ho
      have he := List.eq_of_mem_replicate ho
      subst o
      obtain ⟨hD,hD'⟩ := frozenActivationDen_bound hn pat
      exact ⟨hD,(Nat.mod_lt _ hD).le.trans (hD'.trans (Nat.pow_le_pow_right (by decide) (by omega)))⟩
    · intro xs d direct hd
      by_cases hz : d=0
      · exact Or.inl hz
      · have h := (physicalRankMenu_bound hn c x pat xs d direct hd).1
        exact Or.inr ((Nat.mod_lt _ (Nat.pos_of_ne_zero hz)).le.trans
          (h.trans (Nat.pow_le_pow_right (by decide) (by omega))))


/-- Exact rank-plan length on a returned menu. The bound includes the
empty branch and the complete direct branch, not only sampled ranks. -/
def physicalRankDrawCount (n d : ℕ) (direct : Bool) : ℕ :=
  if d=0 then 0 else if direct then d else 2^Stage49.Randomness.digits n

theorem physicalRankDrawCount_bound {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n))
    (labels : List ℕ) (d : ℕ) (direct : Bool)
    (h : (physicalPatternSpec hn c x pat).matchMenu labels=some (d,direct)) :
    physicalRankDrawCount n d direct≤frozenEntryCap n := by
  unfold physicalRankDrawCount
  split
  · exact Nat.zero_le _
  · split
    · rename_i hd
      exact (physicalRankMenu_bound hn c x pat labels d direct h).2 hd
    · exact frozenSampleCount_bound n

/-- All physical patterns, including direct, sampled and empty ones:
the bound is obtained from the actual menu guards and frozen cap. -/
theorem physicalRankDrawCount_total {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n)
    (labels : PatternMenu (frozenG n)→List ℕ) :
    (∑ pat : PatternMenu (frozenG n),
      match (physicalPatternSpec hn c x pat).matchMenu (labels pat) with
      | none => 0
      | some (d,isDirect) => physicalRankDrawCount n d isDirect)≤2^(2*n) := by
  have hcard : Fintype.card (PatternMenu (frozenG n))=frozenJ n := by
    exact (Fintype.card_congr (frozenMenu n)).symm.trans (Fintype.card_fin (frozenJ n))
  calc
    _ ≤ ∑ _pat : PatternMenu (frozenG n),frozenEntryCap n := by
      apply sum_le_sum
      intro pat _
      cases h : (physicalPatternSpec hn c x pat).matchMenu (labels pat) with
      | none => exact Nat.zero_le _
      | some v =>
        rcases v with ⟨d,isDirect⟩
        exact physicalRankDrawCount_bound hn c x pat (labels pat) d isDirect h
    _ = frozenJ n*frozenEntryCap n := by simp [hcard,nsmul_eq_mul]
    _ ≤ _ := (frozenContribution_bound n hn).1

#print axioms physicalRankDrawCount_bound
#print axioms physicalRankDrawCount_total


/-! Weighted packet realization. The proof-side rank enumeration expands
the finite matched index set, sorted by exactly the integer row key,
then high digit, then low digit. The RAM uses the run intervals instead.
Each duplicate frequency has its own rank and is never deduplicated. -/
private def physicalRowKey {g : ℕ} {R : Fin g→ℕ} (row : RowTuple R) : ℕ :=
  (List.ofFn (fun b=> (R b,(row b).val))).foldl (fun k v=>k*v.1+v.2) 0

private def matchRows {P D n g : ℕ} [NeZero P]
    {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a H B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (seed : WholeSeed P D R block) : Finset (Fin H×Fin B×RowTuple R) :=
  univ.filter (fun v=>passing a B v.1.val c pat false seed v.2.2 ∧
    passing a B v.2.1.val c pat true seed v.2.2)

private def physicalMatchRows {P D n g : ℕ} [NeZero P]
    {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a H B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (seed : WholeSeed P D R block) : List (Fin H×Fin B×RowTuple R) :=
  (matchRows a H B c pat seed).toList.mergeSort (fun v w=>decide
    ((physicalRowKey v.2.2*H+v.1.val)*B+v.2.1.val ≤
      (physicalRowKey w.2.2*H+w.1.val)*B+w.2.1.val))

private theorem physicalMatchRows_length {P D n g : ℕ} [NeZero P]
    {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a H B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (seed : WholeSeed P D R block) :
    (physicalMatchRows a H B c pat seed).length=matchCount a H B c pat seed := by
  simp only [physicalMatchRows,List.length_mergeSort,Finset.length_toList,matchRows]
  rw [Finset.card_eq_sum_ones]
  simp only [matchCount,Finset.sum_filter]

/-- Multiplicity for the two digits, with the same bank used in the
rank list. In particular, a rank that exists proves positivity. -/
private def paymentMultiplicity {P D n g : ℕ} [NeZero P]
    {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a B h l : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (seed : WholeSeed P D R block) : ℕ :=
  (univ.filter (fun row : RowTuple R=>
    passing a B h c pat false seed row ∧ passing a B l c pat true seed row)).card

private theorem paymentMultiplicity_pos {P D n g : ℕ} [NeZero P]
    {R : Fin g→ℕ} {block : Fin n→Fin g}
    (a H B : ℕ) (c : Fin n→Fin P) (pat : PatternMenu g)
    (seed : WholeSeed P D R block) (rank : ℕ)
    (v : Fin H×Fin B×RowTuple R)
    (h : (physicalMatchRows a H B c pat seed)[rank]?=some v) :
    0<paymentMultiplicity a B v.1.val v.2.1.val c pat seed := by
  have hv := List.mem_of_getElem? h
  rw [physicalMatchRows,List.mem_mergeSort,Finset.mem_toList,matchRows,mem_filter] at hv
  exact card_pos.mpr ⟨v.2.2,mem_filter.mpr ⟨mem_univ _,hv.2⟩⟩

/-- Proof data for one actual nonzero contribution. The inequalities
are proved by the constructor below, not hypotheses on the history. -/
structure PhysicalPayment (n : ℕ) where
  frequency : ℕ
  factor : ℕ
  denominator : ℕ
  denPositive : 0<denominator
  factorBound : factor≤2^n

private def physicalRankPayment {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n))
    (labels : List ℕ) (rank : ℕ) : Option (PhysicalPayment n) := by
  let block := frozenBlock (by omega : 0<n)
  let seed := combineSeed block pat x (physicalPatternBank hn pat labels)
  let a := activationNum block pat
  let B := digitWidth block pat
  let H := exactHeight P B
  let w := fun i=>(c i:Fin P)
  exact match h : (physicalPatternSpec hn c x pat).matchMenu labels with
  | none => none
  | some (d,isDirect) =>
    let rows := physicalMatchRows a H B w pat seed
    match hr : rows[rank]? with
    | none => none
    | some v =>
      let k := v.1.val*B+v.2.1.val
      if hk : k < P then
        if pat=roundedMenu block (frozenBlock_pos hn) (vector c x ⟨k,hk⟩) then
          let mu := paymentMultiplicity a B v.1.val v.2.1.val w pat seed
          let draws := if isDirect then 1 else 2^Stage49.Randomness.digits n
          let factor := if isDirect then 1 else d
          some ⟨k,factor,P*draws*mu,
            Nat.mul_pos (Nat.mul_pos (NeZero.pos P) (by dsimp [draws]; split <;> positivity))
              (paymentMultiplicity_pos a H B w pat seed rank v hr),
            by
              dsimp [factor]
              split
              · exact Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < (2:ℕ)))
              · exact (physicalRankMenu_bound hn c x pat labels d isDirect h).1⟩
        else none
      else none

private def paymentExponents {P n : ℕ} (c : Fin n→ℕ) (x : Phase P n) (k : ℕ) : List Int :=
  List.ofFn (fun i=> ((x i).val:Int)+(k:Int)*((c i%P:ℕ):Int))

private def physicalRankPacket {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n))
    (labels : List ℕ) (rank rho : ℕ) : IPair :=
  match physicalRankPayment hn c x pat labels rank with
  | none => 0
  | some v => weightedPacket (8*n+32) P (-(v.frequency:Int)*((rho%P:ℕ):Int))
      (paymentExponents c x v.frequency) v.factor v.denominator

private def physicalRankIdeal {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n))
    (labels : List ℕ) (rank rho : ℕ) : ℂ :=
  match physicalRankPayment hn c x pat labels rank with
  | none => 0
  | some v => weightedIdeal P (-(v.frequency:Int)*((rho%P:ℕ):Int))
      (paymentExponents c x v.frequency) v.factor v.denominator

private def paymentError (n : ℕ) : ℝ :=
  (2:ℝ)^(2*n)*((n:ℝ)+1)*3^n/(2:ℝ)^(8*n+32)+1/(2:ℝ)^(8*n+32)

/-- Per-rank error for the exact frozen exponents and weight, including
zero-pay invalid or ineligible ranks. No numerical assumption about
a selected history is required. -/
theorem physicalRankPacket_accuracy {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n))
    (labels : List ℕ) (rank rho : ℕ) :
    ‖decodeQ (8*n+32) (physicalRankPacket hn c x pat labels rank rho)-
      physicalRankIdeal hn c x pat labels rank rho‖≤paymentError n := by
  unfold physicalRankPacket physicalRankIdeal
  cases h : physicalRankPayment hn c x pat labels rank with
  | none =>
    have hz : decodeQ (8*n+32) (0:IPair)=0 := by apply Complex.ext <;> simp [decodeQ]
    rw [hz,sub_zero,norm_zero]
    unfold paymentError
    positivity
  | some v =>
    have hq : 160≤8*n+32 := by omega
    have hp : (0:Int)<P := by exact_mod_cast NeZero.pos P
    have hd : (0:Int)<v.denominator := by exact_mod_cast v.denPositive
    have e := weightedPacket_accuracy (8*n+32) hq P
      (-(v.frequency:Int)*((rho%P:ℕ):Int)) hp (paymentExponents c x v.frequency)
      v.factor v.denominator hd
    have len : (paymentExponents c x v.frequency).length=n := by simp [paymentExponents]
    rw [len] at e
    have hf : v.factor≤2^(2*n) := v.factorBound.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hfr : (v.factor:ℝ)≤(2:ℝ)^(2*n) := by exact_mod_cast hf
    have hd1 : (1:ℝ)≤v.denominator := by exact_mod_cast (Nat.succ_le_of_lt v.denPositive)
    have hratio : |(v.factor:ℝ)/(v.denominator:ℝ)|≤(2:ℝ)^(2*n) := by
      rw [abs_of_nonneg (by positivity)]
      apply le_trans _ hfr
      exact div_le_self (by positivity) hd1
    apply e.trans
    unfold paymentError
    refine add_le_add ?_ le_rfl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio (by positivity))
        (by positivity)) (by positivity)

/-- Totalized rank list: for reachable histories this is the isDirect
range or the actual sampled ranks. Padding only concerns unreachable
lists, and is not used to infer a tape or correctness result. -/
private def physicalHistoryRanks {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n))
    (h : PatternHistory) : List ℕ :=
  match (physicalPatternSpec hn c x pat).matchMenu h.1 with
  | none => []
  | some (d,isDirect) => List.ofFn (fun j : Fin (physicalRankDrawCount n d isDirect)=>
      if isDirect then j.val else h.2.getD j.val 0)

private theorem physicalHistoryRanks_length {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (pat : PatternMenu (frozenG n))
    (h : PatternHistory) :
    (physicalHistoryRanks hn c x pat h).length=
      match (physicalPatternSpec hn c x pat).matchMenu h.1 with
      | none => 0
      | some (d,isDirect) => physicalRankDrawCount n d isDirect := by
  unfold physicalHistoryRanks
  split <;> simp

private abbrev PaymentIndex {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n)
    (history : PatternMenu (frozenG n)→PatternHistory) :=
  Σ pat : PatternMenu (frozenG n),Fin (physicalHistoryRanks hn c x pat (history pat)).length

private theorem paymentIndex_bound {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n)
    (history : PatternMenu (frozenG n)→PatternHistory) :
    Fintype.card (PaymentIndex hn c x history)≤2^(2*n) := by
  simp only [PaymentIndex,Fintype.card_sigma,Fintype.card_fin,physicalHistoryRanks_length]
  exact physicalRankDrawCount_total hn c x (fun pat=>(history pat).1)

/-- Integer checksum sum, retaining all sampled multiplicities. -/
def physicalChecksumPacket {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n)
    (history : PatternMenu (frozenG n)→PatternHistory) (rho : ℕ) : IPair :=
  ∑ j : PaymentIndex hn c x history, physicalRankPacket hn c x j.1 (history j.1).1
    ((physicalHistoryRanks hn c x j.1 (history j.1)).get j.2) rho

def physicalChecksumIdeal {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n)
    (history : PatternMenu (frozenG n)→PatternHistory) (rho : ℕ) : ℂ :=
  ∑ j : PaymentIndex hn c x history, physicalRankIdeal hn c x j.1 (history j.1).1
    ((physicalHistoryRanks hn c x j.1 (history j.1)).get j.2) rho

private theorem decodeQ_sum {I : Type*} (q : ℕ) (S : Finset I) (f : I→IPair) :
    decodeQ q (∑ i∈S,f i)=∑ i∈S,decodeQ q (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => apply Complex.ext <;> simp [decodeQ]
  | insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,←ih]
    change decodeAt ((2:ℝ)^q) (addPair (f i) (∑ j∈S,f j))=_
    exact decodeAt_add _ _ _

/-- The complete dyadic checksum error. Actual per-pattern guards prove
the size of the sum and positivity of every nonzero weight denominator.
This is independent of probabilistic goodness. -/
theorem physicalChecksumPacket_accuracy {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n)
    (history : PatternMenu (frozenG n)→PatternHistory) (rho : ℕ) :
    ‖decodeQ (8*n+32) (physicalChecksumPacket hn c x history rho)-
      physicalChecksumIdeal hn c x history rho‖≤
      1/(2:ℝ)^(n+32)+1/(2:ℝ)^(6*n+32) := by
  unfold physicalChecksumPacket physicalChecksumIdeal
  rw [decodeQ_sum]
  have e := sum_packet_error
    (fun j : PaymentIndex hn c x history=>decodeQ (8*n+32)
      (physicalRankPacket hn c x j.1 (history j.1).1
        ((physicalHistoryRanks hn c x j.1 (history j.1)).get j.2) rho))
    (fun j : PaymentIndex hn c x history=>physicalRankIdeal hn c x j.1 (history j.1).1
      ((physicalHistoryRanks hn c x j.1 (history j.1)).get j.2) rho)
    (paymentError n) (fun j=>physicalRankPacket_accuracy hn c x j.1 (history j.1).1 _ rho)
  have hc : (Fintype.card (PaymentIndex hn c x history):ℝ)≤(2:ℝ)^(2*n) := by
    exact_mod_cast paymentIndex_bound hn c x history
  exact e.trans ((mul_le_mul_of_nonneg_right hc (by unfold paymentError; positivity)).trans
    (weighted_budget n))


/-! Four actual group inputs, using the original-index cut flags and
the two floor-boundary tails. No partition certificate is requested
from the caller of the numerical residual theorem. -/
private def aliasGroupOf {n : ℕ} (cut : List Bool) (i : Fin n) : Fin 4 :=
  if i.val < 2*Stage49.RAM.middle n then
    if cut.getD i.val false then 0 else 1
  else if i.val < n/2+Stage49.RAM.middle n then 2 else 3

private def physicalAliasItems {P n : ℕ} (c : Fin n→ℕ) (x : Phase P n)
    (cut : List Bool) (b : Fin 4) : List (AliasKey×Int) :=
  ((univ.filter (fun i : Fin n=>aliasGroupOf cut i=b)).sort (·≤·)).map
    (fun i=>(((c i:Int),((c i%P:ℕ):Int)),((x i).val:Int)))

private theorem physicalAliasItems_length {P n : ℕ} (c : Fin n→ℕ) (x : Phase P n)
    (cut : List Bool) :
    (physicalAliasItems c x cut 0).length+(physicalAliasItems c x cut 1).length+
      (physicalAliasItems c x cut 2).length+(physicalAliasItems c x cut 3).length=n := by
  have h : (∑ b : Fin 4,(physicalAliasItems c x cut b).length)=n := by
    simp only [physicalAliasItems,List.length_map,Finset.length_sort]
    exact blockSize_sum (aliasGroupOf (n:=n) cut)
  simpa [Fin.sum_univ_succ,add_assoc] using h

def physicalAliasPacket {P n : ℕ} (c : Fin n→ℕ) (x : Phase P n)
    (cut : List Bool) (names : Finset AliasName) : IPair :=
  fourPacket (8*n+32) P (physicalAliasItems c x cut 0)
    (physicalAliasItems c x cut 1) (physicalAliasItems c x cut 2)
    (physicalAliasItems c x cut 3) names

def physicalAliasIdeal {P n : ℕ} (c : Fin n→ℕ) (x : Phase P n)
    (cut : List Bool) (names : Finset AliasName) : ℂ :=
  idealSelected names (aliasTerms (8*n+32) P
    (fourItems (physicalAliasItems c x cut 0) (physicalAliasItems c x cut 1)
      (physicalAliasItems c x cut 2) (physicalAliasItems c x cut 3)))

theorem physicalAliasPacket_accuracy {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (cut : List Bool) (names : Finset AliasName) :
    ‖decodeQ (8*n+32) (physicalAliasPacket c x cut names)-
      physicalAliasIdeal c x cut names‖≤
      1/(2:ℝ)^(5*n+32)+1/(2:ℝ)^(8*n+32) := by
  have len := physicalAliasItems_length c x cut
  have h := fourPacket_frozen_accuracy (P:Int) (by exact_mod_cast NeZero.pos P)
    (physicalAliasItems c x cut 0) (physicalAliasItems c x cut 1)
    (physicalAliasItems c x cut 2) (physicalAliasItems c x cut 3) names
    (by rw [len]; exact hn)
  dsimp only at h
  rw [len] at h
  exact h

/-- Both sides of the actual residual use the same tied weights, phase,
cut and history. The bound is uniform over the distinct selected
four-map names, not conditioned on a successful alias sample. -/
def physicalResidualPacket {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (cut : List Bool) (names : Finset AliasName)
    (history : PatternMenu (frozenG n)→PatternHistory) (rho : ℕ) : IPair :=
  physicalAliasPacket c x cut names-physicalChecksumPacket hn c x history rho

def physicalResidualIdeal {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (cut : List Bool) (names : Finset AliasName)
    (history : PatternMenu (frozenG n)→PatternHistory) (rho : ℕ) : ℂ :=
  physicalAliasIdeal c x cut names-physicalChecksumIdeal hn c x history rho

/-- Complete numerical residual error, using the certified alias and
weighted budgets. The proof uses no assumed cap or denominator bound:
those are obtained from the actual menu and rank construction. -/
theorem physicalResidualPacket_accuracy {P n : ℕ} [NeZero P] (hn : 2^256≤n)
    (c : Fin n→ℕ) (x : Phase P n) (cut : List Bool) (names : Finset AliasName)
    (history : PatternMenu (frozenG n)→PatternHistory) (rho : ℕ) :
    ‖decodeQ (8*n+32) (physicalResidualPacket hn c x cut names history rho)-
      physicalResidualIdeal hn c x cut names history rho‖≤1/(2:ℝ)^30 := by
  have ha := physicalAliasPacket_accuracy hn c x cut names
  have hb := physicalChecksumPacket_accuracy hn c x history rho
  have e := residual_packet_accuracy ((2:ℝ)^(8*n+32)) _ _ _ _ _ _ ha hb
  have tiny (m : ℕ) : 1/(2:ℝ)^(m+32)≤1/(2:ℝ)^32 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 32≤m+32 by omega))
  have h1 := tiny (5*n)
  have h2 := tiny (8*n)
  have h3 := tiny n
  have h4 := tiny (6*n)
  change ‖decodeQ (8*n+32) (physicalResidualPacket hn c x cut names history rho)-
    physicalResidualIdeal hn c x cut names history rho‖≤_ at e
  exact e.trans (by norm_num at h1 h2 h3 h4 ⊢; linarith only [h1,h2,h3,h4])

#print axioms physicalAliasPacket_accuracy
#print axioms physicalResidualPacket_accuracy

#print axioms physicalMatchRows_length
#print axioms paymentMultiplicity_pos
#print axioms physicalRankPacket_accuracy
#print axioms physicalChecksumPacket_accuracy

#print axioms physicalRankMenu_bound
#print axioms physicalPatternMenus_bound

#print axioms actual_tables
#print axioms actual_table_mean

#print axioms actual_realizes

#print axioms actual_grid_eval
#print axioms actual_grid_counts
end
end GateB.Numerics
