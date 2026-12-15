import PacketChar51
import PacketError51

/-! Exact packet_map fibre denotation and mathematical error of packets.
The proof-only list enumerates masks, NOT the physical algorithm.
It preserves multiplicities even when both arms reach the same key.
K may be the tuple of group keys (integer weight, integer residue sum);
no modular carry is dropped in the packed key. -/
namespace GateB.Numerics
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure AliasTerm (K : Type*) where
  key : K
  raw : IPair
  ideal : ℂ

def advanceTerm {K : Type*} [AddCommGroup K] (w : K) (a : IPair) (b : ℂ)
    (t : AliasTerm K) : AliasTerm K :=
  ⟨t.key+w,mulPair a t.raw,b*t.ideal⟩

/-- Tail is the previously processed prefix (reverse chronological
input list). Both arms extend every mask, including collisions. -/
def aliasTerms {K : Type*} [AddCommGroup K] (q : ℕ) (p : Int) :
    List (K × Int) → List (AliasTerm K)
  | [] => [⟨0,(1,0),1⟩]
  | (w,x)::L =>
    let T := aliasTerms q p L
    T.map (advanceTerm 0 (packetScale q,0) 1) ++
      T.map (advanceTerm w (charQ q x p) (unitChar x p))

def rawAt {K : Type*} [DecidableEq K] (k : K) (T : List (AliasTerm K)) : IPair :=
  (T.map (fun t=>if t.key=k then t.raw else 0)).sum

def aliasFibre {K : Type*} [AddCommGroup K] [DecidableEq K] (q : ℕ) (p : Int) :
    List (K × Int) → K → IPair
  | [],k => if k=0 then (1,0) else 0
  | (w,x)::L,k => addPair (mulPair (packetScale q,0) (aliasFibre q p L k))
      (mulPair (charQ q x p) (aliasFibre q p L (k-w)))

private theorem pair_add_eq (a b : IPair) : addPair a b=a+b := rfl
private theorem pair_mul_add (a b c : IPair) :
    mulPair a (b+c)=mulPair a b+mulPair a c := by
  apply Prod.ext <;> simp [mulPair] <;> ring
private theorem pair_mul_zero (a : IPair) : mulPair a 0=0 := by
  apply Prod.ext <;> simp [mulPair]

theorem rawAt_advance {K : Type*} [AddCommGroup K] [DecidableEq K] (k w : K)
    (a : IPair) (b : ℂ) (T : List (AliasTerm K)) :
    rawAt k (T.map (advanceTerm w a b))=mulPair a (rawAt (k-w) T) := by
  induction T with
  | nil => simp [rawAt,pair_mul_zero]
  | cons t T ih =>
    simp only [rawAt,List.map_cons,List.sum_cons] at ih ⊢
    change (if t.key+w=k then mulPair a t.raw else 0)+
      rawAt k (T.map (advanceTerm w a b)) =
      mulPair a ((if t.key=k-w then t.raw else 0)+rawAt (k-w) T)
    change rawAt k (T.map (advanceTerm w a b))=mulPair a (rawAt (k-w) T) at ih
    rw [ih,pair_mul_add]
    by_cases h : t.key=k-w
    · have e : t.key+w=k := eq_sub_iff_add_eq.mp h
      simp only [if_pos h,if_pos e]
    · have e : t.key+w≠k := fun h' => h (eq_sub_iff_add_eq.mpr h')
      simp only [if_neg h,if_neg e,pair_mul_zero]

/-- Exact integer map recurrence equals the fibre numerator of the
complete mask family. In particular collided keys add, not overwrite. -/
theorem aliasFibre_identity {K : Type*} [AddCommGroup K] [DecidableEq K]
    (q : ℕ) (p : Int) (L : List (K × Int)) (k : K) :
    aliasFibre q p L k=rawAt k (aliasTerms q p L) := by
  induction L generalizing k with
  | nil =>
    simp [aliasFibre,aliasTerms,rawAt,eq_comm]
  | cons wx L ih =>
    rw [aliasFibre,aliasTerms,pair_add_eq,ih k,ih (k-wx.1)]
    let U := (aliasTerms q p L).map (advanceTerm 0 (packetScale q,0) 1)
    let V := (aliasTerms q p L).map (advanceTerm wx.1 (charQ q wx.2 p) (unitChar wx.2 p))
    have hcat : rawAt k (U ++ V)=rawAt k U+rawAt k V := by
      simp only [rawAt,List.map_append,List.sum_append]
    change _ = rawAt k (U ++ V)
    rw [hcat]
    dsimp only [U,V]
    rw [rawAt_advance,rawAt_advance,sub_zero]

theorem aliasTerms_length {K : Type*} [AddCommGroup K] (q : ℕ) (p : Int)
    (L : List (K × Int)) : (aliasTerms q p L).length=2^L.length := by
  induction L with
  | nil => simp [aliasTerms]
  | cons wx L ih =>
    simp only [aliasTerms,List.length_append,List.length_map,List.length_cons,ih,pow_succ]
    omega

private theorem packetScale_real (q : ℕ) : (packetScale q:ℝ)=(2:ℝ)^q := by
  unfold packetScale
  push_cast
  rfl

private theorem decode_packetScale (q : ℕ) :
    decodeAt ((2:ℝ)^q) (packetScale q,0)=1 := by
  apply Complex.ext <;> simp [decodeAt,packetScale_real,show (2:ℝ)^q≠0 by positivity]

/-- Per-mask product invariant for the exact (unrounded) map arms. -/
theorem aliasTerm_accuracy {K : Type*} [AddCommGroup K] (q : ℕ)
    (hq : 160≤q) (p : Int) (hp : 0<p) (L : List (K × Int))
    (t : AliasTerm K) (ht : t∈aliasTerms q p L) :
    ‖t.ideal‖=1 ∧
    ‖decodeAt (((2:ℝ)^q)^L.length) t.raw‖≤2^L.length ∧
    ‖decodeAt (((2:ℝ)^q)^L.length) t.raw-t.ideal‖≤
      (L.length:ℝ)*2^L.length/(2:ℝ)^q := by
  induction L generalizing t with
  | nil =>
    simp only [aliasTerms,List.mem_singleton] at ht
    subst t
    have e : decodeAt 1 (1,0)=(1:ℂ) := by apply Complex.ext <;> norm_num [decodeAt]
    change ‖(1:ℂ)‖=1 ∧ ‖decodeAt 1 (1,0)‖≤1 ∧ ‖decodeAt 1 (1,0)-1‖≤0
    rw [e]
    simp
  | cons wx L ih =>
    let Q := (2:ℝ)^q
    have Qp : 0<Q := by positivity
    have Q1 : 1≤Q := one_le_pow₀ (by norm_num)
    have aux (w : K) (a : IPair) (b : ℂ) (ha : ‖decodeAt Q a‖≤2)
        (hb : ‖b‖=1) (he : ‖decodeAt Q a-b‖≤1/Q)
        (u : AliasTerm K) (hu : u∈aliasTerms q p L) :
        ‖(advanceTerm w a b u).ideal‖=1 ∧
        ‖decodeAt (Q^(L.length+1)) (advanceTerm w a b u).raw‖≤2^(L.length+1) ∧
        ‖decodeAt (Q^(L.length+1)) (advanceTerm w a b u).raw-(advanceTerm w a b u).ideal‖≤
          ((L.length:ℝ)+1)*2^(L.length+1)/Q := by
      obtain ⟨hn,hn',err⟩ := ih u hu
      let A := decodeAt (Q^L.length) u.raw
      let B := u.ideal
      change ‖A‖≤_ at hn'
      change ‖A-B‖≤_ at err
      change ‖b*B‖=1 ∧ ‖decodeAt (Q^(L.length+1)) (mulPair a u.raw)‖≤_ ∧
        ‖decodeAt (Q^(L.length+1)) (mulPair a u.raw)-b*B‖≤_
      simp only [pow_succ',decodeAt_mul]
      refine ⟨by rw [norm_mul,hb];simp [B,hn],?_,?_⟩
      · rw [norm_mul]
        exact mul_le_mul ha hn' (norm_nonneg _) (by norm_num)
      · change ‖decodeAt Q a*A-b*B‖≤_
        rw [show decodeAt Q a*A-b*B=(decodeAt Q a-b)*A+b*(A-B) by ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul,hb,one_mul]
        have h1 := mul_le_mul he hn' (norm_nonneg _) (by positivity : 0≤1/Q)
        have eq : (1/Q)*2^L.length+(L.length:ℝ)*2^L.length/Q=
            ((L.length:ℝ)+1)*2^L.length/Q := by ring
        refine (add_le_add h1 err).trans ?_
        rw [eq]
        have h : ((L.length:ℝ)+1)*2^L.length/Q≥0 := by positivity
        calc
          _ = 1*(((L.length:ℝ)+1)*2^L.length/Q) := by rw [one_mul]
          _ ≤ 2*(((L.length:ℝ)+1)*2^L.length/Q) :=
            mul_le_mul_of_nonneg_right (by norm_num) h
          _ = _ := by ring
    simp only [aliasTerms,List.mem_append,List.mem_map] at ht
    obtain ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ := ht
    · have h := aux 0 (packetScale q,0) 1
        (by rw [decode_packetScale];norm_num) (by simp)
        (by rw [decode_packetScale,sub_self,norm_zero];positivity) u hu
      simpa [Q] using h
    · have he : ‖decodeAt Q (charQ q wx.2 p)-unitChar wx.2 p‖≤1/Q :=
        charQ_accuracy q hq wx.2 p hp
      have hδ : 1/Q≤1 := (div_le_one Qp).mpr Q1
      have h : ‖decodeAt Q (charQ q wx.2 p)‖≤2 := by
        have t := norm_add_le (decodeAt Q (charQ q wx.2 p)-unitChar wx.2 p) (unitChar wx.2 p)
        rw [sub_add_cancel,unitChar_norm] at t
        linarith
      simpa [Q] using aux wx.1 _ _ h (unitChar_norm wx.2 p) he u hu

def rawSelected {K : Type*} [DecidableEq K] (F : Finset K) (T : List (AliasTerm K)) : IPair :=
  (T.map (fun t=>if t.key∈F then t.raw else 0)).sum

def idealSelected {K : Type*} [DecidableEq K] (F : Finset K) (T : List (AliasTerm K)) : ℂ :=
  (T.map (fun t=>if t.key∈F then t.ideal else 0)).sum

/-- The deduplicated set of selected keys has no duplicated payment,
but every mask within its fibre is retained. -/
theorem selected_fibres_sum {K : Type*} [DecidableEq K] (F : Finset K)
    (T : List (AliasTerm K)) :
    (∑ k∈F,rawAt k T)=rawSelected F T := by
  induction T with
  | nil => simp [rawAt,rawSelected]
  | cons t T ih =>
    change (∑ k∈F, (if t.key=k then t.raw else (0:IPair))+rawAt k T) =
      (if t.key∈F then t.raw else (0:IPair))+rawSelected F T
    rw [sum_add_distrib,ih]
    apply congrArg (fun a : IPair => a+rawSelected F T)
    by_cases h : t.key∈F
    · rw [if_pos h]
      calc
        (∑ k∈F, if t.key=k then t.raw else (0:IPair)) =
            (if t.key=t.key then t.raw else (0:IPair)) := by
              apply Finset.sum_eq_single t.key
              · intro b hb ne
                exact if_neg (Ne.symm ne)
              · intro hn
                exact False.elim (hn h)
        _ = t.raw := if_pos rfl
    · rw [if_neg h]
      apply sum_eq_zero
      intro b hb
      have ne : t.key≠b := by
        intro e
        apply h
        rw [e]
        exact hb
      exact if_neg ne

theorem selected_sum_error {K : Type*} [DecidableEq K] (F : Finset K)
    (T : List (AliasTerm K)) (s δ : ℝ) (hδ : 0≤δ)
    (h : ∀ t∈T, ‖decodeAt s t.raw-t.ideal‖≤δ) :
    ‖decodeAt s (rawSelected F T)-idealSelected F T‖≤(T.length:ℝ)*δ := by
  have dz : decodeAt s (0:IPair)=0 := by apply Complex.ext <;> simp [decodeAt]
  induction T with
  | nil =>
    change ‖decodeAt s (0:IPair)-(0:ℂ)‖≤(0:ℝ)*δ
    rw [dz]
    simp
  | cons t T ih =>
    have ht := h t (by simp)
    have hT := ih (fun z hz=>h z (by simp [hz]))
    have e : ‖decodeAt s (if t.key∈F then t.raw else 0)-(if t.key∈F then t.ideal else 0)‖≤δ := by
      by_cases hh : t.key∈F
      · simpa [hh] using ht
      · simpa only [if_neg hh,dz,sub_self,norm_zero] using hδ
    change ‖decodeAt s ((if t.key∈F then t.raw else 0)+rawSelected F T)-
      ((if t.key∈F then t.ideal else 0)+idealSelected F T)‖≤_
    rw [←pair_add_eq,decodeAt_add,add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add e hT).trans_eq ?_)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

def selectedPacket {K : Type*} [AddCommGroup K] [DecidableEq K]
    (q : ℕ) (p : Int) (L : List (K × Int)) (F : Finset K) : IPair :=
  scalePair (∑ k∈F,aliasFibre q p L k) 1 ((packetScale q)^(L.length-1))

/-- One nearest rounding after selecting disjoint fibres. The packet
error counts every possible mask exactly once, before any RAM trace. -/
theorem selectedPacket_accuracy {K : Type*} [AddCommGroup K] [DecidableEq K]
    (q : ℕ) (hq : 160≤q) (p : Int) (hp : 0<p) (L : List (K × Int))
    (hn : 0<L.length) (F : Finset K) :
    ‖decodeQ q (selectedPacket q p L F)-idealSelected F (aliasTerms q p L)‖≤
      2^L.length*((L.length:ℝ)*2^L.length/(2:ℝ)^q)+1/(2:ℝ)^q := by
  let Q := (2:ℝ)^q
  have Qp : 0<Q := by positivity
  let T := aliasTerms q p L
  let raw := rawSelected F T
  have hraw : (∑ k∈F,aliasFibre q p L k)=raw := by
    simp_rw [aliasFibre_identity]
    exact selected_fibres_sum F T
  have er := selected_sum_error F T (Q^L.length) ((L.length:ℝ)*2^L.length/Q)
    (by positivity) (fun t ht=>(aliasTerm_accuracy q hq p hp L t ht).2.2)
  rw [aliasTerms_length] at er
  let d : Int := (packetScale q)^(L.length-1)
  have dp : 0<d := by dsimp [d]; unfold packetScale; positivity
  have rr := round_decodeAt raw (1:Int) d dp Q Qp
  have eqD : (d:ℝ)=Q^(L.length-1) := by
    dsimp only [d]
    rw [Int.cast_pow,packetScale_real]
  have eqQ : Q*(d:ℝ)=Q^L.length := by
    rw [eqD,←pow_succ']
    congr 1
    omega
  have unitD : decodeAt (d:ℝ) (1,0) =
      Complex.ofReal (((1:Int):ℝ)/(d:ℝ)) := by
    apply Complex.ext <;> simp [decodeAt]
  have unitMul : mulPair raw (1,0)=raw := by
    apply Prod.ext <;> simp [mulPair]
  have eq : decodeAt Q raw * Complex.ofReal (((1:Int):ℝ)/(d:ℝ)) =
      decodeAt (Q^L.length) raw := by
    rw [←unitD,←decodeAt_mul,unitMul,eqQ]
  rw [eq] at rr
  unfold selectedPacket
  rw [hraw]
  change ‖decodeAt Q (scalePair raw 1 ((packetScale q)^(L.length-1)))-idealSelected F T‖≤_
  push_cast at er
  change ‖decodeAt (Q^L.length) raw-idealSelected F T‖≤_ at er
  rw [show decodeAt Q (scalePair raw 1 ((packetScale q)^(L.length-1)))-idealSelected F T=
    (decodeAt Q (scalePair raw 1 ((packetScale q)^(L.length-1)))-decodeAt (Q^L.length) raw)+
    (decodeAt (Q^L.length) raw-idealSelected F T) by ring]
  exact (norm_add_le _ _).trans ((add_le_add rr er).trans_eq (by
    change 1/Q+2^L.length*((L.length:ℝ)*2^L.length/Q)=_
    rw [add_comm]))

/-- Subtraction at a common scale has no additional rounding. -/
theorem residual_packet_accuracy (Q : ℝ) (a b : IPair) (A B : ℂ) (e f : ℝ)
    (ha : ‖decodeAt Q a-A‖≤e) (hb : ‖decodeAt Q b-B‖≤f) :
    ‖decodeAt Q (a-b)-(A-B)‖≤e+f := by
  have eq : decodeAt Q (a-b)=decodeAt Q a-decodeAt Q b := by
    apply Complex.ext <;> simp [decodeAt,sub_div]
  rw [eq,show decodeAt Q a-decodeAt Q b-(A-B)=(decodeAt Q a-A)-(decodeAt Q b-B) by ring]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)


/-! Exact four-map packet selection used by symmetric.py packets.
This adds the missing fibre-product identity; the applied scalar repair
above is unchanged. The key's second integer is the unreduced residue
sum. F is the *set of distinct four-map names*, not a set of frequencies. -/
private theorem pair_mul_comm (a b : IPair) : mulPair a b=mulPair b a := by
  apply Prod.ext <;> simp [mulPair] <;> ring
private theorem pair_mul_assoc (a b c : IPair) : mulPair (mulPair a b) c=mulPair a (mulPair b c) := by
  apply Prod.ext <;> simp [mulPair] <;> ring
private theorem pair_mul_one (a : IPair) : mulPair (1,0) a=a := by
  apply Prod.ext <;> simp [mulPair]
private theorem pair_add_mul (a b c : IPair) : mulPair (a+b) c=mulPair a c+mulPair b c := by
  rw [pair_mul_comm (a+b) c,pair_mul_add,pair_mul_comm c a,pair_mul_comm c b]

/-- Embed each input in its own group key; concatenate in actual group
order. The algebraic recurrence processes the list tail first, which
is immaterial for the commutative exact map numerator. -/
private def joinGroupItems {K M : Type*} [Zero K] [Zero M]
    (L : List (K × Int)) (R : List (M × Int)) : List ((K × M) × Int) :=
  L.map (fun x=>((x.1,0),x.2)) ++ R.map (fun x=>((0,x.1),x.2))

private theorem rightGroupFibre {K M : Type*} [AddCommGroup K] [AddCommGroup M]
    [DecidableEq K] [DecidableEq M] (q : ℕ) (p : Int) (R : List (M × Int)) (k : K) (m : M) :
    aliasFibre q p (R.map (fun x=>(((0:K),x.1),x.2))) (k,m)=
      if k=0 then aliasFibre q p R m else 0 := by
  induction R generalizing k m with
  | nil =>
    by_cases hk : k=0 <;> by_cases hm : m=0 <;>
      simp [aliasFibre,hk,hm,Prod.ext_iff]
  | cons x R ih =>
    simp only [List.map_cons,aliasFibre]
    have e : (k,m)-((0:K),x.1)=(k,m-x.1) := by
      apply Prod.ext <;> simp
    rw [e,ih k m,ih k (m-x.1)]
    by_cases hk : k=0 <;> simp [hk,pair_mul_zero,addPair]

/-- Splitting into independent groups commutes with exact integer map
compression, including coincident keys within each group. -/
private theorem joinGroupFibre {K M : Type*} [AddCommGroup K] [AddCommGroup M]
    [DecidableEq K] [DecidableEq M] (q : ℕ) (p : Int)
    (L : List (K × Int)) (R : List (M × Int)) (k : K) (m : M) :
    aliasFibre q p (joinGroupItems L R) (k,m)=
      mulPair (aliasFibre q p L k) (aliasFibre q p R m) := by
  induction L generalizing k m with
  | nil =>
    change aliasFibre q p (R.map (fun x=>(((0:K),x.1),x.2))) (k,m)=_
    rw [rightGroupFibre]
    by_cases hk : k=0
    · simp [aliasFibre,hk,pair_mul_one]
    · simp [aliasFibre,hk,pair_mul_comm (0:IPair),pair_mul_zero]
  | cons x L ih =>
    change aliasFibre q p ((((x.1,(0:M)),x.2))::joinGroupItems L R) (k,m)=_
    simp only [aliasFibre]
    have e : (k,m)-(x.1,(0:M))=(k-x.1,m) := by apply Prod.ext <;> simp
    rw [e,ih k m,ih (k-x.1) m]
    simp only [pair_add_eq,pair_add_mul,pair_mul_assoc]

abbrev AliasKey := Int × Int
abbrev AliasName := AliasKey × (AliasKey × (AliasKey × AliasKey))

def fourItems (A B L R : List (AliasKey × Int)) : List (AliasName × Int) :=
  joinGroupItems A (joinGroupItems B (joinGroupItems L R))

def fourRaw (q : ℕ) (p : Int) (A B L R : List (AliasKey × Int)) (F : Finset AliasName) : IPair :=
  ∑ k∈F, mulPair (mulPair (mulPair (aliasFibre q p A k.1)
    (aliasFibre q p B k.2.1)) (aliasFibre q p L k.2.2.1)) (aliasFibre q p R k.2.2.2)

def fourPacket (q : ℕ) (p : Int) (A B L R : List (AliasKey × Int)) (F : Finset AliasName) : IPair :=
  scalePair (fourRaw q p A B L R F) 1 ((packetScale q)^(A.length+B.length+L.length+R.length-1))

theorem fourPacket_identity (q : ℕ) (p : Int) (A B L R : List (AliasKey × Int)) (F : Finset AliasName) :
    fourPacket q p A B L R F=selectedPacket q p (fourItems A B L R) F := by
  unfold fourPacket selectedPacket fourRaw
  have e : (fourItems A B L R).length=A.length+B.length+L.length+R.length := by
    simp [fourItems,joinGroupItems,Nat.add_assoc]
  rw [e]
  congr 1
  apply sum_congr rfl
  intro k _
  obtain ⟨a,b,l,r⟩ := k
  change _ = aliasFibre q p (joinGroupItems A (joinGroupItems B (joinGroupItems L R))) (a,b,l,r)
  simp only [joinGroupFibre,pair_mul_assoc]

/-- Actual four-map packet bound, with its scale fixed by the number of
input items. No bound on the number of keys or selected names is assumed.
Selection may be any distinct name set: the estimate counts masks. -/
theorem fourPacket_frozen_accuracy (p : Int) (hp : 0<p)
    (A B L R : List (AliasKey × Int)) (F : Finset AliasName)
    (hn : 2^256≤A.length+B.length+L.length+R.length) :
    let n := A.length+B.length+L.length+R.length
    let q := 8*n+32
    ‖decodeQ q (fourPacket q p A B L R F)-idealSelected F (aliasTerms q p (fourItems A B L R))‖≤
      1/(2:ℝ)^(5*n+32)+1/(2:ℝ)^(8*n+32) := by
  dsimp only
  let n := A.length+B.length+L.length+R.length
  let q := 8*n+32
  have e : (fourItems A B L R).length=n := by simp [fourItems,joinGroupItems,n,Nat.add_assoc]
  have hq : 160≤q := by dsimp [q,n]; omega
  have hpos : 0<(fourItems A B L R).length := by rw [e]; dsimp [n]; omega
  rw [fourPacket_identity]
  have h := selectedPacket_accuracy q hq p hp (fourItems A B L R) hpos F
  rw [e] at h
  exact h.trans (alias_budget n)

#print axioms fourPacket_identity
#print axioms fourPacket_frozen_accuracy

#print axioms rawAt_advance
#print axioms aliasFibre_identity
#print axioms aliasTerms_length
#print axioms aliasTerm_accuracy
#print axioms selected_fibres_sum
#print axioms selected_sum_error
#print axioms selectedPacket_accuracy
#print axioms residual_packet_accuracy
end
end GateB.Numerics
