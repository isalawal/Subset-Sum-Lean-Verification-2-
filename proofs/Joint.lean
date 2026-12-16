import Quarter

/-! Joint energy controlled by expected support under a fair random restriction.
The canonical trace argument and the final layer count adapt v44's
ShatteringBridge, SpectrumBridge and LayerTransfer to variable restrictions.
All powers, weights and counts in these bounds are integers. -/
open SmallLayer.Cube Finset
open scoped Classical
namespace Stage48.Frontier

def support (w : ℕ → ℤ) (R : Finset ℕ) : ℕ :=
  (R.powerset.image (sumWeight w)).card

/-- Restricted unsigned support. Canonical representatives use only R. -/
theorem restricted_support (n : ℕ) (w : ℕ → ℤ) (R : Finset ℕ) (hr : R ∈ cubeSets n) :
    support w R ≤ ((independentSets n w).filter (fun U => U ⊆ R)).card := by
  let F := R.powerset.filter fun X => ∀ Y ⊆ R,
    sumWeight w Y = sumWeight w X → bitCode X ≤ bitCode Y
  have cover : R.powerset.image (sumWeight w) ⊆ F.image (sumWeight w) := by
    intro z hz
    obtain ⟨X,hX,hz⟩ := Finset.mem_image.mp hz
    let B := R.powerset.filter fun Y => sumWeight w Y = z
    have hb : B.Nonempty := ⟨X,Finset.mem_filter.mpr ⟨hX,hz⟩⟩
    obtain ⟨T,hT,hmin⟩ := Finset.exists_min_image B bitCode hb
    obtain ⟨hTr,hTz⟩ := Finset.mem_filter.mp hT
    refine Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hTr,?_⟩,hTz⟩
    exact fun Y hY he => hmin Y (Finset.mem_filter.mpr ⟨mem_powerset.mpr hY,he.trans hTz⟩)
  have sub : F.shatterer ⊆ (independentSets n w).filter (fun U => U ⊆ R) := by
    intro U hU
    have hs := Finset.mem_shatterer.mp hU
    obtain ⟨X,hX,hUX⟩ := hs.exists_superset
    have hu : U ⊆ R := hUX.trans (mem_powerset.mp (mem_filter.mp hX).1)
    have hc := cube_subset_closed hr hu
    refine mem_filter.mpr ⟨mem_independentSets.mpr ⟨hc,?_⟩,hu⟩
    have compare : ∀ A ⊆ U, ∀ B ⊆ U, sumWeight w A = sumWeight w B →
        bitCode A ≤ bitCode B := by
      intro A hA B hB he
      obtain ⟨Z,hZ,hZA⟩ := hs hA
      obtain ⟨hZr,hm⟩ := mem_filter.mp hZ
      have hT : (Z \ U) ∪ B ⊆ R :=
        union_subset (sdiff_subset.trans (mem_powerset.mp hZr)) (hB.trans hu)
      have hz : (Z \ U) ∪ A = Z := trace_split Z U A hZA
      have hsum : sumWeight w ((Z \ U) ∪ B) = sumWeight w Z := by
        calc
          _ = sumWeight w ((Z \ U) ∪ A) := by
            unfold sumWeight at *
            rw [sum_union (trace_disjoint _ _ _ hB),sum_union (trace_disjoint _ _ _ hA),he]
          _ = _ := congrArg (sumWeight w) hz
      have hcmp : bitCode ((Z \ U) ∪ A) ≤ bitCode ((Z \ U) ∪ B) :=
        (congrArg bitCode hz).trans_le (hm _ hT hsum)
      rw [bitCode_union _ _ (trace_disjoint _ _ _ hA),
        bitCode_union _ _ (trace_disjoint _ _ _ hB)] at hcmp
      omega
    intro A hA B hB ht
    have he : sumWeight w A = sumWeight w B := congrArg Prod.snd ht
    exact bitCode_inj n A (cube_subset_closed hc hA) B (cube_subset_closed hc hB)
      (le_antisymm (compare A hA B hB he) (compare B hB A hA he.symm))
  exact (card_le_card cover).trans
    (Finset.card_image_le.trans ((card_le_card_shatterer F).trans (card_le_card sub)))

def averageNumerator (n : ℕ) (w : ℕ → ℤ) :=
  ∑ R ∈ cubeSets n, 2^(n-R.card)*support w R

theorem density_le_mass (n : ℕ) (w : ℕ → ℤ) :
    averageNumerator n w ≤ mass n (independentSets n w) := by
  calc
    _ ≤ ∑ R ∈ cubeSets n, ∑ U ∈ independentSets n w,
        if U ⊆ R then 2^(n-R.card) else 0 := by
      apply sum_le_sum
      intro R hR
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (restricted_support n w R hR)
    _ = _ := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun U hU => weighted_supersets n U (independent_subset_cube n w hU)

/-- Free coordinates carry a factor 7. Adapted from v44 weighted_supersets. -/
theorem supersets7 : ∀ n : ℕ, ∀ D ∈ cubeSets n,
    (∑ U ∈ cubeSets n, if D ⊆ U then 6^(n-U.card) else 0) = 7^(n-D.card) := by
  classical
  intro n
  induction n with
  | zero =>
      intro D hD
      have hc : cubeSets 0 = {∅} := by simp [cubeSets]
      rw [hc, Finset.mem_singleton] at hD
      subst D
      rw [hc, Finset.sum_singleton]
      simp
  | succ n ih =>
      intro D hD
      rw [sum_cubeSets_succ]
      rw [cubeSets_succ, Finset.mem_union] at hD
      rcases hD with hD | hD
      · have hDn := cubeSets_not_mem hD
        have hDcard := cubeSets_card_le hD
        have hlo : (∑ U ∈ cubeSets n, if D ⊆ U then 6^(n+1-U.card) else 0) =
            6 * ∑ U ∈ cubeSets n, if D ⊆ U then 6^(n-U.card) else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro U hU
          have hc := cubeSets_card_le hU
          have he : n+1-U.card = (n-U.card)+1 := by omega
          by_cases hh : D ⊆ U <;> simp [hh,he,pow_succ,mul_comm]
        have hup : (∑ U ∈ cubeSets n, if D ⊆ insert n U then 6^(n+1-(insert n U).card) else 0) =
            ∑ U ∈ cubeSets n, if D ⊆ U then 6^(n-U.card) else 0 := by
          apply Finset.sum_congr rfl
          intro U hU
          have hc : (insert n U).card = U.card+1 := Finset.card_insert_of_notMem (cubeSets_not_mem hU)
          have hs : D ⊆ insert n U ↔ D ⊆ U := by
            constructor
            · intro h i hi
              rcases Finset.mem_insert.mp (h hi) with he | he
              · exact False.elim (hDn (he ▸ hi))
              · exact he
            · intro h i hi; exact Finset.mem_insert_of_mem (h hi)
          have hx : n+1-(insert n U).card = n-U.card := by rw [hc]; omega
          simp only [hx,hs]
        rw [hlo,hup,ih D hD]
        have he : n+1-D.card = (n-D.card)+1 := by omega
        rw [he,pow_succ]
        ring
      · obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hD
        have hEn := cubeSets_not_mem hE
        have hlo : (∑ U ∈ cubeSets n, if insert n E ⊆ U then 6^(n+1-U.card) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro U hU
          have hn : ¬ insert n E ⊆ U := fun h => cubeSets_not_mem hU (h (Finset.mem_insert_self n E))
          simp [hn]
        have hup : (∑ U ∈ cubeSets n, if insert n E ⊆ insert n U then 6^(n+1-(insert n U).card) else 0) =
            ∑ U ∈ cubeSets n, if E ⊆ U then 6^(n-U.card) else 0 := by
          apply Finset.sum_congr rfl
          intro U hU
          have hc : (insert n U).card = U.card+1 := Finset.card_insert_of_notMem (cubeSets_not_mem hU)
          have hs : insert n E ⊆ insert n U ↔ E ⊆ U := by
            constructor
            · intro h i hi
              rcases Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hi)) with he | he
              · exact False.elim (hEn (he ▸ hi))
              · exact he
            · intro h i hi
              rcases Finset.mem_insert.mp hi with he | he
              · subst i; exact Finset.mem_insert_self n U
              · exact Finset.mem_insert_of_mem (h he)
          have hx : n+1-(insert n U).card = n-U.card := by rw [hc]; omega
          simp only [hx,hs]
        rw [hlo,hup,zero_add,ih E hE,Finset.card_insert_of_notMem hEn]
        have hx : n+1-(E.card+1) = n-E.card := by omega
        rw [hx]

def energy14 (n : ℕ) (w : ℕ → ℤ) : ℕ :=
  ∑ U ∈ cubeSets n, 12^(n-U.card)*(collisionPairs U w).card

theorem energy_bound (n : ℕ) (w : ℕ → ℤ) :
    averageNumerator n w * energy14 n w ≤ 4^n*14^n := by
  let F := independentSets n w
  let z := ∑ U ∈ cubeSets n, 6^(n-U.card)*deletionWeight F U
  have he : energy14 n w ≤ 2^n*z := by
    unfold energy14 z
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro U hU
    have hc := cubeSets_card_le hU
    have hp : 12^(n-U.card)*2^U.card = 2^n*6^(n-U.card) := by
      rw [show 12 = 6*2 by rfl,mul_pow,mul_assoc,←pow_add,Nat.sub_add_cancel hc,mul_comm]
    calc
      _ ≤ 12^(n-U.card)*(2^U.card*deletionWeight F U) :=
        Nat.mul_le_mul_left _ (collision_card_le_min n w U)
      _ = _ := by rw [←mul_assoc,hp,mul_assoc]
  have hm : mass n F*z ≤ 28^n :=
    quarter_budget n F (independent_subset_cube n w)
      (card_pos.mpr ⟨_,independent_empty n w⟩) (independent_down n w)
  calc
    _ ≤ mass n F * (2^n*z) := Nat.mul_le_mul (density_le_mass n w) he
    _ = 2^n * (mass n F*z) := by ring
    _ ≤ 2^n * 28^n := Nat.mul_le_mul_left _ hm
    _ = _ := by rw [←mul_pow,←mul_pow]; rfl

theorem extension14 (n : ℕ) (D : Finset ℕ) (hD : D ∈ cubeSets n) :
    (∑ U ∈ cubeSets n, if D ⊆ U then 12^(n-U.card)*2^((U \ D).card) else 0) =
      14^(n-D.card) := by
  have he : (∑ U ∈ cubeSets n, if D ⊆ U then 12^(n-U.card)*2^((U \ D).card) else 0) =
      2^(n-D.card) * ∑ U ∈ cubeSets n, if D ⊆ U then 6^(n-U.card) else 0 := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro U hU
    by_cases h : D ⊆ U
    · have hc := cubeSets_card_le hU
      have hd := card_le_card h
      rw [if_pos h,if_pos h,Finset.card_sdiff_of_subset h,show 12 = 6*2 from rfl,mul_pow,mul_assoc,
        ←pow_add,show n-U.card+(U.card-D.card) = n-D.card by omega,mul_comm]
    · simp [h]
  rw [he,supersets7 n D hD,←mul_pow]
  rfl
theorem diagonal14 (n : ℕ) (w : ℕ → ℤ) :
    energy14 n w = ∑ R ∈ relationPairs (Finset.range n) w, 14^(n-(R.1 ∪ R.2).card) := by
  classical
  unfold energy14
  let Rels := relationPairs (Finset.range n) w
  have he : (∑ U ∈ cubeSets n, 12^(n-U.card)*(collisionPairs U w).card) =
      ∑ U ∈ cubeSets n, ∑ R ∈ Rels,
        if R.1 ∪ R.2 ⊆ U then 12^(n-U.card)*2^((U \ (R.1 ∪ R.2)).card) else 0 := by
    apply Finset.sum_congr rfl
    intro U hU
    rw [collision_relation_count U w, relation_restrict n w U hU, Finset.mul_sum]
    change (∑ R ∈ Rels.filter (fun R => R.1 ∪ R.2 ⊆ U),
      12^(n-U.card)*2^((U \ (R.1 ∪ R.2)).card)) = _
    rw [Finset.sum_filter]
  rw [he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro R hR
  obtain ⟨ha,hb,_,_⟩ := mem_relationPairs.mp hR
  exact extension14 n _ (Finset.mem_powerset.mpr (Finset.union_subset ha hb))

/-- Fix one selected and one unselected coordinate; lose at least a factor 196. -/
theorem sparse_step14 (n k : ℕ) (h : 196*(k+1) ≤ n+2) :
    196*n.choose k ≤ (n+2).choose (k+1) := by
  have h1 := Nat.mul_le_mul_left 196 (choose_upper_step n k)
  have h2 := Nat.mul_le_mul_right ((n+1).choose k) h
  have he := choose_incidence (n+1) k
  have hh : (k+1)*(196*((n+1).choose k)) ≤ (k+1)*((n+2).choose (k+1)) := by
    calc
      _ = (196*(k+1))*((n+1).choose k) := by ring
      _ ≤ (n+2)*((n+1).choose k) := h2
      _ = _ := he
  have h3 : 196*((n+1).choose k) ≤ (n+2).choose (k+1) := by
    by_contra hn
    have ht : (n+2).choose (k+1) < 196*((n+1).choose k) := by omega
    have hx := Nat.mul_lt_mul_of_pos_left ht (show 0 < k+1 by omega)
    omega
  exact h1.trans h3

/-- Denominator-free swap probability bound at k/n ≤ 1/196. -/
theorem sparse_relation14 (n k r : ℕ) (hk : 196*k ≤ n) (hr : r ≤ k) :
    196^r*(n-2*r).choose (k-r) ≤ n.choose k := by
  induction r generalizing n k with
  | zero => simp
  | succ r ih =>
      have hn : 2 ≤ n := by omega
      have hp : 1 ≤ k := by omega
      have hsub : 196*(k-1) ≤ n-2 := by omega
      have hrec := ih (n-2) (k-1) hsub (by omega)
      have hs := sparse_step14 (n-2) (k-1) (by omega)
      have he1 : n-2*(r+1) = n-2-2*r := by omega
      have he2 : k-(r+1) = k-1-r := by omega
      have he3 : n-2+2 = n := by omega
      have he4 : k-1+1 = k := by omega
      rw [he3,he4] at hs
      rw [he1,he2,pow_succ]
      calc
        _ = 196*(196^r*(n-2-2*r).choose (k-1-r)) := by ring
        _ ≤ 196*(n-2).choose (k-1) := Nat.mul_le_mul_left _ hrec
        _ ≤ _ := hs

/-- Relate one fixed-layer fiber to its exact fourteen-state spectrum weight. -/
theorem term14 (n k : ℕ) (w : ℕ → ℤ) (hk : 196*k ≤ n)
    (R : MaskPair) (hR : R ∈ layerRelations (Finset.range n) w k) :
    14^n * ((Finset.range n \ (R.1 ∪ R.2)).card).choose (k-R.1.card) ≤
      n.choose k * 14^(n-(R.1 ∪ R.2).card) := by
  obtain ⟨hR,hr⟩ := Finset.mem_filter.mp hR
  obtain ⟨ha,hb,ht,hd⟩ := mem_relationPairs.mp hR
  have hc : R.1.card = R.2.card := congrArg Prod.fst ht
  have hu : R.1 ∪ R.2 ⊆ Finset.range n := Finset.union_subset ha hb
  have huc : (R.1 ∪ R.2).card ≤ n := by simpa using Finset.card_le_card hu
  have hD : (R.1 ∪ R.2).card = 2*R.1.card := by
    rw [Finset.card_union_of_disjoint hd]; omega
  have hC := Finset.card_sdiff_of_subset hu
  rw [Finset.card_range,hD] at hC
  have hpow : (14:ℕ)^n = 14^(n-2*R.1.card)*196^R.1.card := by
    have he : n-2*R.1.card+2*R.1.card = n := by omega
    calc
      _ = 14^(n-2*R.1.card+2*R.1.card) := by rw [he]
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  rw [hC,hD,hpow]
  calc
    _ = 14^(n-2*R.1.card)*(196^R.1.card*(n-2*R.1.card).choose (k-R.1.card)) := by ring
    _ ≤ 14^(n-2*R.1.card)*n.choose k := Nat.mul_le_mul_left _ (sparse_relation14 n k _ hk hr)
    _ = _ := by ring

/-- Fixed-layer energy is bounded by the same spectrum. -/
theorem layer14 (n k : ℕ) (w : ℕ → ℤ) (hk : 196*k ≤ n) :
    14^n * (layerPairs (Finset.range n) w k).card ≤ n.choose k * energy14 n w := by
  classical
  rw [layer_relation_count, Finset.mul_sum, diagonal14, Finset.mul_sum]
  calc
    _ ≤ ∑ R ∈ layerRelations (Finset.range n) w k,
      n.choose k * 14^(n-(R.1 ∪ R.2).card) := by
        apply Finset.sum_le_sum
        intro R hR
        exact term14 n k w hk R hR
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro R hR hn; exact Nat.zero_le _

/-- The joint-layer bound is valid for arbitrary subfamilies, including
the balanced layer on any given partition of the coordinates. -/
theorem joint_layer (n k : ℕ) (w : ℕ → ℤ) (hk : 196*k ≤ n)
    (B : Finset (Finset ℕ)) (hb : B ⊆ exactLayer n k) :
    averageNumerator n w * B.card^2 ≤
    4^n * n.choose k * (B.image (sumWeight w)).card := by
  let L := (B.image (sumWeight w)).card
  let E := (layerPairs (Finset.range n) w k).card
  let A := averageNumerator n w
  have hc : B.card^2 ≤ L * E := by
    have h := occupancy_cauchy B (sumWeight w)
    rw [←occupancy_pair_count] at h
    refine h.trans (Nat.mul_le_mul_left _ ?_)
    unfold E
    rw [layer_pairs_eq]
    apply card_le_card
    intro t ht
    obtain ⟨hi,he⟩ := mem_filter.mp ht
    obtain ⟨hl,hr⟩ := mem_product.mp hi
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb hl,hb hr⟩,he⟩
  apply le_of_mul_le_mul_left _ (show 0 < (14:ℕ)^n by positivity)
  calc
    _ ≤ 14^n * (A*(L*E)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
    _ = (L*A) * (14^n*E) := by ring
    _ ≤ (L*A) * (n.choose k*energy14 n w) := Nat.mul_le_mul_left _ (layer14 n k w hk)
    _ = (L*n.choose k) * (A*energy14 n w) := by ring
    _ ≤ (L*n.choose k) * (4^n*14^n) := Nat.mul_le_mul_left _ (energy_bound n w)
    _ = _ := by unfold L; ring

#print axioms Stage48.Frontier.restricted_support
#print axioms Stage48.Frontier.density_le_mass
#print axioms Stage48.Frontier.energy_bound
#print axioms Stage48.Frontier.diagonal14
#print axioms Stage48.Frontier.layer14
#print axioms Stage48.Frontier.joint_layer
end Stage48.Frontier
