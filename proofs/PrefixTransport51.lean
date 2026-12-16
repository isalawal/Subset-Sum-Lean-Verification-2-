import PlanOrder51
import FiniteReal51
import PrimeDensityPort51
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Exact prefix probability transport. The integer sums use the already
audited historical tieSum, mix and shuffle recurrence. The isolation
argument is the selective port of Isolation50 (same indexed minimum
and pivot overwrite), avoiding the unrelated Fourier dependency graph.
Historical pin 97054c8ccbd21584f3567816dd6089648c9afffa.
No executable change, no new independence premise. -/
namespace Stage51.Probability.PrefixTransport
open Stage48.Randomness Stage49.Randomness Stage51.Probability Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000

private theorem mult_pos (d : Nat) : 0 < mult d := by
  induction d with
  | zero => decide
  | succ d ih => rw [next_mult]; exact Nat.mul_pos (Nat.succ_pos _) ih

theorem tie_mass {B : Nat} (hB : 0 < B) (n : Nat)
    (K : List Nat → FinitePlan) (f : List Nat → Nat) {D : Nat} (hD : 0 < D)
    (hk : ∀ u, u.length = n → (∀ x ∈ u, 1 ≤ x ∧ x ≤ B) →
      ExactMass (K u) D (f u)) :
    ExactMass (tiePlan B n K) (B^n*D) (tieSum B n f) := by
  induction n generalizing K f with
  | zero =>
    simpa only [tiePlan,tieSum,Nat.pow_zero,Nat.one_mul] using hk [] rfl (by simp)
  | succ n ih =>
    rw [tiePlan,tieSum,Nat.pow_succ,Nat.mul_comm (B^n) B,Nat.mul_assoc]
    apply ExactMass.menu hB (Nat.mul_pos (Nat.pow_pos hB) hD)
    intro i hi
    apply ih
    intro u hu hr
    apply hk
    · simp [hu]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      · exact hr a ha

theorem cut_mass {d s D : Nat} (hs : s ≤ d) (hD : 0 < D)
    (K : List Bool → FinitePlan) (f : List Bool → Nat)
    (hk : ∀ u, u.length = d → u.count true = s → ExactMass (K u) D (f u)) :
    ExactMass (cutPlan d s K) (mult d*D) (mix d s f) := by
  induction d generalizing s K f with
  | zero =>
    have he : s=0 := by omega
    subst s
    simpa [mix,mult,cutPlan,subsetSum] using hk [] rfl rfl
  | succ d ih =>
    rw [cutPlan,mix_succ hs,←two_bins _ _ _ _ hs,next_mult d,Nat.mul_assoc]
    apply ExactMass.menu (Nat.succ_pos _) (Nat.mul_pos (mult_pos d) hD)
    intro i hi
    split
    · apply ih (by omega)
      intro u hu hc
      apply hk
      · simp [hu]
      · simp [hc]; omega
    · apply ih (by omega)
      intro u hu hc
      apply hk <;> simp [hu,hc]

/-- The exact ideal cut mass is the same factorial weighted layer
count used in the original shuffle proof, without the coupling loss. -/
theorem cut_event {d s : Nat} (hs : s ≤ d) (good : List Bool → Bool) :
    (cutPlan d s (fun a => .leaf (good a))).idealReal =
      (mix d s (fun a => if good a then 1 else 0):ℝ)/mult d := by
  have h := cut_mass hs (D := 1) (by decide) (fun a => .leaf (good a))
    (fun a => if good a then 1 else 0) (fun a _ _ => ExactMass.leaf (good a) 1 (by decide))
  rw [Nat.mul_one] at h
  exact h.real_eq

abbrev TieVector (n B : Nat) := Fin n → Fin B

def tieValues {n B : Nat} (u : TieVector n B) : List Nat :=
  List.ofFn (fun i => (u i).val+1)

theorem tie_values_cons {n B : Nat} (a : Fin B) (u : TieVector n B) :
    tieValues (Fin.cons a u) = (a.val+1)::tieValues u := by
  rw [tieValues,List.ofFn_succ]
  simp [tieValues]

/-- Exact count over the historical indexed tie cube. In particular
ties are one-based in the physical history, zero-based in Fin B. -/
theorem tie_sum_cube (B n : Nat) (f : List Nat → Nat) :
    tieSum B n f = ∑ u : TieVector n B, f (tieValues u) := by
  classical
  induction n generalizing f with
  | zero => simp [tieSum,tieValues]
  | succ n ih =>
    rw [tieSum,prime_total_range]
    simp_rw [ih]
    have hRange : (∑ i ∈ range B, ∑ u : TieVector n B, f ((i+1)::tieValues u)) =
        ∑ a : Fin B, ∑ u : TieVector n B, f ((a.val+1)::tieValues u) := by
      symm
      apply sum_bij (fun i _ => i.val)
      · intro i _; exact mem_range.mpr i.isLt
      · intro i _ j _ h; exact Fin.ext h
      · intro i hi; exact ⟨⟨i,mem_range.mp hi⟩,mem_univ _,rfl⟩
      · intro i _; rfl
    rw [hRange,←Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Fin B))
    intro p
    exact congrArg f (tie_values_cons p.1 p.2).symm

theorem tie_event {B : Nat} (hB : 0 < B) (n : Nat) (good : List Nat → Bool) :
    (tiePlan B n (fun u => .leaf (good u))).idealReal =
      (∑ u : TieVector n B, if good (tieValues u) then (1:ℝ) else 0)/(B:ℝ)^n := by
  have h := tie_mass hB n (D := 1) (fun u => .leaf (good u))
    (fun u => if good u then 1 else 0) (by decide)
    (fun u _ _ => ExactMass.leaf (good u) 1 (by decide))
  rw [Nat.mul_one] at h
  rw [h.real_eq,tie_sum_cube,Nat.cast_pow,Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro u _
  split <;> simp

-- Selective source port of the exact definitions of Decision.lean and
-- Isolation50.lean, with only their finite combinatorial dependencies.
def weight {n : Nat} (c : Fin n → Nat) (S : Finset (Fin n)) :=
  ∑ i ∈ S, c i
def cost {n B : Nat} (u : TieVector n B) (S : Finset (Fin n)) :=
  ∑ i ∈ S, ((u i).val+1)
def Yes {n : Nat} (c : Fin n → Nat) (t : Nat) := ∃ S, weight c S = t
def Isolated {n B : Nat} (c : Fin n → Nat) (u : TieVector n B) (t : Nat) :=
  ∃ S, weight c S = t ∧ ∀ T, weight c T = t → cost u T ≤ cost u S → T = S

variable {n B : Nat} {c : Fin n → Nat} {t : Nat} {i : Fin n}

def best (c : Fin n → Nat) (t : Nat) (u : TieVector n B) (S : Finset (Fin n)) :=
  weight c S = t ∧ ∀ R, weight c R = t → cost u S ≤ cost u R

def pivot (c : Fin n → Nat) (t : Nat) (i : Fin n) (u : TieVector n B) :=
  ∃ S T, best c t u S ∧ best c t u T ∧ i ∈ S ∧ i ∉ T

theorem collision (hy : Yes c t) (u : TieVector n B) (h : ¬Isolated c u t) :
    ∃ i, pivot c t i u := by
  let F := univ.filter (fun S : Finset (Fin n) => weight c S = t)
  have he : F.Nonempty := by
    obtain ⟨S,hs⟩ := hy
    exact ⟨S,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨S,hs,hS⟩ := exists_min_image F (cost u) he
  have a : best c t u S := ⟨(mem_filter.mp hs).2,
    fun R hr => hS R (mem_filter.mpr ⟨mem_univ _,hr⟩)⟩
  have hx : ∃ R, weight c R = t ∧ cost u R ≤ cost u S ∧ R ≠ S := by
    by_contra! e
    exact h ⟨S,a.1,fun R hr he' => e R hr he'⟩
  obtain ⟨R,hr,he',hne⟩ := hx
  have b : best c t u R := ⟨hr,fun T ht => he'.trans (a.2 T ht)⟩
  by_contra! bad
  exact hne (Finset.ext fun j => ⟨fun hj => by_contra fun h' =>
    bad j ⟨R,S,b,a,hj,h'⟩, fun hj => by_contra fun h' => bad j ⟨S,R,a,b,hj,h'⟩⟩)

theorem omitted {u v : TieVector n B} (h : ∀ j, j ≠ i → u j = v j)
    (S : Finset (Fin n)) (hs : i ∉ S) : cost u S = cost v S := by
  apply sum_congr rfl
  intro j hj
  rw [h j (by rintro rfl; exact hs hj)]

theorem forced {u v : TieVector n B} (h : ∀ j, j ≠ i → u j = v j)
    (hu : pivot c t i u) (hv : pivot c t i v) : (u i).val ≤ (v i).val := by
  obtain ⟨S,_,a,_,hs,_⟩ := hu
  obtain ⟨_,T,_,b,_,ht⟩ := hv
  have u₁ := a.2 T b.1
  have v₁ := b.2 S a.1
  rw [omitted h _ ht] at u₁
  have eu : cost u S = (u i).val + 1 + cost u (S.erase i) := by
    exact (add_sum_erase _ _ hs).symm
  have ev : cost v S = (v i).val + 1 + cost v (S.erase i) := by
    exact (add_sum_erase _ _ hs).symm
  rw [omitted h (S.erase i) (by simp)] at eu
  omega

theorem overwrite (c : Fin n → Nat) (t : Nat) (i : Fin n) (B : Nat) :
    (univ.filter (fun u : TieVector n B => pivot c t i u)).card * B ≤
      (univ : Finset (TieVector n B)).card := by
  let E := univ.filter (fun u : TieVector n B => pivot c t i u)
  let f := fun p : TieVector n B × Fin B => Function.update p.1 i p.2
  have h : (E ×ˢ (univ : Finset (Fin B))).card ≤ (univ : Finset (TieVector n B)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    rintro ⟨u,a⟩ hu ⟨v,b⟩ hv he
    have same (j : Fin n) (hj : j ≠ i) : u j = v j := by
      simpa [f,hj] using congrFun he j
    have hp := (mem_filter.mp (mem_product.mp hu).1).2
    have hq := (mem_filter.mp (mem_product.mp hv).1).2
    apply Prod.ext
    · apply funext; intro j
      by_cases hj : j = i
      · subst j
        exact Fin.ext (le_antisymm (forced same hp hq)
          (forced (fun k hk => (same k hk).symm) hq hp))
      · exact same j hj
    · simpa [f] using congrFun he i
  simpa only [E,card_product,card_fin] using h

theorem isolation_count (hy : Yes c t) :
    B*(univ.filter (fun u : TieVector n B => ¬Isolated c u t)).card ≤
      n*B^n := by
  let E := fun j : Fin n => univ.filter (fun u : TieVector n B => pivot c t j u)
  have sub : univ.filter (fun u : TieVector n B => ¬Isolated c u t) ⊆ univ.biUnion E := by
    intro u hu
    obtain ⟨j,hj⟩ := collision hy u (mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  calc
    _ ≤ B*(∑ j : Fin n, (E j).card) :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ j : Fin n, B*(E j).card := by rw [mul_sum]
    _ ≤ ∑ _j : Fin n, B^n := by
      apply sum_le_sum
      intro j _
      have h := overwrite c t j B
      simpa [E,Nat.mul_comm B,Fintype.card_fun] using h
    _ = _ := by simp

/-- Historical isolation applied to the SAME physical tie list. The
event may reject invalid lists; only the exact tie cube has mass. -/
theorem isolation_transport {good : List Nat → Bool} (hB : 0 < B)
    (h12 : 12*n ≤ B) (hy : Yes c t)
    (hg : ∀ u : TieVector n B, Isolated c u t → good (tieValues u) = true) :
    1-(tiePlan B n (fun u => .leaf (good u))).idealReal ≤ 1/12 := by
  classical
  let E := univ.filter (fun u : TieVector n B => ¬Isolated c u t)
  have hs : (∑ u : TieVector n B, if good (tieValues u) then (0:ℝ) else 1) ≤ E.card := by
    rw [show (E.card:ℝ) = ∑ u : TieVector n B, if ¬Isolated c u t then (1:ℝ) else 0 by
      rw [←sum_filter]
      simp [E]]
    apply sum_le_sum
    intro u _
    by_cases hu : Isolated c u t
    · simp [hu,hg u hu]
    · simp [hu]; split <;> norm_num
  have hc : B*E.card ≤ n*B^n := isolation_count hy
  have hd : (0:ℝ) < (B:ℝ)^n := by positivity
  have hBn : (0:ℝ) < B := by exact_mod_cast hB
  have hcast : (B:ℝ)*E.card ≤ n*(B:ℝ)^n := by exact_mod_cast hc
  have h12' : (12:ℝ)*n ≤ B := by exact_mod_cast h12
  have hratio : (E.card:ℝ)/(B:ℝ)^n ≤ 1/12 := by
    have h := mul_le_mul_of_nonneg_right h12' hd.le
    have h' := mul_le_mul_of_nonneg_left hcast (show (0:ℝ) ≤ 12 by norm_num)
    apply (div_le_iff₀ hd).mpr
    apply le_of_mul_le_mul_left _ hBn
    nlinarith only [h,h']
  rw [tie_event hB]
  have hsum : (∑ u : TieVector n B, if good (tieValues u) then (0:ℝ) else 1) =
      (B:ℝ)^n-(∑ u : TieVector n B, if good (tieValues u) then (1:ℝ) else 0) := by
    rw [←show (∑ _u : TieVector n B, (1:ℝ)) = (B:ℝ)^n by simp [Fintype.card_fun],←sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    split <;> norm_num
  have hRisk : 1-(∑ u : TieVector n B, if good (tieValues u) then (1:ℝ) else 0)/(B:ℝ)^n =
      (∑ u : TieVector n B, if good (tieValues u) then (0:ℝ) else 1)/(B:ℝ)^n := by
    rw [hsum,sub_div,div_self hd.ne']
  rw [hRisk]
  exact (div_le_div_of_nonneg_right hs hd.le).trans hratio

#print axioms tie_mass
#print axioms cut_mass
#print axioms cut_event
#print axioms tie_sum_cube
#print axioms tie_event
#print axioms collision
#print axioms overwrite
#print axioms isolation_count
#print axioms isolation_transport
end
end Stage51.Probability.PrefixTransport
