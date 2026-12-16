import Shared50

/-! Isolation on indexed solutions, charged directly in the common tie law.
Inject the bad assignments at a pivot times its alphabet into the whole
cube by overwriting that pivot. No witness need be chosen uniformly. -/
namespace Stage50.Shared
open Stage48.Reduction Stage49.Sampling Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {n B : ℕ} {c : Fin n → ℕ} {t : ℕ} {i : Fin n}
abbrev Ties (n B : ℕ) := Fin n → Fin B

def best (c : Fin n → ℕ) (t : ℕ) (u : Ties n B) (S : Finset (Fin n)) :=
  weight c S = t ∧ ∀ R, weight c R = t → cost u S ≤ cost u R

def pivot (c : Fin n → ℕ) (t : ℕ) (i : Fin n) (u : Ties n B) :=
  ∃ S T, best c t u S ∧ best c t u T ∧ i ∈ S ∧ i ∉ T

theorem collision (hy : Yes c t) (u : Ties n B) (h : ¬Isolated c u t) :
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

theorem omitted {u v : Ties n B} (h : ∀ j, j ≠ i → u j = v j)
    (S : Finset (Fin n)) (hs : i ∉ S) : cost u S = cost v S := by
  apply sum_congr rfl
  intro j hj
  rw [h j (by rintro rfl; exact hs hj)]

theorem forced {u v : Ties n B} (h : ∀ j, j ≠ i → u j = v j)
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

theorem overwrite (c : Fin n → ℕ) (t : ℕ) (i : Fin n) (B : ℕ) :
    (univ.filter (fun u : Ties n B => pivot c t i u)).card * B ≤
      (univ : Finset (Ties n B)).card := by
  let E := univ.filter (fun u : Ties n B => pivot c t i u)
  let f := fun p : Ties n B × Fin B => Function.update p.1 i p.2
  have h : (E ×ˢ (univ : Finset (Fin B))).card ≤ (univ : Finset (Ties n B)).card := by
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

theorem event {α : Type} (S : Finset α) (hS : S.Nonempty) (F : α → Prop) :
    (Law.uniform S hS).ev (fun a => Law.indicator (F a)) =
      ((S.filter F).card : ℝ)/S.card := by
  simp only [Law.uniform,Law.indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem isolation [NeZero B] (hy : Yes c t) (hB : 12*n ≤ B) :
    (avg (Ties n B)).ev (fun u => Law.indicator (¬Isolated c u t)) ≤ 1/12 := by
  let p := avg (Ties n B)
  apply le_trans _ (show (p.ev (fun u => Law.indicator (∃ i, pivot c t i u))) ≤ _ from ?_)
  · apply p.mono
    intro u
    by_cases he : Isolated c u t
    · simpa [Law.indicator,he] using Law.indicator_nonneg (∃ i, pivot c t i u)
    · simp [Law.indicator,he,collision hy u he]
  apply (p.union (pivot c t)).trans
  have hpos : 0 < B := NeZero.pos B
  calc
    _ ≤ ∑ _ : Fin n, 1/(B:ℝ) := by
      apply sum_le_sum
      intro j _
      rw [show p = Law.uniform univ univ_nonempty from rfl,event]
      apply (div_le_div_iff₀ (by simp; positivity) (by positivity)).mpr
      rw [one_mul]
      exact_mod_cast overwrite c t j B
    _ ≤ _ := by
      rw [sum_const,card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one]
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      rw [mul_comm,one_mul]
      exact_mod_cast hB

#print axioms collision
#print axioms omitted
#print axioms forced
#print axioms overwrite
#print axioms event
#print axioms isolation
end
end Stage50.Shared
