module

public import Mathlib.Analysis.Convex.Jensen
public import OptConstants6a.EntropyInequality

@[expose] public section

/-!
# Discrete Shannon Entropy Proof of the `(3 - √5)/2` Union-Closed Bound

Implements the Gilmer / Alweiss–Huang–Sellke / Chase–Lovett / Sawin / Boppana
discrete entropy argument for finite union-closed families of `Finset ℕ`:
- Shannon entropy upper bound `shannonEnt_le_log_card`
- Pairwise union entropy `unionEnt` and splitting inequality `unionEnt_split_ge`
- Bit-by-bit conditional entropy `condEnt` on `L : List ℕ`
- Main lower bound `(3 - √5) / 2 ≤ C6a` and upper bound `C6a ≤ 1 / 2`
-/

namespace Constant6a

open Finset

/-- Discrete Shannon entropy `∑ a ∈ S, (-w a * log (w a))`. -/
noncomputable def shannonEnt {α : Type*} (S : Finset α) (w : α → ℝ) : ℝ :=
  ∑ a ∈ S, Real.negMulLog (w a)

lemma shannonEnt_nonneg {α : Type*} (S : Finset α) {w : α → ℝ}
    (hw0 : ∀ a ∈ S, 0 ≤ w a) (hw1 : ∀ a ∈ S, w a ≤ 1) : 0 ≤ shannonEnt S w :=
  Finset.sum_nonneg fun a ha => Real.negMulLog_nonneg (hw0 a ha) (hw1 a ha)

lemma shannonEnt_le_log_card {α : Type*} {S : Finset α} (hS : S.Nonempty) {w : α → ℝ}
    (hw0 : ∀ a ∈ S, 0 ≤ w a) (hw1 : ∑ a ∈ S, w a = 1) :
    shannonEnt S w ≤ Real.log S.card := by
  let N : ℝ := S.card
  have hN : 0 < N := Nat.cast_pos.mpr hS.card_pos
  have hterm : ∀ a ∈ S, w a * (-N * Real.log N) + N * Real.negMulLog (w a) ≤ 1 - N * w a := by
    intro a ha
    have hmul : Real.negMulLog (N * w a) = w a * Real.negMulLog N + N * Real.negMulLog (w a) :=
      Real.negMulLog_mul N (w a)
    have hle := Real.negMulLog_le_one_sub_self (mul_nonneg hN.le (hw0 a ha))
    rw [show Real.negMulLog N = -N * Real.log N by rfl] at hmul
    linarith
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, hw1, one_mul, mul_one] at hsum
  have hdiff : N * shannonEnt S w ≤ N * Real.log S.card := by
    unfold shannonEnt
    dsimp only [N] at hsum ⊢
    linarith
  exact le_of_mul_le_mul_left hdiff hN

/-- Number of pairs `(X, Y) ∈ A ×ˢ B` whose union equals `T`. -/
def unionCount (A B : Finset (Finset ℕ)) (T : Finset ℕ) : ℕ :=
  ((A ×ˢ B).filter fun p => p.1 ∪ p.2 = T).card

/-- Probability that `X ∪ Y = T` when `(X, Y)` is drawn uniformly from `A ×ˢ B`. -/
noncomputable def unionProb (A B : Finset (Finset ℕ)) (T : Finset ℕ) : ℝ :=
  (unionCount A B T : ℝ) / ((A.card : ℝ) * (B.card : ℝ))

/-- Support of all pairwise unions `X ∪ Y` for `X ∈ A, Y ∈ B`. -/
def allUnion (A B : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  A.biUnion fun X => B.image fun Y => X ∪ Y

/-- Entropy `H(A ∪ B)` of the union of independent uniform draws from `A` and `B`. -/
noncomputable def unionEnt (A B : Finset (Finset ℕ)) : ℝ :=
  shannonEnt (allUnion A B) (unionProb A B)

lemma mem_allUnion_iff {A B : Finset (Finset ℕ)} {T : Finset ℕ} :
    T ∈ allUnion A B ↔ ∃ X ∈ A, ∃ Y ∈ B, X ∪ Y = T := by
  simp [allUnion]

lemma unionCount_eq_zero_of_notMem {A B : Finset (Finset ℕ)} {T : Finset ℕ}
    (hT : T ∉ allUnion A B) : unionCount A B T = 0 := by
  unfold unionCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨X, Y⟩ hmem hEq
  rw [Finset.mem_product] at hmem
  exact hT (mem_allUnion_iff.mpr ⟨X, hmem.1, Y, hmem.2, hEq⟩)

lemma unionProb_nonneg (A B : Finset (Finset ℕ)) (T : Finset ℕ) : 0 ≤ unionProb A B T := by
  unfold unionProb
  positivity

lemma unionProb_le_one (A B : Finset (Finset ℕ)) (T : Finset ℕ) : unionProb A B T ≤ 1 := by
  unfold unionProb unionCount
  by_cases h0 : (A.card : ℝ) * (B.card : ℝ) = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [div_le_one hpos]
    have hle : ((A ×ˢ B).filter fun p => p.1 ∪ p.2 = T).card ≤ (A ×ˢ B).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product] at hle
    exact_mod_cast hle

lemma unionEnt_nonneg (A B : Finset (Finset ℕ)) : 0 ≤ unionEnt A B :=
  shannonEnt_nonneg _ (fun T _ => unionProb_nonneg A B T) (fun T _ => unionProb_le_one A B T)

lemma unionEnt_eq_sum_of_subset {A B M : Finset (Finset ℕ)} (hsub : allUnion A B ⊆ M) :
    unionEnt A B = ∑ T ∈ M, Real.negMulLog (unionProb A B T) := by
  unfold unionEnt shannonEnt
  refine Finset.sum_subset hsub fun T _ hT => ?_
  have hc : unionCount A B T = 0 := unionCount_eq_zero_of_notMem hT
  simp [unionProb, hc]

lemma sum_unionCount_of_subset {A B M : Finset (Finset ℕ)} (hsub : allUnion A B ⊆ M) :
    ∑ T ∈ M, unionCount A B T = A.card * B.card := by
  have hmaps : ∀ p ∈ A ×ˢ B, (p.1 ∪ p.2) ∈ M := fun ⟨X, Y⟩ hp => by
    rw [Finset.mem_product] at hp
    exact hsub (mem_allUnion_iff.mpr ⟨X, hp.1, Y, hp.2, rfl⟩)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2)
    (s := A ×ˢ B) (t := M) hmaps
  rw [Finset.card_product] at hfib
  exact hfib.symm

lemma sum_unionProb_of_subset {A B M : Finset (Finset ℕ)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hsub : allUnion A B ⊆ M) :
    ∑ T ∈ M, unionProb A B T = 1 := by
  have hden : (A.card : ℝ) * (B.card : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hA.card_pos.ne') (Nat.cast_ne_zero.mpr hB.card_pos.ne')
  unfold unionProb
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hsum : (∑ T ∈ M, (unionCount A B T : ℝ)) = (A.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast sum_unionCount_of_subset hsub
  rw [hsum, ← div_eq_mul_inv, div_self hden]

lemma unionEnt_le_log_card {A : Finset (Finset ℕ)} (hA : A.Nonempty)
    (hClosed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) :
    unionEnt A A ≤ Real.log A.card := by
  have hsub : allUnion A A ⊆ A := fun T hT => by
    obtain ⟨X, hX, Y, hY, rfl⟩ := mem_allUnion_iff.mp hT
    exact hClosed X hX Y hY
  rw [unionEnt_eq_sum_of_subset hsub]
  exact shannonEnt_le_log_card hA (fun T _ => unionProb_nonneg A A T)
    (sum_unionProb_of_subset hA hA hsub)

section SplitLemma

private lemma filter_not_mem_unionCount {A B : Finset (Finset ℕ)} {u : ℕ} {T : Finset ℕ}
    (hT : u ∉ T) :
    unionCount A B T = unionCount (A.filter (u ∉ ·)) (B.filter (u ∉ ·)) T := by
  unfold unionCount
  congr 1
  ext ⟨X, Y⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hX, hY⟩, hEq⟩
    have hu : u ∉ X ∪ Y := hEq ▸ hT
    rw [Finset.mem_union, not_or] at hu
    exact ⟨⟨⟨hX, hu.1⟩, ⟨hY, hu.2⟩⟩, hEq⟩
  · rintro ⟨⟨⟨hX, _⟩, ⟨hY, _⟩⟩, hEq⟩
    exact ⟨⟨hX, hY⟩, hEq⟩

private lemma filter_mem_unionCount {A B : Finset (Finset ℕ)} {u : ℕ} {T : Finset ℕ} :
    unionCount A B T =
      unionCount (A.filter (u ∉ ·)) (B.filter (u ∈ ·)) T +
      unionCount (A.filter (u ∈ ·)) (B.filter (u ∉ ·)) T +
      unionCount (A.filter (u ∈ ·)) (B.filter (u ∈ ·)) T +
      unionCount (A.filter (u ∉ ·)) (B.filter (u ∉ ·)) T := by
  let A₀ := A.filter (u ∉ ·)
  let A₁ := A.filter (u ∈ ·)
  let B₀ := B.filter (u ∉ ·)
  let B₁ := B.filter (u ∈ ·)
  let f (P Q : Finset (Finset ℕ)) := (P ×ˢ Q).filter fun p => p.1 ∪ p.2 = T
  have hpart : (A ×ˢ B).filter (fun p => p.1 ∪ p.2 = T) =
      f A₀ B₁ ∪ f A₁ B₀ ∪ f A₁ B₁ ∪ f A₀ B₀ := by
    ext ⟨X, Y⟩
    simp only [f, A₀, A₁, B₀, B₁, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    by_cases hX : u ∈ X <;> by_cases hY : u ∈ Y <;> tauto
  have hdj : ∀ {P₁ Q₁ P₂ Q₂ : Finset (Finset ℕ)},
      (∀ X Y, ¬(X ∈ P₁ ∧ Y ∈ Q₁ ∧ X ∈ P₂ ∧ Y ∈ Q₂)) → Disjoint (f P₁ Q₁) (f P₂ Q₂) := by
    intro P₁ Q₁ P₂ Q₂ hno
    rw [Finset.disjoint_left]
    rintro ⟨X, Y⟩ h1 h2
    simp only [f, Finset.mem_filter, Finset.mem_product] at h1 h2
    exact hno X Y ⟨h1.1.1, h1.1.2, h2.1.1, h2.1.2⟩
  unfold unionCount
  change ((A ×ˢ B).filter fun p => p.1 ∪ p.2 = T).card =
    (f A₀ B₁).card + (f A₁ B₀).card + (f A₁ B₁).card + (f A₀ B₀).card
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · exact hdj fun X Y h => by
      simp only [A₀, A₁, B₀, B₁, Finset.mem_filter] at h; tauto
  · refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩ <;> exact hdj fun X Y h => by
      simp only [A₀, A₁, B₀, B₁, Finset.mem_filter] at h; tauto
  · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩ <;>
      exact hdj fun X Y h => by simp only [A₀, A₁, B₀, B₁, Finset.mem_filter] at h; tauto

private lemma filter_mem_unionCount_eq_three {A B : Finset (Finset ℕ)} {u : ℕ} {T : Finset ℕ}
    (hT : u ∈ T) :
    unionCount A B T =
      unionCount (A.filter (u ∉ ·)) (B.filter (u ∈ ·)) T +
      unionCount (A.filter (u ∈ ·)) (B.filter (u ∉ ·)) T +
      unionCount (A.filter (u ∈ ·)) (B.filter (u ∈ ·)) T := by
  have h0 : unionCount (A.filter (u ∉ ·)) (B.filter (u ∉ ·)) T = 0 := by
    unfold unionCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨X, Y⟩ hm heq
    simp only [Finset.mem_product, Finset.mem_filter] at hm
    have := heq ▸ hT
    rw [Finset.mem_union] at this
    rcases this with hu | hu <;> [exact hm.1.2 hu; exact hm.2.2 hu]
  rw [filter_mem_unionCount (A := A) (B := B) (u := u) (T := T), h0, add_zero]

private lemma card_filter_add_card_filter_not (A : Finset (Finset ℕ)) (p : Finset ℕ → Prop)
    [DecidablePred p] :
    (A.filter p).card + (A.filter fun X => ¬ p X).card = A.card := by
  have hd : Disjoint (A.filter p) (A.filter fun X => ¬ p X) := Finset.disjoint_left.mpr fun X h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : A.filter p ∪ A.filter (fun X => ¬ p X) = A := by
    ext X; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hd, hu]

private lemma unionProb_notMem_eq {A B : Finset (Finset ℕ)} {u : ℕ} {T : Finset ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hT : u ∉ T) :
    let A₀ := A.filter (u ∉ ·)
    let B₀ := B.filter (u ∉ ·)
    unionProb A B T = ((A₀.card : ℝ) / A.card * ((B₀.card : ℝ) / B.card)) * unionProb A₀ B₀ T := by
  intro A₀ B₀
  unfold unionProb
  rw [filter_not_mem_unionCount (A := A) (B := B) (u := u) hT]
  by_cases h0 : (A₀.card : ℝ) * (B₀.card : ℝ) = 0
  · have huc : unionCount A₀ B₀ T = 0 := by
      unfold unionCount
      rcases mul_eq_zero.mp h0 with ha | hb
      · have hA0 : A₀ = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp ha)
        change ((A₀ ×ˢ B₀).filter fun p => p.1 ∪ p.2 = T).card = 0
        rw [hA0]; simp
      · have hB0 : B₀ = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hb)
        change ((A₀ ×ˢ B₀).filter fun p => p.1 ∪ p.2 = T).card = 0
        rw [hB0]; simp
    have hmul0 : (A₀.card : ℝ) / A.card * ((B₀.card : ℝ) / B.card) = 0 := by
      rcases mul_eq_zero.mp h0 with ha | hb
      · simp [ha]
      · simp [hb]
    rw [huc]; simp [hmul0]
  · have hden : (A.card : ℝ) * (B.card : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hA.card_pos.ne') (Nat.cast_ne_zero.mpr hB.card_pos.ne')
    have hA0 : (A₀.card : ℝ) ≠ 0 := fun ha => h0 (by simp [ha])
    have hB0 : (B₀.card : ℝ) ≠ 0 := fun hb => h0 (by simp [hb])
    dsimp only [A₀, B₀] at hA0 hB0 ⊢
    field_simp

private lemma unionProb_mem_eq {A B : Finset (Finset ℕ)} {u : ℕ} {T : Finset ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hT : u ∈ T) :
    let A₀ := A.filter (u ∉ ·)
    let A₁ := A.filter (u ∈ ·)
    let B₀ := B.filter (u ∉ ·)
    let B₁ := B.filter (u ∈ ·)
    let a : ℝ := (A₀.card : ℝ) / A.card
    let b : ℝ := (B₀.card : ℝ) / B.card
    unionProb A B T =
      a * (1 - b) * unionProb A₀ B₁ T +
      (1 - a) * b * unionProb A₁ B₀ T +
      (1 - a) * (1 - b) * unionProb A₁ B₁ T := by
  intro A₀ A₁ B₀ B₁ a b
  have ha1 : 1 - a = (A₁.card : ℝ) / A.card := by
    have hsum : A₁.card + A₀.card = A.card := card_filter_add_card_filter_not A (fun X => u ∈ X)
    have hden : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    have hsumR : (A₁.card : ℝ) + (A₀.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsum
    dsimp only [a]; field_simp; linarith
  have hb1 : 1 - b = (B₁.card : ℝ) / B.card := by
    have hsum : B₁.card + B₀.card = B.card := card_filter_add_card_filter_not B (fun Y => u ∈ Y)
    have hden : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
    have hsumR : (B₁.card : ℝ) + (B₀.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hsum
    dsimp only [b]; field_simp; linarith
  have hterm : ∀ (P Q : Finset (Finset ℕ)),
      ((P.card : ℝ) / A.card) * ((Q.card : ℝ) / B.card) * unionProb P Q T =
      (unionCount P Q T : ℝ) / ((A.card : ℝ) * (B.card : ℝ)) := fun P Q => by
    unfold unionProb
    by_cases h0 : (P.card : ℝ) * (Q.card : ℝ) = 0
    · have huc : unionCount P Q T = 0 := by
        unfold unionCount
        rcases mul_eq_zero.mp h0 with hp | hq
        · have : P = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hp); simp [this]
        · have : Q = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp hq); simp [this]
      have hdiv0 : (P.card : ℝ) / A.card * ((Q.card : ℝ) / B.card) = 0 := by
        rcases mul_eq_zero.mp h0 with hp | hq
        · simp [hp]
        · simp [hq]
      rw [hdiv0, huc]; simp
    · have hden : (A.card : ℝ) * (B.card : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hA.card_pos.ne') (Nat.cast_ne_zero.mpr hB.card_pos.ne')
      have hP : (P.card : ℝ) ≠ 0 := fun hp => h0 (by simp [hp])
      have hQ : (Q.card : ℝ) ≠ 0 := fun hq => h0 (by simp [hq])
      field_simp
  rw [ha1, hb1]
  dsimp only [a, b]
  rw [hterm A₀ B₁, hterm A₁ B₀, hterm A₁ B₁]
  unfold unionProb
  rw [filter_mem_unionCount_eq_three hT]
  push_cast
  ring

private lemma unionEnt_split_ge {A B : Finset (Finset ℕ)} (hA : A.Nonempty) (hB : B.Nonempty)
    (u : ℕ) :
    let A₀ := A.filter (u ∉ ·)
    let A₁ := A.filter (u ∈ ·)
    let B₀ := B.filter (u ∉ ·)
    let B₁ := B.filter (u ∈ ·)
    let a : ℝ := (A₀.card : ℝ) / A.card
    let b : ℝ := (B₀.card : ℝ) / B.card
    binEnt (a * b) +
      (a * b) * unionEnt A₀ B₀ +
      (a * (1 - b)) * unionEnt A₀ B₁ +
      ((1 - a) * b) * unionEnt A₁ B₀ +
      ((1 - a) * (1 - b)) * unionEnt A₁ B₁ ≤ unionEnt A B := by
  intro A₀ A₁ B₀ B₁ a b
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_one (Nat.cast_pos.mpr hA.card_pos)]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := by
    dsimp [b]
    rw [div_le_one (Nat.cast_pos.mpr hB.card_pos)]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  let M := allUnion A B
  let M₀ := M.filter (u ∉ ·)
  let M₁ := M.filter (u ∈ ·)
  have hsplit_sum : unionEnt A B =
      (∑ T ∈ M₀, Real.negMulLog (unionProb A B T)) +
      (∑ T ∈ M₁, Real.negMulLog (unionProb A B T)) := by
    unfold unionEnt shannonEnt
    exact (Finset.sum_filter_add_sum_filter_not M (fun T => u ∈ T)
      (fun T => Real.negMulLog (unionProb A B T))).symm.trans (add_comm _ _)
  have hsub0 : allUnion A₀ B₀ ⊆ M₀ := fun T hT => by
    obtain ⟨X, hX, Y, hY, rfl⟩ := mem_allUnion_iff.mp hT
    rw [Finset.mem_filter]
    have hX' := Finset.mem_filter.mp hX
    have hY' := Finset.mem_filter.mp hY
    refine ⟨mem_allUnion_iff.mpr ⟨X, hX'.1, Y, hY'.1, rfl⟩, ?_⟩
    simp [hX'.2, hY'.2]
  have hM0_sum : ∑ T ∈ M₀, Real.negMulLog (unionProb A B T) =
      Real.negMulLog (a * b) + (a * b) * unionEnt A₀ B₀ := by
    by_cases hab0 : a * b = 0
    · have h0 : ∀ T ∈ M₀, Real.negMulLog (unionProb A B T) = 0 := fun T hT => by
        have hup := unionProb_notMem_eq hA hB (Finset.mem_filter.mp hT).2
        dsimp only at hup
        change unionProb A B T = (a * b) * unionProb A₀ B₀ T at hup
        rw [hup, hab0, zero_mul, Real.negMulLog_zero]
      rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, hab0, Real.negMulLog_zero, zero_mul, add_zero]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 fun h => hab0 (by rw [← h, zero_mul])
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 fun h => hab0 (by rw [← h, mul_zero])
      have hA0_ne : A₀.Nonempty := Finset.card_pos.mp (by
        by_contra h
        rw [not_lt, Nat.le_zero] at h
        have : a = 0 := by simp [a, h]
        linarith)
      have hB0_ne : B₀.Nonempty := Finset.card_pos.mp (by
        by_contra h
        rw [not_lt, Nat.le_zero] at h
        have : b = 0 := by simp [b, h]
        linarith)
      have hsum_prob : ∑ T ∈ M₀, unionProb A₀ B₀ T = 1 := sum_unionProb_of_subset hA0_ne hB0_ne hsub0
      calc ∑ T ∈ M₀, Real.negMulLog (unionProb A B T)
          = ∑ T ∈ M₀, Real.negMulLog ((a * b) * unionProb A₀ B₀ T) :=
              Finset.sum_congr rfl fun T hT => by
                rw [unionProb_notMem_eq hA hB (Finset.mem_filter.mp hT).2]
        _ = ∑ T ∈ M₀, (unionProb A₀ B₀ T * Real.negMulLog (a * b) +
              (a * b) * Real.negMulLog (unionProb A₀ B₀ T)) :=
              Finset.sum_congr rfl fun T _ => Real.negMulLog_mul (a * b) (unionProb A₀ B₀ T)
        _ = (∑ T ∈ M₀, unionProb A₀ B₀ T) * Real.negMulLog (a * b) +
              (a * b) * (∑ T ∈ M₀, Real.negMulLog (unionProb A₀ B₀ T)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = Real.negMulLog (a * b) + (a * b) * unionEnt A₀ B₀ := by
              rw [hsum_prob, one_mul, ← unionEnt_eq_sum_of_subset hsub0]
  have hsub01 : allUnion A₀ B₁ ⊆ M₁ := fun T hT => by
    obtain ⟨X, hX, Y, hY, rfl⟩ := mem_allUnion_iff.mp hT
    rw [Finset.mem_filter]
    have hX' := Finset.mem_filter.mp hX
    have hY' := Finset.mem_filter.mp hY
    exact ⟨mem_allUnion_iff.mpr ⟨X, hX'.1, Y, hY'.1, rfl⟩, Finset.mem_union_right _ hY'.2⟩
  have hsub10 : allUnion A₁ B₀ ⊆ M₁ := fun T hT => by
    obtain ⟨X, hX, Y, hY, rfl⟩ := mem_allUnion_iff.mp hT
    rw [Finset.mem_filter]
    have hX' := Finset.mem_filter.mp hX
    have hY' := Finset.mem_filter.mp hY
    exact ⟨mem_allUnion_iff.mpr ⟨X, hX'.1, Y, hY'.1, rfl⟩, Finset.mem_union_left _ hX'.2⟩
  have hsub11 : allUnion A₁ B₁ ⊆ M₁ := fun T hT => by
    obtain ⟨X, hX, Y, hY, rfl⟩ := mem_allUnion_iff.mp hT
    rw [Finset.mem_filter]
    have hX' := Finset.mem_filter.mp hX
    have hY' := Finset.mem_filter.mp hY
    exact ⟨mem_allUnion_iff.mpr ⟨X, hX'.1, Y, hY'.1, rfl⟩, Finset.mem_union_left _ hX'.2⟩
  have hM1_sum : Real.negMulLog (1 - a * b) +
      (a * (1 - b)) * unionEnt A₀ B₁ +
      ((1 - a) * b) * unionEnt A₁ B₀ +
      ((1 - a) * (1 - b)) * unionEnt A₁ B₁ ≤
      ∑ T ∈ M₁, Real.negMulLog (unionProb A B T) := by
    let q : ℝ := 1 - a * b
    have hq_eq : q = a * (1 - b) + (1 - a) * b + (1 - a) * (1 - b) := by dsimp [q]; ring
    have hq_nonneg : 0 ≤ q := by nlinarith
    by_cases hq0 : q = 0
    · have ha_one : a = 1 := by nlinarith
      have hb_one : b = 1 := by nlinarith
      rw [show (1 - a * b) = 0 from hq0, Real.negMulLog_zero, ha_one, hb_one]
      simp only [sub_self, mul_zero, zero_mul, add_zero]
      exact Finset.sum_nonneg fun T _ =>
        Real.negMulLog_nonneg (unionProb_nonneg A B T) (unionProb_le_one A B T)
    · have hq_pos : 0 < q := lt_of_le_of_ne hq_nonneg (Ne.symm hq0)
      let w : Fin 3 → ℝ := ![a * (1 - b) / q, (1 - a) * b / q, (1 - a) * (1 - b) / q]
      have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
        intro i _; fin_cases i <;> dsimp [w] <;> positivity
      have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
        rw [Fin.sum_univ_three]
        dsimp [w]
        field_simp
        linarith [hq_eq]
      have hterm : ∀ T ∈ M₁,
          (a * (1 - b)) * Real.negMulLog (unionProb A₀ B₁ T) +
          ((1 - a) * b) * Real.negMulLog (unionProb A₁ B₀ T) +
          ((1 - a) * (1 - b)) * Real.negMulLog (unionProb A₁ B₁ T) ≤
          q * Real.negMulLog (unionProb A B T / q) := fun T hT => by
        let p : Fin 3 → ℝ := ![unionProb A₀ B₁ T, unionProb A₁ B₀ T, unionProb A₁ B₁ T]
        have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 3)), p i ∈ Set.Ici (0 : ℝ) := fun i _ => by
          fin_cases i <;> dsimp [p] <;> exact unionProb_nonneg _ _ T
        have hj := Real.concaveOn_negMulLog.le_map_sum hw0 hw1 hmem
        rw [Fin.sum_univ_three, Fin.sum_univ_three] at hj
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          smul_eq_mul, w, p] at hj
        have hcomb : a * (1 - b) / q * unionProb A₀ B₁ T +
            (1 - a) * b / q * unionProb A₁ B₀ T +
            (1 - a) * (1 - b) / q * unionProb A₁ B₁ T = unionProb A B T / q := by
          have hmem_eq := unionProb_mem_eq hA hB (Finset.mem_filter.mp hT).2
          dsimp only at hmem_eq
          change unionProb A B T = a * (1 - b) * unionProb A₀ B₁ T +
            (1 - a) * b * unionProb A₁ B₀ T + (1 - a) * (1 - b) * unionProb A₁ B₁ T at hmem_eq
          rw [hmem_eq]
          field_simp
        rw [hcomb] at hj
        have hmul := mul_le_mul_of_nonneg_left hj hq_pos.le
        have hleft : q * (a * (1 - b) / q * Real.negMulLog (unionProb A₀ B₁ T) +
            (1 - a) * b / q * Real.negMulLog (unionProb A₁ B₀ T) +
            (1 - a) * (1 - b) / q * Real.negMulLog (unionProb A₁ B₁ T)) =
            (a * (1 - b)) * Real.negMulLog (unionProb A₀ B₁ T) +
            ((1 - a) * b) * Real.negMulLog (unionProb A₁ B₀ T) +
            ((1 - a) * (1 - b)) * Real.negMulLog (unionProb A₁ B₁ T) := by
          have := hq_pos.ne'; field_simp
        linarith
      have hsum_ineq := Finset.sum_le_sum hterm
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_ineq
      rw [← unionEnt_eq_sum_of_subset hsub01, ← unionEnt_eq_sum_of_subset hsub10,
        ← unionEnt_eq_sum_of_subset hsub11] at hsum_ineq
      have hM1_prob : ∑ T ∈ M₁, unionProb A B T = q := by
        have htot : ∑ T ∈ M, unionProb A B T = 1 := sum_unionProb_of_subset hA hB Finset.Subset.rfl
        have hpart := (Finset.sum_filter_add_sum_filter_not M (fun T => u ∈ T)
          (fun T => unionProb A B T)).symm
        have hM0_prob : ∑ T ∈ M₀, unionProb A B T = a * b := by
          by_cases hab0 : a * b = 0
          · have h0 : ∀ T ∈ M₀, unionProb A B T = 0 := fun T hT => by
              rw [unionProb_notMem_eq hA hB (Finset.mem_filter.mp hT).2, hab0, zero_mul]
            rw [Finset.sum_congr rfl h0, Finset.sum_const_zero, hab0]
          · have ha_pos : 0 < a := lt_of_le_of_ne ha0 fun h => hab0 (by rw [← h, zero_mul])
            have hb_pos : 0 < b := lt_of_le_of_ne hb0 fun h => hab0 (by rw [← h, mul_zero])
            have hA0_ne : A₀.Nonempty := Finset.card_pos.mp (by
              by_contra h; rw [not_lt, Nat.le_zero] at h
              exact ha_pos.ne' (by simp [a, h]))
            have hB0_ne : B₀.Nonempty := Finset.card_pos.mp (by
              by_contra h; rw [not_lt, Nat.le_zero] at h
              exact hb_pos.ne' (by simp [b, h]))
            have hsum_sub : ∑ T ∈ M₀, unionProb A₀ B₀ T = 1 := sum_unionProb_of_subset hA0_ne hB0_ne hsub0
            calc ∑ T ∈ M₀, unionProb A B T
                = ∑ T ∈ M₀, (a * b) * unionProb A₀ B₀ T :=
                    Finset.sum_congr rfl fun T hT => unionProb_notMem_eq hA hB (Finset.mem_filter.mp hT).2
              _ = (a * b) * ∑ T ∈ M₀, unionProb A₀ B₀ T := (Finset.mul_sum _ _ _).symm
              _ = a * b := by rw [hsum_sub, mul_one]
        dsimp only [q]
        linarith
      have hsplit_rhs : ∑ T ∈ M₁, Real.negMulLog (unionProb A B T) =
          Real.negMulLog q + q * ∑ T ∈ M₁, Real.negMulLog (unionProb A B T / q) := by
        calc ∑ T ∈ M₁, Real.negMulLog (unionProb A B T)
            = ∑ T ∈ M₁, Real.negMulLog (q * (unionProb A B T / q)) :=
                Finset.sum_congr rfl fun T _ => by congr 1; have := hq_pos.ne'; field_simp
          _ = ∑ T ∈ M₁, ((unionProb A B T / q) * Real.negMulLog q +
                q * Real.negMulLog (unionProb A B T / q)) :=
                Finset.sum_congr rfl fun T _ => Real.negMulLog_mul q _
          _ = (∑ T ∈ M₁, unionProb A B T / q) * Real.negMulLog q +
                q * ∑ T ∈ M₁, Real.negMulLog (unionProb A B T / q) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          _ = Real.negMulLog q + q * ∑ T ∈ M₁, Real.negMulLog (unionProb A B T / q) := by
                simp_rw [div_eq_mul_inv]
                rw [← Finset.sum_mul, hM1_prob, mul_inv_cancel₀ hq_pos.ne', one_mul]
      dsimp only [q] at hsplit_rhs hsum_ineq
      linarith
  have hbin : binEnt (a * b) = Real.negMulLog (a * b) + Real.negMulLog (1 - a * b) := rfl
  linarith

end SplitLemma

/-- Probability that `u ∉ X` for a uniform random `X ∈ A` (0 when `A` is empty). -/
noncomputable def probNotMem (A : Finset (Finset ℕ)) (u : ℕ) : ℝ :=
  if A.Nonempty then ((A.filter (u ∉ ·)).card : ℝ) / A.card else 0

lemma probNotMem_nonneg (A : Finset (Finset ℕ)) (u : ℕ) : 0 ≤ probNotMem A u := by
  unfold probNotMem
  split_ifs <;> positivity

lemma probNotMem_le_one (A : Finset (Finset ℕ)) (u : ℕ) : probNotMem A u ≤ 1 := by
  unfold probNotMem
  split_ifs with hA
  · rw [div_le_one (Nat.cast_pos.mpr hA.card_pos)]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  · norm_num

lemma probNotMem_split {A : Finset (Finset ℕ)} (hA : A.Nonempty) (u v : ℕ) :
    let A₀ := A.filter (u ∉ ·)
    let A₁ := A.filter (u ∈ ·)
    probNotMem A v =
      probNotMem A u * probNotMem A₀ v + (1 - probNotMem A u) * probNotMem A₁ v := by
  intro A₀ A₁
  have ha1 : 1 - probNotMem A u = (A₁.card : ℝ) / A.card := by
    have hsum : A₁.card + A₀.card = A.card := card_filter_add_card_filter_not A (fun X => u ∈ X)
    have hden : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    have hsumR : (A₁.card : ℝ) + (A₀.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsum
    simp only [probNotMem, hA, ↓reduceIte]
    field_simp; linarith
  have hpart : (A.filter (v ∉ ·)).card = (A₀.filter (v ∉ ·)).card + (A₁.filter (v ∉ ·)).card := by
    have heq : A.filter (v ∉ ·) = A₀.filter (v ∉ ·) ∪ A₁.filter (v ∉ ·) := by
      ext X; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (A₀.filter (v ∉ ·)) (A₁.filter (v ∉ ·)) := by
      rw [Finset.disjoint_left]; intro X h1 h2
      simp only [A₀, A₁, Finset.mem_filter] at h1 h2; exact h1.1.2 h2.1.2
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have hterm : ∀ P : Finset (Finset ℕ), P ⊆ A →
      ((P.card : ℝ) / A.card) * probNotMem P v = ((P.filter (v ∉ ·)).card : ℝ) / A.card := fun P _ => by
    unfold probNotMem
    by_cases hP : P.Nonempty
    · simp only [hP, ↓reduceIte]
      have hne : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.card_pos.ne'
      field_simp
    · simp only [hP, ↓reduceIte]
      rw [Finset.not_nonempty_iff_eq_empty] at hP
      simp [hP]
  rw [ha1]
  simp only [probNotMem, hA, ↓reduceIte] at *
  have h1 := hterm A₀ (Finset.filter_subset _ _)
  have h2 := hterm A₁ (Finset.filter_subset _ _)
  rw [h1, h2]
  have hpartR : ((A.filter (v ∉ ·)).card : ℝ) =
      ((A₀.filter (v ∉ ·)).card : ℝ) + ((A₁.filter (v ∉ ·)).card : ℝ) := by exact_mod_cast hpart
  rw [hpartR]
  ring

/-- Conditional coordinate entropy of variable `v` in uniform distribution over `A`
revealed along coordinate list `L`. -/
noncomputable def condEnt (A : Finset (Finset ℕ)) : List ℕ → ℕ → ℝ
  | [], _ => 0
  | u :: L, v =>
    if ¬ A.Nonempty then 0
    else if v = u then binEnt (probNotMem A u)
    else probNotMem A u * condEnt (A.filter (u ∉ ·)) L v +
      (1 - probNotMem A u) * condEnt (A.filter (u ∈ ·)) L v

lemma condEnt_empty (L : List ℕ) (v : ℕ) : condEnt ∅ L v = 0 := by
  cases L with
  | nil => rfl
  | cons u L => simp [condEnt]

lemma condEnt_nonneg (A : Finset (Finset ℕ)) (L : List ℕ) (v : ℕ) : 0 ≤ condEnt A L v := by
  induction L generalizing A with
  | nil => simp [condEnt]
  | cons u L ih =>
    by_cases hA : A.Nonempty
    · by_cases hvu : v = u
      · simp only [condEnt, hA, not_true_eq_false, ↓reduceIte, hvu]
        exact binEnt_nonneg (probNotMem_nonneg A u) (probNotMem_le_one A u)
      · simp only [condEnt, hA, not_true_eq_false, ↓reduceIte, hvu]
        have ha0 := probNotMem_nonneg A u
        have ha1 : 0 ≤ 1 - probNotMem A u := by linarith [probNotMem_le_one A u]
        exact add_nonneg (mul_nonneg ha0 (ih _)) (mul_nonneg ha1 (ih _))
    · simp [condEnt, hA]

lemma sum_condEnt_eq_log_card {A : Finset (Finset ℕ)} {L : List ℕ}
    (hNodup : L.Nodup)
    (hSep : ∀ X ∈ A, ∀ Y ∈ A, (∀ v ∈ L.toFinset, (v ∈ X ↔ v ∈ Y)) → X = Y)
    (hA : A.Nonempty) :
    ∑ v ∈ L.toFinset, condEnt A L v = Real.log A.card := by
  induction L generalizing A with
  | nil =>
    obtain ⟨X₀, hX₀⟩ := hA
    have hA_eq : A = {X₀} := by
      ext X
      simp only [Finset.mem_singleton]
      exact ⟨fun hX => hSep X hX X₀ hX₀ (by simp), fun h => h ▸ hX₀⟩
    simp [hA_eq, condEnt]
  | cons u L ih =>
    rw [List.nodup_cons] at hNodup
    have hu_notMem : u ∉ L.toFinset := List.mem_toFinset.not.mpr hNodup.1
    rw [List.toFinset_cons, Finset.sum_insert hu_notMem]
    let A₀ := A.filter (u ∉ ·)
    let A₁ := A.filter (u ∈ ·)
    have hhead : condEnt A (u :: L) u = binEnt (probNotMem A u) := by
      simp [condEnt, hA]
    have htail : ∑ v ∈ L.toFinset, condEnt A (u :: L) v =
        probNotMem A u * ∑ v ∈ L.toFinset, condEnt A₀ L v +
        (1 - probNotMem A u) * ∑ v ∈ L.toFinset, condEnt A₁ L v := by
      have hterm : ∀ v ∈ L.toFinset, condEnt A (u :: L) v =
          probNotMem A u * condEnt A₀ L v + (1 - probNotMem A u) * condEnt A₁ L v := by
        intro v hv
        have hvu : v ≠ u := fun h => hu_notMem (h ▸ hv)
        simp [condEnt, hA, hvu, A₀, A₁]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsep0 : ∀ X ∈ A₀, ∀ Y ∈ A₀, (∀ v ∈ L.toFinset, (v ∈ X ↔ v ∈ Y)) → X = Y := by
      intro X hX Y hY hXY
      apply hSep X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1
      intro v hv
      rw [List.toFinset_cons, Finset.mem_insert] at hv
      rcases hv with rfl | hvL
      · exact ⟨fun h => absurd h (Finset.mem_filter.mp hX).2,
               fun h => absurd h (Finset.mem_filter.mp hY).2⟩
      · exact hXY v hvL
    have hsep1 : ∀ X ∈ A₁, ∀ Y ∈ A₁, (∀ v ∈ L.toFinset, (v ∈ X ↔ v ∈ Y)) → X = Y := by
      intro X hX Y hY hXY
      apply hSep X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1
      intro v hv
      rw [List.toFinset_cons, Finset.mem_insert] at hv
      rcases hv with rfl | hvL
      · exact ⟨fun _ => (Finset.mem_filter.mp hY).2, fun _ => (Finset.mem_filter.mp hX).2⟩
      · exact hXY v hvL
    have ha1 : 1 - probNotMem A u = (A₁.card : ℝ) / A.card := by
      have hsum : A₁.card + A₀.card = A.card := card_filter_add_card_filter_not A (fun X => u ∈ X)
      have hden : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
      have hsumR : (A₁.card : ℝ) + (A₀.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsum
      simp only [probNotMem, hA, ↓reduceIte]; field_simp; linarith
    have hpart_mul : ∀ (P : Finset (Finset ℕ)),
        (∀ X ∈ P, ∀ Y ∈ P, (∀ v ∈ L.toFinset, (v ∈ X ↔ v ∈ Y)) → X = Y) →
        ((P.card : ℝ) / A.card) * ∑ v ∈ L.toFinset, condEnt P L v +
          Real.negMulLog ((P.card : ℝ) / A.card) =
        ((P.card : ℝ) / A.card) * Real.log A.card := by
      intro P hsepP
      by_cases hP : P.Nonempty
      · have hsumP := ih hNodup.2 hsepP hP
        rw [hsumP]
        have hPpos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
        have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
        rw [Real.negMulLog, Real.log_div hPpos.ne' hApos.ne']
        ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hP
        simp [hP]
    have h0 := hpart_mul A₀ hsep0
    have h1 := hpart_mul A₁ hsep1
    have hp0 : probNotMem A u = (A₀.card : ℝ) / A.card := by
      simp [probNotMem, hA, A₀]
    rw [hhead, htail, binEnt]
    rw [← hp0] at h0
    rw [← ha1] at h1
    have htot : probNotMem A u + (1 - probNotMem A u) = 1 := by ring
    nlinarith

lemma unionEnt_ge_boppana_sum (L : List ℕ) (hNodup : L.Nodup) (A B : Finset (Finset ℕ)) :
    (Phi / 2) * ∑ v ∈ L.toFinset,
      (probNotMem A v * condEnt B L v + probNotMem B v * condEnt A L v) ≤
    unionEnt A B := by
  induction L generalizing A B with
  | nil =>
    simp [unionEnt_nonneg]
  | cons u L ih =>
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · rw [List.nodup_cons] at hNodup
        have hu_notMem : u ∉ L.toFinset := List.mem_toFinset.not.mpr hNodup.1
        let A₀ := A.filter (u ∉ ·)
        let A₁ := A.filter (u ∈ ·)
        let B₀ := B.filter (u ∉ ·)
        let B₁ := B.filter (u ∈ ·)
        let a : ℝ := probNotMem A u
        let b : ℝ := probNotMem B u
        have ha_eq : a = (A₀.card : ℝ) / A.card := by simp [a, probNotMem, hA, A₀]
        have hb_eq : b = (B₀.card : ℝ) / B.card := by simp [b, probNotMem, hB, B₀]
        have ha0 : 0 ≤ a := probNotMem_nonneg A u
        have ha1 : a ≤ 1 := probNotMem_le_one A u
        have hb0 : 0 ≤ b := probNotMem_nonneg B u
        have hb1 : b ≤ 1 := probNotMem_le_one B u
        have hsplit := unionEnt_split_ge hA hB u
        dsimp only at hsplit
        rw [← ha_eq, ← hb_eq] at hsplit
        have hbop := boppana_ineq ha0 ha1 hb0 hb1
        have ih00 := ih hNodup.2 A₀ B₀
        have ih01 := ih hNodup.2 A₀ B₁
        have ih10 := ih hNodup.2 A₁ B₀
        have ih11 := ih hNodup.2 A₁ B₁
        let S (P Q : Finset (Finset ℕ)) : ℝ := ∑ v ∈ L.toFinset,
          (probNotMem P v * condEnt Q L v + probNotMem Q v * condEnt P L v)
        have hsum_split : ∑ v ∈ (u :: L).toFinset,
            (probNotMem A v * condEnt B (u :: L) v + probNotMem B v * condEnt A (u :: L) v) =
            (a * binEnt b + b * binEnt a) +
            ((a * b) * S A₀ B₀ + (a * (1 - b)) * S A₀ B₁ +
             ((1 - a) * b) * S A₁ B₀ + ((1 - a) * (1 - b)) * S A₁ B₁) := by
          rw [List.toFinset_cons, Finset.sum_insert hu_notMem]
          have hhead : probNotMem A u * condEnt B (u :: L) u + probNotMem B u * condEnt A (u :: L) u =
              a * binEnt b + b * binEnt a := by
            simp [a, b, condEnt, hA, hB]
          have hterm : ∀ v ∈ L.toFinset,
              probNotMem A v * condEnt B (u :: L) v + probNotMem B v * condEnt A (u :: L) v =
              (a * b) * (probNotMem A₀ v * condEnt B₀ L v + probNotMem B₀ v * condEnt A₀ L v) +
              (a * (1 - b)) * (probNotMem A₀ v * condEnt B₁ L v + probNotMem B₁ v * condEnt A₀ L v) +
              ((1 - a) * b) * (probNotMem A₁ v * condEnt B₀ L v + probNotMem B₀ v * condEnt A₁ L v) +
              ((1 - a) * (1 - b)) * (probNotMem A₁ v * condEnt B₁ L v + probNotMem B₁ v * condEnt A₁ L v) := by
            intro v hv
            have hvu : v ≠ u := fun h => hu_notMem (h ▸ hv)
            have hcA : condEnt A (u :: L) v = a * condEnt A₀ L v + (1 - a) * condEnt A₁ L v := by
              simp [a, condEnt, hA, hvu, A₀, A₁]
            have hcB : condEnt B (u :: L) v = b * condEnt B₀ L v + (1 - b) * condEnt B₁ L v := by
              simp [b, condEnt, hB, hvu, B₀, B₁]
            have hpA : probNotMem A v = a * probNotMem A₀ v + (1 - a) * probNotMem A₁ v :=
              probNotMem_split hA u v
            have hpB : probNotMem B v = b * probNotMem B₀ v + (1 - b) * probNotMem B₁ v :=
              probNotMem_split hB u v
            rw [hcA, hcB, hpA, hpB]
            ring
          rw [hhead, Finset.sum_congr rfl hterm]
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S]
        rw [hsum_split, mul_add]
        have h00 : (Phi / 2) * ((a * b) * S A₀ B₀) ≤ (a * b) * unionEnt A₀ B₀ := by
          rw [show (Phi / 2) * ((a * b) * S A₀ B₀) = (a * b) * ((Phi / 2) * S A₀ B₀) by ring]
          exact mul_le_mul_of_nonneg_left ih00 (mul_nonneg ha0 hb0)
        have h01 : (Phi / 2) * ((a * (1 - b)) * S A₀ B₁) ≤ (a * (1 - b)) * unionEnt A₀ B₁ := by
          rw [show (Phi / 2) * ((a * (1 - b)) * S A₀ B₁) = (a * (1 - b)) * ((Phi / 2) * S A₀ B₁) by ring]
          exact mul_le_mul_of_nonneg_left ih01 (mul_nonneg ha0 (by linarith))
        have h10 : (Phi / 2) * (((1 - a) * b) * S A₁ B₀) ≤ ((1 - a) * b) * unionEnt A₁ B₀ := by
          rw [show (Phi / 2) * (((1 - a) * b) * S A₁ B₀) = ((1 - a) * b) * ((Phi / 2) * S A₁ B₀) by ring]
          exact mul_le_mul_of_nonneg_left ih10 (mul_nonneg (by linarith) hb0)
        have h11 : (Phi / 2) * (((1 - a) * (1 - b)) * S A₁ B₁) ≤ ((1 - a) * (1 - b)) * unionEnt A₁ B₁ := by
          rw [show (Phi / 2) * (((1 - a) * (1 - b)) * S A₁ B₁) = ((1 - a) * (1 - b)) * ((Phi / 2) * S A₁ B₁) by ring]
          exact mul_le_mul_of_nonneg_left ih11 (mul_nonneg (by linarith) (by linarith))
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hB
        have hzero : ∀ v ∈ (u :: L).toFinset,
            probNotMem A v * condEnt B (u :: L) v + probNotMem B v * condEnt A (u :: L) v = 0 := by
          intro v _; simp [hB, condEnt_empty, probNotMem]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]
        exact unionEnt_nonneg A B
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      have hzero : ∀ v ∈ (u :: L).toFinset,
          probNotMem A v * condEnt B (u :: L) v + probNotMem B v * condEnt A (u :: L) v = 0 := by
        intro v _; simp [hA, condEnt_empty, probNotMem]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]
      exact unionEnt_nonneg A B

/-- **Main union-closed sets theorem (`(3 - √5) / 2` bound):**
Every finite union-closed family `A ≠ {∅}` contains an element belonging to at least a
`(3 - Real.sqrt 5) / 2` fraction of the sets in `A`. -/
theorem exists_frequent_mem_of_union_closed (A : Finset (Finset ℕ))
    (hne : A ≠ {∅}) (hClosed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) :
    ∃ i : ℕ, ((3 - Real.sqrt 5) / 2) * A.card ≤ (A.filter (i ∈ ·)).card := by
  by_cases hEmpty : A = ∅
  · subst hEmpty; exact ⟨0, by simp⟩
  have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
  by_cases hCard1 : A.card = 1
  · obtain ⟨S, rfl⟩ := Finset.card_eq_one.mp hCard1
    have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp (fun h => hne (by rw [h]))
    obtain ⟨i, hiS⟩ := hSne
    refine ⟨i, ?_⟩
    have hf : ({S} : Finset (Finset ℕ)).filter (i ∈ ·) = {S} := by simp [hiS]
    rw [hf, Finset.card_singleton, Nat.cast_one, mul_one]
    linarith [one_sub_phi_eq, phi_pos]
  · have hCard2 : 2 ≤ A.card := by have := hAne.card_pos; omega
    let U : Finset ℕ := A.biUnion id
    let L : List ℕ := U.toList
    have hNodup : L.Nodup := U.nodup_toList
    have hL_eq : L.toFinset = U := List.toFinset_coe _ |>.trans (by simp [L])
    have hSep : ∀ X ∈ A, ∀ Y ∈ A, (∀ v ∈ L.toFinset, (v ∈ X ↔ v ∈ Y)) → X = Y := by
      intro X hX Y hY hXY
      ext v
      have hsubX : X ⊆ L.toFinset := fun z hz => by
        rw [List.mem_toFinset]; simp only [L, Finset.mem_toList, U, Finset.mem_biUnion, id_eq]
        exact ⟨X, hX, hz⟩
      have hsubY : Y ⊆ L.toFinset := fun z hz => by
        rw [List.mem_toFinset]; simp only [L, Finset.mem_toList, U, Finset.mem_biUnion, id_eq]
        exact ⟨Y, hY, hz⟩
      exact ⟨fun hv => (hXY v (hsubX hv)).mp hv, fun hv => (hXY v (hsubY hv)).mpr hv⟩
    have hsumC : ∑ v ∈ L.toFinset, condEnt A L v = Real.log A.card :=
      sum_condEnt_eq_log_card hNodup hSep hAne
    have hup := unionEnt_le_log_card hAne hClosed
    have hlow := unionEnt_ge_boppana_sum L hNodup A A
    have hrw_low : (Phi / 2) * ∑ v ∈ L.toFinset,
        (probNotMem A v * condEnt A L v + probNotMem A v * condEnt A L v) =
        Phi * ∑ v ∈ L.toFinset, probNotMem A v * condEnt A L v := by
      have : ∀ v, probNotMem A v * condEnt A L v + probNotMem A v * condEnt A L v =
          2 * (probNotMem A v * condEnt A L v) := fun v => by ring
      simp_rw [this, ← Finset.mul_sum]; ring
    rw [hrw_low] at hlow
    have hlog_pos : 0 < Real.log A.card := by
      apply Real.log_pos
      exact_mod_cast (by omega : 1 < A.card)
    have hne_zero : ∃ v₀ ∈ L.toFinset, 0 < condEnt A L v₀ := by
      by_contra hnone
      push Not at hnone
      have hle0 : ∑ v ∈ L.toFinset, condEnt A L v ≤ 0 :=
        Finset.sum_nonpos fun v hv => hnone v hv
      linarith
    by_contra hbad
    push Not at hbad
    have hnot : ∀ v : ℕ, phi < probNotMem A v := fun v => by
      have hv := hbad v
      have hsum_card : (A.filter (v ∈ ·)).card + (A.filter (v ∉ ·)).card = A.card :=
        card_filter_add_card_filter_not A (fun X => v ∈ X)
      have hsumR : ((A.filter (v ∈ ·)).card : ℝ) + ((A.filter (v ∉ ·)).card : ℝ) = A.card := by
        exact_mod_cast hsum_card
      have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
      have hpv : probNotMem A v = ((A.filter (v ∉ ·)).card : ℝ) / A.card := by
        simp [probNotMem, hAne]
      rw [hpv, lt_div_iff₀ hApos]
      have h1m : (3 - Real.sqrt 5) / 2 = 1 - phi := one_sub_phi_eq.symm
      rw [h1m] at hv
      linarith
    have hterm_le : ∀ v ∈ L.toFinset, phi * condEnt A L v ≤ probNotMem A v * condEnt A L v :=
      fun v _ => mul_le_mul_of_nonneg_right (hnot v).le (condEnt_nonneg A L v)
    obtain ⟨v₀, hv₀, hv₀_pos⟩ := hne_zero
    have hstrict_v0 : phi * condEnt A L v₀ < probNotMem A v₀ * condEnt A L v₀ :=
      mul_lt_mul_of_pos_right (hnot v₀) hv₀_pos
    have hsum_lt : ∑ v ∈ L.toFinset, phi * condEnt A L v <
        ∑ v ∈ L.toFinset, probNotMem A v * condEnt A L v :=
      Finset.sum_lt_sum hterm_le ⟨v₀, hv₀, hstrict_v0⟩
    rw [← Finset.mul_sum, hsumC] at hsum_lt
    have hmul_Phi : Phi * (phi * Real.log A.card) <
        Phi * ∑ v ∈ L.toFinset, probNotMem A v * condEnt A L v :=
      mul_lt_mul_of_pos_left hsum_lt Phi_pos
    have hPhi_phi : Phi * (phi * Real.log A.card) = Real.log A.card := by
      rw [← mul_assoc, mul_comm Phi phi, phi_mul_Phi, one_mul]
    linarith

lemma c6a_mem_le_half {c : ℝ}
    (hc : ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
      (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}) :
    c ≤ 1 / 2 := by
  let A : Finset (Finset ℕ) := {∅, {0}}
  have hAne : A ≠ {∅} := by decide
  have hAclosed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A := by decide
  obtain ⟨i, hi⟩ := hc A hAne hAclosed
  have hAcard : A.card = 2 := by decide
  have hfilt : (A.filter (i ∈ ·)).card ≤ 1 := by
    by_cases hi0 : i = 0
    · subst hi0; have : (A.filter ((0 : ℕ) ∈ ·)).card = 1 := by decide
      omega
    · have : A.filter (i ∈ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro X hX
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl <;> simp [hi0]
      simp [this]
  have hAcardR : (A.card : ℝ) = 2 := by exact_mod_cast hAcard
  have hfiltR : ((A.filter (i ∈ ·)).card : ℝ) ≤ 1 := by exact_mod_cast hfilt
  rw [hAcardR] at hi
  linarith

lemma c6a_set_bddAbove_half :
    BddAbove {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
      (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}} :=
  ⟨1 / 2, fun _ hc => c6a_mem_le_half hc⟩

theorem c6a_upper_bound_proof : C6a ≤ 1 / 2 := by
  unfold C6a
  refine csSup_le ⟨0, fun A _ _ => ⟨0, by simp⟩⟩ (fun c hc => c6a_mem_le_half hc)

theorem c6a_lower_bound_first_proof : (3 - Real.sqrt 5) / 2 ≤ C6a := by
  unfold C6a
  exact le_csSup c6a_set_bddAbove_half exists_frequent_mem_of_union_closed

end Constant6a
