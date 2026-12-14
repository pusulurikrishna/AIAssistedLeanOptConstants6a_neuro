module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import OptConstants6a.Defs

@[expose] public section

/-!
# Boppana's Binary Entropy Inequality (`arXiv:2301.09664`)

Proves the key inequality for the union-closed sets conjecture:
for all `x, y ∈ [0, 1]`,
`((Real.sqrt 5 + 1) / 4) * (x * binEnt y + y * binEnt x) ≤ binEnt (x * y)`,
where `binEnt x = Real.negMulLog x + Real.negMulLog (1 - x) = -x * log x - (1 - x) * log (1 - x)`.
-/

namespace Constant6a

open Real

/-- Natural-logarithm binary entropy `h(x) = -x log x - (1 - x) log (1 - x)`.
With Mathlib's convention `Real.log 0 = 0`, `binEnt 0 = 0` and `binEnt 1 = 0`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

/-- Golden ratio conjugate `φ = (√5 - 1) / 2 ≈ 0.618034`. -/
noncomputable def phi : ℝ := (Real.sqrt 5 - 1) / 2

/-- Golden ratio `Φ = (√5 + 1) / 2 ≈ 1.618034`. -/
noncomputable def Phi : ℝ := (Real.sqrt 5 + 1) / 2

@[simp] lemma binEnt_zero : binEnt 0 = 0 := by simp [binEnt]
@[simp] lemma binEnt_one : binEnt 1 = 0 := by simp [binEnt]

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  simp [binEnt, add_comm]

lemma binEnt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEnt x :=
  add_nonneg (Real.negMulLog_nonneg h0 h1) (Real.negMulLog_nonneg (by linarith) (by linarith))

lemma binEnt_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < binEnt x := by
  have hx : 0 < Real.negMulLog x := by
    rw [Real.negMulLog, neg_mul]
    exact neg_pos.mpr (Real.mul_log_neg h0 h1)
  have h1x : 0 ≤ Real.negMulLog (1 - x) := Real.negMulLog_nonneg (by linarith) (by linarith)
  unfold binEnt; linarith

lemma binEnt_eq_def (x : ℝ) : binEnt x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  simp only [binEnt, Real.negMulLog]; ring

lemma phi_mul_Phi : phi * Phi = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold phi Phi
  nlinarith

lemma phi_sq : phi ^ 2 = 1 - phi := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold phi
  nlinarith

lemma Phi_sq : Phi ^ 2 = Phi + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold Phi
  nlinarith

lemma one_sub_phi_eq : 1 - phi = (3 - Real.sqrt 5) / 2 := by
  unfold phi; ring

lemma phi_pos : 0 < phi := by
  have h : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold phi; linarith

lemma phi_lt_one : phi < 1 := by
  have h : Real.sqrt 5 < 3 := by
    have : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9)]
  unfold phi; linarith

lemma Phi_pos : 0 < Phi := by
  have h := Real.sqrt_nonneg 5
  unfold Phi; linarith

lemma Phi_lt_two : Phi < 2 := by
  have h : Real.sqrt 5 < 3 := by
    have : Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9)]
  unfold Phi; linarith

/-- Second-order Taylor upper bound for `log` on `(0, 1]`:
`Real.log t ≤ (t - 1) - (t - 1) ^ 2 / 2`. -/
lemma log_le_sub_one_sub_sq_div_two {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.log t ≤ (t - 1) - (t - 1) ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => Real.log x - ((x - 1) - (x - 1) ^ 2 / 2)
  have hmono : MonotoneOn g (Set.Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
    · refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
      exact continuousOn_log.mono fun x hx => ne_of_gt hx.1
    · refine DifferentiableOn.sub ?_ (Differentiable.differentiableOn (by fun_prop))
      exact differentiableOn_log.mono fun x hx => ne_of_gt (interior_subset hx).1
    · intro x hx
      rw [interior_Ioc] at hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hd : HasDerivAt g (x⁻¹ - (1 - (x - 1))) x := by
        have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
        have h2 : HasDerivAt (fun y : ℝ => (y - 1) - (y - 1) ^ 2 / 2) (1 - (x - 1)) x := by
          have hsub : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
          exact (hsub.sub ((hsub.pow 2).div_const 2)).congr_deriv (by ring)
        exact h1.sub h2
      rw [hd.deriv]
      have hpos : 0 < x := hx.1
      rw [show x⁻¹ - (1 - (x - 1)) = (x - 1) ^ 2 / x by field_simp; ring]
      positivity
  have h1 : g 1 = 0 := by simp [g]
  have hle := hmono ⟨ht0, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
  rw [h1] at hle
  dsimp only [g] at hle
  linarith

section AuxCalculus

private noncomputable def F (u : ℝ) : ℝ :=
  u - (Real.exp u - 1) * Real.log (1 - Real.exp (-u))

private noncomputable def F' (u : ℝ) : ℝ :=
  -Real.exp u * Real.log (1 - Real.exp (-u))

private noncomputable def F'' (u : ℝ) : ℝ :=
  -Real.exp u * Real.log (1 - Real.exp (-u)) - 1 / (1 - Real.exp (-u))

private lemma one_sub_exp_neg_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-u) := by
  have h : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma F_eq_binEnt_div {x : ℝ} (hx0 : 0 < x) (_hx1 : x < 1) :
    F (-Real.log x) = binEnt x / x := by
  unfold F
  rw [neg_neg, Real.exp_neg, Real.exp_log hx0, binEnt_eq_def]
  field_simp

private lemma hasDerivAt_F {u : ℝ} (hu : 0 < u) : HasDerivAt F (F' u) u := by
  have hpos : 0 < 1 - Real.exp (-u) := one_sub_exp_neg_pos hu
  have h1 := (Real.hasDerivAt_exp u).sub_const (1 : ℝ)
  have hneg := (hasDerivAt_const u (1 : ℝ)).sub ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))
  have h2 := (Real.hasDerivAt_log hpos.ne').comp u hneg
  have htot := (hasDerivAt_id u).sub (h1.mul h2)
  refine htot.congr_deriv ?_
  have hexp : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne : 1 - Real.exp (-u) ≠ 0 := hpos.ne'
  unfold F'
  simp only [Pi.sub_apply, Function.comp_apply]
  field_simp
  nlinarith [hexp]

private lemma hasDerivAt_F' {u : ℝ} (hu : 0 < u) : HasDerivAt F' (F'' u) u := by
  have hpos : 0 < 1 - Real.exp (-u) := one_sub_exp_neg_pos hu
  have hneg := (hasDerivAt_const u (1 : ℝ)).sub ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))
  have h2 := (Real.hasDerivAt_log hpos.ne').comp u hneg
  have h1 := (Real.hasDerivAt_exp u).neg
  refine (h1.mul h2).congr_deriv ?_
  have hexp : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne : 1 - Real.exp (-u) ≠ 0 := hpos.ne'
  unfold F''
  simp only [Pi.neg_apply, Pi.sub_apply, Function.comp_apply]
  field_simp
  nlinarith [hexp]

private lemma F''_nonpos {u : ℝ} (hu : 0 < u) : F'' u ≤ 0 := by
  have hpos : 0 < 1 - Real.exp (-u) := one_sub_exp_neg_pos hu
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hlog := Real.self_sub_one_le_mul_log hpos.le
  have hexp : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrw : F'' u = -((1 - Real.exp (-u)) * Real.log (1 - Real.exp (-u)) + Real.exp (-u)) /
      (Real.exp (-u) * (1 - Real.exp (-u))) := by
    unfold F''
    field_simp
    nlinarith [hexp]
  rw [hrw]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_pos hexp_pos hpos).le
  linarith

private lemma F_concave : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) F := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := F') (f'' := F'') (convex_Ioi 0) ?_ ?_ ?_ ?_
  · intro u hu
    have hpos : 0 < 1 - Real.exp (-u) := one_sub_exp_neg_pos hu
    refine ContinuousAt.continuousWithinAt ?_
    unfold F
    fun_prop (disch := exact hpos.ne')
  · intro u hu
    rw [interior_Ioi] at hu
    exact (hasDerivAt_F hu).hasDerivWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    exact (hasDerivAt_F' hu).hasDerivWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    exact F''_nonpos hu

/-! ### Reduction to `s(x) = -2 log(1 - x^2) + Φ x log(1 - x)` -/

private noncomputable def G (u : ℝ) : ℝ := F (2 * u) - Phi * F u

private noncomputable def sFn (x : ℝ) : ℝ :=
  -2 * Real.log (1 - x ^ 2) + Phi * x * Real.log (1 - x)

private noncomputable def sFn' (x : ℝ) : ℝ :=
  4 * x / (1 - x ^ 2) + Phi * Real.log (1 - x) - Phi * x / (1 - x)

private noncomputable def pFn (x : ℝ) : ℝ :=
  4 * (1 + x ^ 2) - Phi * (1 + x) ^ 2 * (2 - x)

private noncomputable def sFn'' (x : ℝ) : ℝ :=
  pFn x / (1 - x ^ 2) ^ 2

private lemma hasDerivAt_G {u : ℝ} (hu : 0 < u) :
    HasDerivAt G (sFn (Real.exp (-u)) / (Real.exp (-u)) ^ 2) u := by
  have h2u : 0 < 2 * u := by linarith
  have hmul := (hasDerivAt_id u).const_mul (2 : ℝ)
  have hF2 := (hasDerivAt_F h2u).comp u hmul
  have htot := hF2.sub ((hasDerivAt_F hu).const_mul Phi)
  refine htot.congr_deriv ?_
  have hexp : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp2 : Real.exp (2 * u) * (Real.exp (-u)) ^ 2 = 1 := by
    rw [show 2 * u = u + u by ring, Real.exp_add]
    nlinarith [hexp]
  have hne : Real.exp (-u) ≠ 0 := (Real.exp_pos (-u)).ne'
  have hsq : Real.exp (-(2 * u)) = (Real.exp (-u)) ^ 2 := by
    rw [show -(2 * u) = (-u) + (-u) by ring, Real.exp_add, sq]
  unfold sFn F'
  rw [hsq]
  field_simp
  linear_combination -2 * Real.log (1 - Real.exp (-u) ^ 2) * hexp2 +
    Phi * Real.exp (-u) * Real.log (1 - Real.exp (-u)) * hexp

private lemma sFn_phi : sFn phi = 0 := by
  unfold sFn
  have h1 : 1 - phi ^ 2 = phi := by linarith [phi_sq]
  have h2 : 1 - phi = phi ^ 2 := by linarith [phi_sq]
  rw [h1, h2, Real.log_pow]
  have hmul : Phi * phi = 1 := by rw [mul_comm, phi_mul_Phi]
  norm_num [hmul]

private lemma hasDerivAt_sFn {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt sFn (sFn' x) x := by
  have h1x : 0 < 1 - x := by linarith
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hd1 := ((Real.hasDerivAt_log h1x2.ne').comp x
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2))).const_mul (-2 : ℝ)
  have hd2 := ((hasDerivAt_id x).const_mul Phi).mul
    ((Real.hasDerivAt_log h1x.ne').comp x ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)))
  refine (hd1.add hd2).congr_deriv ?_
  have hne1 : 1 - x ≠ 0 := h1x.ne'
  have hne2 : 1 - x ^ 2 ≠ 0 := h1x2.ne'
  unfold sFn'
  simp only [Function.comp_apply, id_eq, mul_one]
  field_simp
  ring

private lemma hasDerivAt_sFn' {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt sFn' (sFn'' x) x := by
  have h1x : 0 < 1 - x := by linarith
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hd1 := ((hasDerivAt_id x).const_mul (4 : ℝ)).div
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)) h1x2.ne'
  have hd2 := ((Real.hasDerivAt_log h1x.ne').comp x
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).const_mul Phi
  have hd3 := ((hasDerivAt_id x).const_mul Phi).div
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) h1x.ne'
  refine ((hd1.add hd2).sub hd3).congr_deriv ?_
  have hne : 1 - x ≠ 0 := h1x.ne'
  have hne2 : 1 - x ^ 2 ≠ 0 := h1x2.ne'
  unfold sFn'' pFn
  simp only [Pi.sub_apply, Pi.pow_apply, id_eq, mul_one]
  field_simp
  ring

private lemma pFn_strictConvexOn : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) pFn := by
  let p' : ℝ → ℝ := fun x => 8 * x - 3 * Phi * (1 - x ^ 2)
  let p'' : ℝ → ℝ := fun x => 8 + 6 * Phi * x
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1) (by unfold pFn; fun_prop) ?_
  intro x hx
  rw [interior_Icc] at hx
  have hd1 : ∀ y : ℝ, HasDerivAt pFn (p' y) y := fun y => by
    have h1 := ((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).pow 2)).const_mul (4 : ℝ)
    have h2 := ((((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)).pow 2).const_mul Phi).mul
      ((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id y))
    refine (h1.sub h2).congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq, mul_one, p']
    norm_num
    ring
  have hd2 : HasDerivAt p' (p'' x) x := by
    have ha := (hasDerivAt_id x).const_mul (8 : ℝ)
    have hb := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).const_mul (3 * Phi)
    refine (ha.sub hb).congr_deriv ?_
    simp only [id_eq, mul_one, p'']
    norm_num
    ring
  have hderiv_eq : deriv pFn = p' := funext fun y => (hd1 y).deriv
  have hderiv2 : deriv^[2] pFn x = p'' x := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply,
      hderiv_eq]
    exact hd2.deriv
  rw [hderiv2]
  have hx0 : 0 ≤ x := hx.1.le
  have hPhi := Phi_pos
  dsimp only [p'']
  positivity

private lemma pFn_zero_pos : 0 < pFn 0 := by
  have h := Phi_lt_two
  unfold pFn; nlinarith

private lemma pFn_one_pos : 0 < pFn 1 := by
  have h := Phi_lt_two
  unfold pFn; nlinarith

private lemma pFn_phi_neg : pFn phi < 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5gt : 2 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold pFn phi Phi
  nlinarith

private lemma sFn'_phi_neg : sFn' phi < 0 := by
  have hlog : Real.log phi ≤ (phi - 1) - (phi - 1) ^ 2 / 2 :=
    log_le_sub_one_sub_sq_div_two phi_pos phi_lt_one.le
  have hPhi := Phi_pos
  have h1p : 1 - phi ^ 2 = phi := by linarith [phi_sq]
  have h2p : 1 - phi = phi ^ 2 := by linarith [phi_sq]
  have hp0 : 0 < phi := phi_pos
  have hpne : phi ≠ 0 := hp0.ne'
  have hmul : Phi * phi = 1 := by rw [mul_comm, phi_mul_Phi]
  have hrw : sFn' phi = 4 + Phi * (2 * Real.log phi) - Phi / phi := by
    unfold sFn'
    rw [h1p, h2p, Real.log_pow]
    field_simp
    ring
  rw [hrw]
  have hdiv : Phi / phi = Phi ^ 2 := by
    field_simp
    nlinarith [phi_mul_Phi]
  rw [hdiv]
  have hbound : 4 + 2 * Phi * ((phi - 1) - (phi - 1) ^ 2 / 2) - Phi ^ 2 < 0 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5gt : 2.2 < Real.sqrt 5 := by
      have : (2.2 : ℝ) ^ 2 < 5 := by norm_num
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2)]
      exact Real.sqrt_lt_sqrt (by norm_num) this
    unfold phi Phi
    nlinarith
  nlinarith

private lemma roots_pFn :
    ∃ r₁ ∈ Set.Ioo (0 : ℝ) phi, ∃ r₂ ∈ Set.Ioo phi 1,
      pFn r₁ = 0 ∧ pFn r₂ = 0 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) r₁, 0 ≤ pFn x) ∧
      (∀ x ∈ Set.Icc r₁ r₂, pFn x ≤ 0) ∧
      (∀ x ∈ Set.Icc r₂ 1, 0 ≤ pFn x) := by
  have hcont : Continuous pFn := by unfold pFn; fun_prop
  have hr1 : ∃ r₁ ∈ Set.Icc (0 : ℝ) phi, pFn r₁ = 0 := by
    refine intermediate_value_Icc' phi_pos.le hcont.continuousOn ?_
    exact ⟨pFn_phi_neg.le, pFn_zero_pos.le⟩
  obtain ⟨r₁, hr1_mem, hr1_eq⟩ := hr1
  have hr1_ioo : r₁ ∈ Set.Ioo 0 phi := by
    refine ⟨lt_of_le_of_ne hr1_mem.1 ?_, lt_of_le_of_ne hr1_mem.2 ?_⟩
    · rintro rfl; linarith [pFn_zero_pos]
    · rintro rfl; linarith [pFn_phi_neg]
  have hr2 : ∃ r₂ ∈ Set.Icc phi 1, pFn r₂ = 0 := by
    refine intermediate_value_Icc phi_lt_one.le hcont.continuousOn ?_
    exact ⟨pFn_phi_neg.le, pFn_one_pos.le⟩
  obtain ⟨r₂, hr2_mem, hr2_eq⟩ := hr2
  have hr2_ioo : r₂ ∈ Set.Ioo phi 1 := by
    refine ⟨lt_of_le_of_ne hr2_mem.1 ?_, lt_of_le_of_ne hr2_mem.2 ?_⟩
    · rintro rfl; linarith [pFn_phi_neg]
    · rintro rfl; linarith [pFn_one_pos]
  have hr1_lt_r2 : r₁ < r₂ := lt_trans hr1_ioo.2 hr2_ioo.1
  have hsc := pFn_strictConvexOn
  refine ⟨r₁, hr1_ioo, r₂, hr2_ioo, hr1_eq, hr2_eq, ?_, ?_, ?_⟩
  · intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hxr1
    · exact hr1_eq.ge
    · have hne : x ≠ r₂ := (lt_trans hxr1 hr1_lt_r2).ne
      let a : ℝ := (r₂ - r₁) / (r₂ - x)
      let b : ℝ := (r₁ - x) / (r₂ - x)
      have hden : 0 < r₂ - x := sub_pos.mpr (lt_trans hxr1 hr1_lt_r2)
      have ha : 0 < a := div_pos (sub_pos.mpr hr1_lt_r2) hden
      have hb : 0 < b := div_pos (sub_pos.mpr hxr1) hden
      have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
      have hcomb : a • x + b • r₂ = r₁ := by
        dsimp [a, b, smul_eq_mul]; field_simp; ring
      have hlt := hsc.2 ⟨hx.1, le_trans hx.2 (le_trans hr1_ioo.2.le phi_lt_one.le)⟩
        ⟨le_trans phi_pos.le hr2_ioo.1.le, hr2_ioo.2.le⟩ hne ha hb hab
      rw [hcomb, hr1_eq, hr2_eq, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hlt
      exact (by nlinarith : 0 < pFn x).le
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hr1x
    · exact hr1_eq.le
    rcases eq_or_lt_of_le hx.2 with rfl | hxr2
    · exact hr2_eq.le
    have hden : 0 < r₂ - r₁ := sub_pos.mpr hr1_lt_r2
    let a : ℝ := (r₂ - x) / (r₂ - r₁)
    let b : ℝ := (x - r₁) / (r₂ - r₁)
    have ha : 0 < a := div_pos (sub_pos.mpr hxr2) hden
    have hb : 0 < b := div_pos (sub_pos.mpr hr1x) hden
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    have hcomb : a • r₁ + b • r₂ = x := by
      dsimp [a, b, smul_eq_mul]; field_simp; ring
    have hlt := hsc.2 ⟨hr1_ioo.1.le, le_trans hr1_ioo.2.le phi_lt_one.le⟩
      ⟨le_trans phi_pos.le hr2_ioo.1.le, hr2_ioo.2.le⟩ hr1_lt_r2.ne ha hb hab
    rw [hcomb, hr1_eq, hr2_eq, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero] at hlt
    exact hlt.le
  · intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hr2x
    · exact hr2_eq.ge
    have hne : r₁ ≠ x := (lt_trans hr1_lt_r2 hr2x).ne
    let a : ℝ := (x - r₂) / (x - r₁)
    let b : ℝ := (r₂ - r₁) / (x - r₁)
    have hden : 0 < x - r₁ := sub_pos.mpr (lt_trans hr1_lt_r2 hr2x)
    have ha : 0 < a := div_pos (sub_pos.mpr hr2x) hden
    have hb : 0 < b := div_pos (sub_pos.mpr hr1_lt_r2) hden
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    have hcomb : a • r₁ + b • x = r₂ := by
      dsimp [a, b, smul_eq_mul]; field_simp; ring
    have hlt := hsc.2 ⟨hr1_ioo.1.le, le_trans hr1_ioo.2.le phi_lt_one.le⟩
      ⟨le_trans phi_pos.le (le_trans hr2_ioo.1.le hx.1), hx.2⟩ hne ha hb hab
    rw [hcomb, hr1_eq, hr2_eq, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hlt
    exact (by nlinarith : 0 < pFn x).le

private lemma sFn_zero : sFn 0 = 0 := by unfold sFn; simp
private lemma sFn'_zero : sFn' 0 = 0 := by unfold sFn'; simp

private lemma sFn_properties :
    (∀ x ∈ Set.Icc (0 : ℝ) phi, 0 ≤ sFn x) ∧
    ∃ r₂ ∈ Set.Ioo phi 1,
      (∀ x ∈ Set.Icc phi r₂, sFn x ≤ 0) ∧
      ConvexOn ℝ (Set.Ico r₂ 1) sFn := by
  obtain ⟨r₁, hr1, r₂, hr2, _, _, hp0, hpmid, hp1⟩ := roots_pFn
  have hs_cont : ∀ {a b : ℝ}, b < 1 → 0 ≤ a → ContinuousOn sFn (Set.Icc a b) := by
    intro a b hb ha
    exact fun x hx => (hasDerivAt_sFn (le_trans ha hx.1) (lt_of_le_of_lt hx.2 hb)).continuousAt.continuousWithinAt
  have hs'_cont : ∀ {a b : ℝ}, b < 1 → 0 ≤ a → ContinuousOn sFn' (Set.Icc a b) := by
    intro a b hb ha
    exact fun x hx => (hasDerivAt_sFn' (le_trans ha hx.1) (lt_of_le_of_lt hx.2 hb)).continuousAt.continuousWithinAt
  have hs'_mono_r1 : MonotoneOn sFn' (Set.Icc 0 r₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r₁)
      (hs'_cont (lt_trans hr1.2 phi_lt_one) le_rfl)
      (fun x hx => (hasDerivAt_sFn' (interior_subset hx).1 (lt_of_le_of_lt (interior_subset hx).2 (lt_trans hr1.2 phi_lt_one))).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_sFn' hx.1.le (lt_trans hx.2 (lt_trans hr1.2 phi_lt_one))).deriv]
    unfold sFn''
    exact div_nonneg (hp0 x ⟨hx.1.le, hx.2.le⟩) (sq_nonneg _)
  have hs'_nonneg_r1 : ∀ x ∈ Set.Icc 0 r₁, 0 ≤ sFn' x := fun x hx => by
    have := hs'_mono_r1 ⟨le_rfl, hr1.1.le⟩ hx hx.1
    linarith [sFn'_zero]
  have hs_nonneg_r1 : ∀ x ∈ Set.Icc 0 r₁, 0 ≤ sFn x := by
    have hs_mono : MonotoneOn sFn (Set.Icc 0 r₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r₁)
        (hs_cont (lt_trans hr1.2 phi_lt_one) le_rfl)
        (fun x hx => (hasDerivAt_sFn (interior_subset hx).1 (lt_of_le_of_lt (interior_subset hx).2 (lt_trans hr1.2 phi_lt_one))).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_sFn hx.1.le (lt_trans hx.2 (lt_trans hr1.2 phi_lt_one))).deriv]
      exact hs'_nonneg_r1 x ⟨hx.1.le, hx.2.le⟩
    intro x hx
    have := hs_mono ⟨le_rfl, hr1.1.le⟩ hx hx.1
    linarith [sFn_zero]
  have hs'_anti_mid : AntitoneOn sFn' (Set.Icc r₁ r₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc r₁ r₂)
      (hs'_cont hr2.2 hr1.1.le)
      (fun x hx => (hasDerivAt_sFn' (le_trans hr1.1.le (interior_subset hx).1) (lt_of_le_of_lt (interior_subset hx).2 hr2.2)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_sFn' (le_trans hr1.1.le hx.1.le) (lt_trans hx.2 hr2.2)).deriv]
    unfold sFn''
    exact div_nonpos_of_nonpos_of_nonneg (hpmid x ⟨hx.1.le, hx.2.le⟩) (sq_nonneg _)
  have hs_le_phi : ∀ x ∈ Set.Icc 0 phi, 0 ≤ sFn x := by
    have hz_ex : ∃ z ∈ Set.Icc r₁ phi, sFn' z = 0 := by
      refine intermediate_value_Icc' hr1.2.le (hs'_cont phi_lt_one hr1.1.le) ?_
      exact ⟨sFn'_phi_neg.le, hs'_nonneg_r1 r₁ ⟨hr1.1.le, le_rfl⟩⟩
    obtain ⟨z, hz_mem, hz_eq⟩ := hz_ex
    intro x hx
    rcases le_total x r₁ with hxr1 | hr1x
    · exact hs_nonneg_r1 x ⟨hx.1, hxr1⟩
    · rcases le_total x z with hxz | hzx
      · have hs_mono : MonotoneOn sFn (Set.Icc r₁ z) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc r₁ z)
            (hs_cont (lt_of_le_of_lt hz_mem.2 phi_lt_one) hr1.1.le)
            (fun y hy => (hasDerivAt_sFn (le_trans hr1.1.le (interior_subset hy).1)
              (lt_of_le_of_lt (interior_subset hy).2 (lt_of_le_of_lt hz_mem.2 phi_lt_one))).differentiableAt.differentiableWithinAt) ?_
          intro y hy
          rw [interior_Icc] at hy
          rw [(hasDerivAt_sFn (le_trans hr1.1.le hy.1.le) (lt_trans hy.2 (lt_of_le_of_lt hz_mem.2 phi_lt_one))).deriv]
          have := hs'_anti_mid ⟨hy.1.le, le_trans hy.2.le (le_trans hz_mem.2 hr2.1.le)⟩
            ⟨hz_mem.1, le_trans hz_mem.2 hr2.1.le⟩ hy.2.le
          linarith
        have h1 := hs_mono ⟨le_rfl, hz_mem.1⟩ ⟨hr1x, hxz⟩ hr1x
        have h2 := hs_nonneg_r1 r₁ ⟨hr1.1.le, le_rfl⟩
        linarith
      · have hs_anti : AntitoneOn sFn (Set.Icc z phi) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc z phi)
            (hs_cont phi_lt_one (le_trans hr1.1.le hz_mem.1))
            (fun y hy => (hasDerivAt_sFn (le_trans (le_trans hr1.1.le hz_mem.1) (interior_subset hy).1)
              (lt_of_le_of_lt (interior_subset hy).2 phi_lt_one)).differentiableAt.differentiableWithinAt) ?_
          intro y hy
          rw [interior_Icc] at hy
          rw [(hasDerivAt_sFn (le_trans (le_trans hr1.1.le hz_mem.1) hy.1.le) (lt_trans hy.2 phi_lt_one)).deriv]
          have := hs'_anti_mid ⟨hz_mem.1, le_trans hz_mem.2 hr2.1.le⟩
            ⟨le_trans hz_mem.1 hy.1.le, le_trans hy.2.le hr2.1.le⟩ hy.1.le
          linarith
        have h1 := hs_anti ⟨hzx, hx.2⟩ ⟨hz_mem.2, le_rfl⟩ hx.2
        linarith [sFn_phi]
  refine ⟨hs_le_phi, r₂, hr2, ?_, ?_⟩
  · have hs_anti : AntitoneOn sFn (Set.Icc phi r₂) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc phi r₂)
        (hs_cont hr2.2 phi_pos.le)
        (fun y hy => (hasDerivAt_sFn (le_trans phi_pos.le (interior_subset hy).1)
          (lt_of_le_of_lt (interior_subset hy).2 hr2.2)).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      rw [interior_Icc] at hy
      rw [(hasDerivAt_sFn (le_trans phi_pos.le hy.1.le) (lt_trans hy.2 hr2.2)).deriv]
      have := hs'_anti_mid ⟨hr1.2.le, hr2.1.le⟩ ⟨le_trans hr1.2.le hy.1.le, hy.2.le⟩ hy.1.le
      linarith [sFn'_phi_neg]
    intro x hx
    have := hs_anti ⟨le_rfl, hr2.1.le⟩ hx hx.1
    linarith [sFn_phi]
  · refine convexOn_of_hasDerivWithinAt2_nonneg (f' := sFn') (f'' := sFn'') (convex_Ico r₂ 1) ?_ ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_sFn (le_trans (le_trans phi_pos.le hr2.1.le) hx.1) hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hasDerivAt_sFn (le_trans (le_trans phi_pos.le hr2.1.le) hx.1.le) hx.2).hasDerivWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hasDerivAt_sFn' (le_trans (le_trans phi_pos.le hr2.1.le) hx.1.le) hx.2).hasDerivWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      unfold sFn''
      exact div_nonneg (hp1 x ⟨hx.1.le, hx.2.le⟩) (sq_nonneg _)

private lemma G_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ G u := by
  let u₀ : ℝ := -Real.log phi
  have hu0 : 0 < u₀ := neg_pos.mpr (Real.log_neg phi_pos phi_lt_one)
  have hGu0 : G u₀ = 0 := by
    have h1 : Real.log (phi ^ 2) = 2 * Real.log phi := by rw [Real.log_pow]; ring
    have hF1 : F u₀ = binEnt phi / phi := F_eq_binEnt_div phi_pos phi_lt_one
    have hF2 : F (2 * u₀) = binEnt (phi ^ 2) / phi ^ 2 := by
      rw [show 2 * u₀ = -Real.log (phi ^ 2) by dsimp [u₀]; rw [h1]; ring]
      exact F_eq_binEnt_div (sq_pos_of_pos phi_pos) (by nlinarith [phi_pos, phi_lt_one])
    have hb : binEnt (phi ^ 2) = binEnt phi := by
      rw [phi_sq, binEnt_symm]
    unfold G
    rw [hF2, hF1, hb]
    have hpne : phi ≠ 0 := phi_pos.ne'
    field_simp
    rw [phi_mul_Phi]
    ring
  obtain ⟨hs_le_phi, r₂, hr2, hs_r2, hs_conv⟩ := sFn_properties
  have hG_cont : ContinuousOn G (Set.Ioi 0) := fun t ht =>
    (hasDerivAt_G ht).continuousAt.continuousWithinAt
  rcases le_total u₀ u with hu0_le | hu_lt_u0
  · have hmono : MonotoneOn G (Set.Ici u₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici u₀)
        (hG_cont.mono fun t ht => lt_of_lt_of_le hu0 ht)
        (fun t ht => (hasDerivAt_G (lt_of_lt_of_le hu0 (interior_subset ht))).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := lt_trans hu0 ht
      rw [(hasDerivAt_G ht0).deriv]
      refine div_nonneg (hs_le_phi _ ⟨(Real.exp_pos (-t)).le, ?_⟩) (sq_nonneg _)
      rw [← Real.exp_log phi_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [Set.mem_Ioi] at ht
      dsimp only [u₀] at ht
      linarith
    have := hmono le_rfl hu0_le hu0_le
    linarith
  · by_contra hneg
    push Not at hneg
    have htend : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      let Galt : ℝ → ℝ := fun t =>
        binEnt (Real.exp (-(2 * t))) / Real.exp (-(2 * t)) -
        Phi * (binEnt (Real.exp (-t)) / Real.exp (-t))
      have heq : Set.EqOn Galt G (Set.Ioi 0) := fun t ht => by
        have he1 : Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨Real.exp_pos (-t), Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])⟩
        have he2 : Real.exp (-(2 * t)) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [Set.mem_Ioi.mp ht])⟩
        have hf1 : F t = binEnt (Real.exp (-t)) / Real.exp (-t) := by
          simpa [Real.log_exp] using F_eq_binEnt_div he1.1 he1.2
        have hf2 : F (2 * t) = binEnt (Real.exp (-(2 * t))) / Real.exp (-(2 * t)) := by
          simpa [Real.log_exp] using F_eq_binEnt_div he2.1 he2.2
        unfold G; rw [hf2, hf1]
      have hcont0 : ContinuousAt Galt 0 := by
        have hbin : Continuous binEnt := by unfold binEnt; fun_prop
        have hexp1 : ContinuousAt (fun t : ℝ => Real.exp (-t)) 0 := by fun_prop
        have hexp2 : ContinuousAt (fun t : ℝ => Real.exp (-(2 * t))) 0 := by fun_prop
        exact ((hbin.continuousAt.comp hexp2).div hexp2 (by simp)).sub
          (continuousAt_const.mul ((hbin.continuousAt.comp hexp1).div hexp1 (by simp)))
      have hg0 : Galt 0 = 0 := by simp [Galt]
      exact (hcont0.continuousWithinAt.congr' (eventuallyEq_nhdsWithin_of_eqOn heq)).trans (by rw [hg0])
    have hev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), G u < G t :=
      htend (Ioi_mem_nhds hneg)
    obtain ⟨u₂, hGu2, hu2_gt0, hu2_lt_u⟩ :=
      (hev.and (Ioo_mem_nhdsGT hu)).exists
    obtain ⟨c₁, hc1, hdc1⟩ := exists_hasDerivAt_eq_slope G _ hu2_lt_u
      (hG_cont.mono fun t ht => lt_of_lt_of_le hu2_gt0 ht.1)
      (fun t ht => hasDerivAt_G (lt_trans hu2_gt0 ht.1))
    have hc1_pos : 0 < c₁ := lt_trans hu2_gt0 hc1.1
    have hG'1_neg : sFn (Real.exp (-c₁)) / (Real.exp (-c₁)) ^ 2 < 0 := by
      rw [hdc1]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hu2_lt_u)
    have hs1_neg : sFn (Real.exp (-c₁)) < 0 := by
      have hmul := mul_neg_of_neg_of_pos hG'1_neg (sq_pos_of_pos (Real.exp_pos (-c₁)))
      have hne := (Real.exp_pos (-c₁)).ne'
      field_simp at hmul
      exact hmul
    have hu_lt : u < u₀ := lt_of_le_of_ne hu_lt_u0 (by rintro rfl; linarith)
    obtain ⟨c₂, hc2, hdc2⟩ := exists_hasDerivAt_eq_slope G _ hu_lt
      (hG_cont.mono fun t ht => lt_of_lt_of_le hu ht.1)
      (fun t ht => hasDerivAt_G (lt_trans hu ht.1))
    have hc2_pos : 0 < c₂ := lt_trans hu hc2.1
    have hG'2_pos : 0 < sFn (Real.exp (-c₂)) / (Real.exp (-c₂)) ^ 2 := by
      rw [hdc2]; exact div_pos (by linarith) (sub_pos.mpr hu_lt)
    have hs2_pos : 0 < sFn (Real.exp (-c₂)) := by
      have hmul := mul_pos hG'2_pos (sq_pos_of_pos (Real.exp_pos (-c₂)))
      have hne := (Real.exp_pos (-c₂)).ne'
      field_simp at hmul
      exact hmul
    let x₁ : ℝ := Real.exp (-c₁)
    let x₂ : ℝ := Real.exp (-c₂)
    have hphi_lt_x2 : phi < x₂ := by
      rw [← Real.exp_log phi_pos]
      exact Real.exp_lt_exp.mpr (by dsimp [u₀] at hc2; linarith [hc2.2])
    have hx2_lt_x1 : x₂ < x₁ := Real.exp_lt_exp.mpr (by linarith [hc1.2, hc2.1])
    have hx1_lt_one : x₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rcases le_or_gt x₂ r₂ with hx2_le | hr2_lt
    · exact absurd (hs_r2 x₂ ⟨hphi_lt_x2.le, hx2_le⟩) (not_le_of_gt hs2_pos)
    · have hr2_lt_x1 : r₂ < x₁ := lt_trans hr2_lt hx2_lt_x1
      have hden : 0 < x₁ - r₂ := sub_pos.mpr hr2_lt_x1
      let a : ℝ := (x₁ - x₂) / (x₁ - r₂)
      let b : ℝ := (x₂ - r₂) / (x₁ - r₂)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx2_lt_x1.le) hden.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hr2_lt.le) hden.le
      have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
      have hcomb : a • r₂ + b • x₁ = x₂ := by
        dsimp [a, b, smul_eq_mul]; field_simp; ring
      have hle := hs_conv.2 ⟨le_rfl, hr2.2⟩ ⟨hr2_lt_x1.le, hx1_lt_one⟩ ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hle
      have hsr2 : sFn r₂ ≤ 0 := hs_r2 r₂ ⟨hr2.1.le, le_rfl⟩
      nlinarith

end AuxCalculus

/-- Single-variable case of Boppana's inequality: for all `x ∈ (0, 1)`,
`Φ * x * binEnt x ≤ binEnt (x ^ 2)`. -/
lemma one_var_entropy_ineq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Phi * x * binEnt x ≤ binEnt (x ^ 2) := by
  have hu : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx0 hx1)
  have hG := G_nonneg hu
  have hx2_0 : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx2_1 : x ^ 2 < 1 := by nlinarith
  have hF1 := F_eq_binEnt_div hx0 hx1
  have hF2 : F (2 * (-Real.log x)) = binEnt (x ^ 2) / x ^ 2 := by
    rw [show 2 * (-Real.log x) = -Real.log (x ^ 2) by rw [Real.log_pow]; ring]
    exact F_eq_binEnt_div hx2_0 hx2_1
  unfold G at hG
  rw [hF2, hF1] at hG
  have hmul : 0 ≤ x ^ 2 * (binEnt (x ^ 2) / x ^ 2 - Phi * (binEnt x / x)) :=
    mul_nonneg (sq_nonneg x) hG
  have hxne : x ≠ 0 := hx0.ne'
  field_simp at hmul
  linarith

/-- **Boppana's binary entropy inequality (`arXiv:2301.09664`):**
For all `x, y ∈ [0, 1]`,
`(Φ / 2) * (x * binEnt y + y * binEnt x) ≤ binEnt (x * y)`. -/
theorem boppana_ineq {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (Phi / 2) * (x * binEnt y + y * binEnt x) ≤ binEnt (x * y) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · simp only [binEnt_one, mul_zero, add_zero, one_mul]
    have : Phi / 2 ≤ 1 := by linarith [Phi_lt_two]
    have hb := binEnt_nonneg hy0 hy1
    nlinarith
  rcases eq_or_lt_of_le hy1 with rfl | hy_lt
  · simp only [binEnt_one, mul_zero, zero_add, mul_one]
    have : Phi / 2 ≤ 1 := by linarith [Phi_lt_two]
    have hb := binEnt_nonneg hx0 hx1
    nlinarith
  let u : ℝ := -Real.log x
  let v : ℝ := -Real.log y
  have hu : 0 < u := neg_pos.mpr (Real.log_neg hx_pos hx_lt)
  have hv : 0 < v := neg_pos.mpr (Real.log_neg hy_pos hy_lt)
  have h2u : 0 < 2 * u := by linarith
  have h2v : 0 < 2 * v := by linarith
  have hconc := F_concave.2 h2u h2v (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (2 * u) + (1 / 2 : ℝ) • (2 * v) = u + v := by
    simp only [smul_eq_mul]; ring
  have huv : u + v = -Real.log (x * y) := by
    dsimp [u, v]; rw [Real.log_mul hx_pos.ne' hy_pos.ne']; ring
  have hFuv : F (u + v) = binEnt (x * y) / (x * y) := by
    rw [huv]
    exact F_eq_binEnt_div (mul_pos hx_pos hy_pos) (by nlinarith)
  have hF1 : F (2 * u) = binEnt (x ^ 2) / x ^ 2 := by
    rw [show 2 * u = -Real.log (x ^ 2) by dsimp [u]; rw [Real.log_pow]; ring]
    exact F_eq_binEnt_div (sq_pos_of_pos hx_pos) (by nlinarith)
  have hF2 : F (2 * v) = binEnt (y ^ 2) / y ^ 2 := by
    rw [show 2 * v = -Real.log (y ^ 2) by dsimp [v]; rw [Real.log_pow]; ring]
    exact F_eq_binEnt_div (sq_pos_of_pos hy_pos) (by nlinarith)
  have h1 := one_var_entropy_ineq hx_pos hx_lt
  have h2 := one_var_entropy_ineq hy_pos hy_lt
  have hG1 : Phi * (binEnt x / x) ≤ F (2 * u) := by
    rw [hF1]
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    rw [le_div_iff₀ hx2]
    have : Phi * (binEnt x / x) * x ^ 2 = Phi * x * binEnt x := by
      have := hx_pos.ne'; field_simp
    linarith
  have hG2 : Phi * (binEnt y / y) ≤ F (2 * v) := by
    rw [hF2]
    have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy_pos
    rw [le_div_iff₀ hy2]
    have : Phi * (binEnt y / y) * y ^ 2 = Phi * y * binEnt y := by
      have := hy_pos.ne'; field_simp
    linarith
  rw [hmid, hFuv, smul_eq_mul, smul_eq_mul] at hconc
  have hineq : (Phi / 2) * (binEnt x / x + binEnt y / y) ≤ binEnt (x * y) / (x * y) := by
    linarith
  have hxy : 0 < x * y := mul_pos hx_pos hy_pos
  have hmul := mul_le_mul_of_nonneg_left hineq hxy.le
  have hxeq : x * y * (binEnt (x * y) / (x * y)) = binEnt (x * y) := by
    have := hxy.ne'; field_simp
  have hlhs : x * y * ((Phi / 2) * (binEnt x / x + binEnt y / y)) =
      (Phi / 2) * (x * binEnt y + y * binEnt x) := by
    have hxn := hx_pos.ne'
    have hyn := hy_pos.ne'
    field_simp
    ring
  linarith

end Constant6a

